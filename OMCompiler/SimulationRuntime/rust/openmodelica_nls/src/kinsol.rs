//! KINSOL over the model's sparse Jacobian, with KLU as its linear solver: C's
//! `kinsolSolver.c` for a system with an analytic sparsity pattern.
//!
//! Shared by both runtimes: the binding exchanges plain slices and closures, so a
//! host supplies the same [`crate::NlsBackend`] over it whether the model is a wasm
//! module or a C `NONLINEAR_SYSTEM_DATA`.
//!
//! [`solve`] exists whether or not the archives were built -- as
//! stubs that solve nothing when they were not -- so no caller needs a
//! `cfg(sundials)` of its own. Each crate's comes from its own build script, and
//! one written in a crate that has none compiles the call *out* silently. Ask
//! [`AVAILABLE`] instead, and take the dense ladder when it is false.

/// C's `SPARSE_PATTERN` in CSC addressing, plus the bounds a difference step must
/// not cross.

pub struct Pattern<'a> {
    pub nnz: usize,
    pub colptr: &'a [i32],
    pub rowidx: &'a [i32],
    /// C's `colorCols`, 0-based; empty leaves every column its own colour.
    pub colors: &'a [u32],
    /// C's `nlsData->max`; empty leaves the columns unbounded.
    pub max: &'a [f64],
    /// C's `nlsData->min`; empty sets no sign constraints.
    pub min: &'a [f64],
}

/// The SUNDIALS-facing half: KINSOL over the sparse Jacobian with KLU as its
/// linear solver (C's `kinsolSolver.c`). [`solve`] below is what a backend calls.
#[cfg(sundials)]
pub mod sun {
    use alloc::vec;
    use core::ffi::{c_int, c_long, c_void};
    use openmodelica_solvers::fmath;

    pub use openmodelica_solvers::sundials::SunIndex;

    /// The model's sparsity pattern is `i32`; SUNDIALS' `sunindextype` is 32 bits in
    /// the wasm build and 64 in the host one, so the copy into a `SUNMatrix_Sparse`
    /// widens rather than memcpy'ing.
    unsafe fn put_index(dst: *mut SunIndex, src: &[i32]) {
        for (i, &v) in src.iter().enumerate() {
            unsafe { *dst.add(i) = v as SunIndex };
        }
    }

    pub type NVector = *mut c_void;
    pub type SunMatrix = *mut c_void;
    pub type SunLinSol = *mut c_void;
    pub type SunContext = *mut c_void;

    type SysFn = extern "C" fn(u: NVector, fval: NVector, user: *mut c_void) -> c_int;
    type JacFn =
        extern "C" fn(u: NVector, fu: NVector, j: SunMatrix, user: *mut c_void, t1: NVector, t2: NVector) -> c_int;

    unsafe extern "C" {
        fn SUNContext_Create(comm: c_int, ctx: *mut SunContext) -> c_int;
        fn SUNContext_Free(ctx: *mut SunContext) -> c_int;
        fn SUNContext_ClearErrHandlers(ctx: SunContext) -> c_int;

        fn KINCreate(ctx: SunContext) -> *mut c_void;
        fn KINFree(kinmem: *mut *mut c_void);
        fn KINInit(kinmem: *mut c_void, func: SysFn, tmpl: NVector) -> c_int;
        fn KINSol(kinmem: *mut c_void, uu: NVector, strategy: c_int, u_scale: NVector, f_scale: NVector) -> c_int;
        fn KINSetUserData(kinmem: *mut c_void, user: *mut c_void) -> c_int;
        fn KINSetFuncNormTol(kinmem: *mut c_void, tol: f64) -> c_int;
        fn KINSetScaledStepTol(kinmem: *mut c_void, tol: f64) -> c_int;
        fn KINSetNumMaxIters(kinmem: *mut c_void, iters: c_long) -> c_int;
        fn KINSetNoInitSetup(kinmem: *mut c_void, no_init_setup: c_int) -> c_int;
        fn KINSetMaxSetupCalls(kinmem: *mut c_void, msbset: c_long) -> c_int;
        fn KINSetMaxNewtonStep(kinmem: *mut c_void, mxnewtstep: f64) -> c_int;
        fn KINSetConstraints(kinmem: *mut c_void, constraints: NVector) -> c_int;
        fn KINSetLinearSolver(kinmem: *mut c_void, ls: SunLinSol, a: SunMatrix) -> c_int;
        fn KINSetJacFn(kinmem: *mut c_void, jac: JacFn) -> c_int;
        fn KINGetFuncNorm(kinmem: *mut c_void, fnorm: *mut f64) -> c_int;
        fn KINGetNumNonlinSolvIters(kinmem: *mut c_void, iters: *mut c_long) -> c_int;
        fn N_VNew_Serial(len: SunIndex, ctx: SunContext) -> NVector;
        fn N_VDestroy(v: NVector);
        fn N_VGetArrayPointer(v: NVector) -> *mut f64;
        fn N_VConst(c: f64, z: NVector);
        fn N_VWL2Norm(x: NVector, w: NVector) -> f64;
        fn SUNSparseMatrix(m: SunIndex, n: SunIndex, nnz: SunIndex, sparsetype: c_int, ctx: SunContext) -> SunMatrix;
        fn SUNMatDestroy(a: SunMatrix);
        fn SUNSparseMatrix_Data(a: SunMatrix) -> *mut f64;
        fn SUNSparseMatrix_IndexPointers(a: SunMatrix) -> *mut SunIndex;
        fn SUNSparseMatrix_IndexValues(a: SunMatrix) -> *mut SunIndex;
        fn SUNLinSol_KLU(y: NVector, a: SunMatrix, ctx: SunContext) -> SunLinSol;
        fn SUNLinSol_KLUReInit(s: SunLinSol, a: SunMatrix, nnz: SunIndex, reinit_type: c_int) -> c_int;
        fn SUNLinSolFree(s: SunLinSol) -> c_int;
    }

    const SUN_SUCCESS: c_int = 0;
    const SUN_COMM_NULL: c_int = 0;
    const CSC_MAT: c_int = 0;
    const SUNKLU_REINIT_PARTIAL: c_int = 2;
    const KIN_NONE: c_int = 0;
    const KIN_LINESEARCH: c_int = 1;
    const KIN_SUCCESS: c_int = 0;
    const KIN_INITIAL_GUESS_OK: c_int = 1;
    const KIN_STEP_LT_STPTOL: c_int = 2;
    const KIN_MEM_NULL: c_int = -1;
    const KIN_ILL_INPUT: c_int = -2;
    const KIN_NO_MALLOC: c_int = -3;
    const KIN_LINESEARCH_NONCONV: c_int = -5;
    const KIN_MAXITER_REACHED: c_int = -6;
    const KIN_MXNEWT_5X_EXCEEDED: c_int = -7;
    const KIN_LINESEARCH_BCFAIL: c_int = -8;
    const KIN_LINIT_FAIL: c_int = -10;
    const KIN_LSETUP_FAIL: c_int = -11;
    const KIN_LSOLVE_FAIL: c_int = -12;
    const KIN_REPTD_SYSFUNC_ERR: c_int = -15;

    /// C's `FTOL_WITH_LESS_ACCURACY` and `RETRY_MAX`; the stopping tolerances and
    /// the step factor are C's `newtonFTol`/`newtonXTol`/`maxStepFactor`, which
    /// `openmodelica_solvers::solverflags` holds because `-newtonFTol` and friends
    /// move them.
    const FTOL_LESS_ACCURACY: f64 = 1.0e-6;
    const RETRY_MAX: i32 = 5;

    /// The system KINSOL is solving, handed to the callbacks through
    /// `KINSetUserData` for the duration of one [`Solver::solve`].
    struct Ud<'a> {
        n: usize,
        nnz: usize,
        colptr: &'a [i32],
        rowidx: &'a [i32],
        eval: &'a mut dyn FnMut(&[f64], &mut [f64]),
        assemble: &'a mut dyn FnMut(&[f64], &mut [f64]),
        /// Difference the Jacobian rather than assemble it analytically.
        numeric: bool,
        colors: &'a [u32],
        max: &'a [f64],
        /// What the `LOG_NLS_DERIVATIVE_TEST` header names.
        eq_index: u32,
        time: f64,
    }

    impl Ud<'_> {
        /// C's `sparsePattern->maxColors`, or one column at a time without a colouring.
        fn n_colors(&self) -> usize {
            match self.colors.iter().max() {
                Some(&c) => c as usize + 1,
                None => self.n,
            }
        }

        fn in_color(&self, col: usize, color: usize) -> bool {
            match self.colors.is_empty() {
                true => col == color,
                false => self.colors[col] as usize == color,
            }
        }

        fn max_of(&self, col: usize) -> f64 {
            self.max.get(col).copied().unwrap_or(f64::MAX)
        }
    }

    /// Extract the backing array pointer from an N_Vector.
    ///
    /// Returns `&mut [f64]` with a lifetime bounded by the `'a` parameter of the
    /// enclosing Ud struct. The slice is only valid while the N_Vector exists;
    /// the caller must not let it escape the callback scope.
    fn data<'a>(v: NVector, n: usize) -> &'a mut [f64] {
        unsafe { core::slice::from_raw_parts_mut(N_VGetArrayPointer(v), n) }
    }

    extern "C" fn residual(u: NVector, fval: NVector, user: *mut c_void) -> c_int {
        let ud = unsafe { &mut *(user as *mut Ud) };
        let x = data(u, ud.n);
        let f = data(fval, ud.n);
        (ud.eval)(x, f);
        // A model assert at this point is recoverable: KINSOL shortens the step, as
        // it does for the C runtime's longjmp-caught residual.
        crate::assert_hit() as c_int
    }

    /// C's `nlsSparseJac`: forward differences into the pattern's CSC values, one
    /// residual evaluation per colour group — no row sees two columns of a group, so
    /// the whole group can be perturbed at once.
    fn numeric_csc(ud: &mut Ud, x: &mut [f64], fx: &[f64], vals: &mut [f64]) {
        /// `sqrt(DBL_EPSILON * 2e1)`, C's difference step.
        const DELTA_H: f64 = 6.664001874625056e-08;
        let mut fres = vec![0.0f64; ud.n];
        let mut xsave = vec![0.0f64; ud.n];
        let mut inv = vec![0.0f64; ud.n];
        for color in 0..ud.n_colors() {
            for c in 0..ud.n {
                if !ud.in_color(c, color) {
                    continue;
                }
                xsave[c] = x[c];
                let mut dh = DELTA_H * (fmath::fabs(xsave[c]) + 1.0);
                if xsave[c] + dh >= ud.max_of(c) {
                    dh = -dh;
                }
                x[c] = xsave[c] + dh;
                inv[c] = 1.0 / dh;
            }
            (ud.eval)(x, &mut fres);
            for c in 0..ud.n {
                if !ud.in_color(c, color) {
                    continue;
                }
                for k in ud.colptr[c] as usize..ud.colptr[c + 1] as usize {
                    let row = ud.rowidx[k] as usize;
                    vals[k] = (fres[row] - fx[row]) * inv[c];
                }
                x[c] = xsave[c];
            }
        }
    }

    /// The `LOG_NLS_DERIVATIVE_TEST` tail C gives `nlsSparseSymJac`/`nlsSparseJac`.
    /// Unscaled: this port applies `xScale` where it reads the Jacobian, so C's
    /// `nominalJac` is never set here.
    fn derivative_test(ud: &mut Ud, x: &mut [f64], vals: &[f64]) {
        if !openmodelica_solvers::omclog::active(openmodelica_solvers::omclog::NLS_DERIVATIVE_TEST) {
            return;
        }
        crate::jacobian_analysis::derivative_test(
            ud.eq_index,
            ud.time,
            ud.n,
            x,
            ud.colptr,
            ud.rowidx,
            vals,
            None,
            crate::jacobian_analysis::Caller::KinsolJacEval,
            ud.eval,
        );
    }

    extern "C" fn jacobian(
        u: NVector,
        fu: NVector,
        j: SunMatrix,
        user: *mut c_void,
        _t1: NVector,
        _t2: NVector,
    ) -> c_int {
        let ud = unsafe { &mut *(user as *mut Ud) };
        let x = data(u, ud.n);
        let vals = unsafe { core::slice::from_raw_parts_mut(SUNSparseMatrix_Data(j), ud.nnz) };
        if ud.numeric {
            crate::note_jac_eval();
            let fx = data(fu, ud.n);
            numeric_csc(ud, x, fx, vals);
        } else {
            (ud.assemble)(x, vals);
        }
        unsafe {
            put_index(SUNSparseMatrix_IndexPointers(j), &ud.colptr[..ud.n + 1]);
            put_index(SUNSparseMatrix_IndexValues(j), &ud.rowidx[..ud.nnz]);
        }
        derivative_test(ud, x, vals);
        0
    }

    fn configure(kin: *mut c_void, p: &openmodelica_solvers::gbode::nls_hook::KinsolParams) {
        unsafe {
            KINSetNumMaxIters(kin, p.max_iters as c_long);
            KINSetNoInitSetup(kin, p.no_init_setup as c_int);
            KINSetMaxSetupCalls(kin, p.max_setup_calls as c_long);
            KINSetFuncNormTol(kin, p.fnorm_tol);
        }
    }

    /// A silent context: KINSOL writes its own diagnostics to `stderr`, which is
    /// captured and dropped during a simulation, and the return code carries
    /// everything the ladder needs.
    fn context() -> SunContext {
        let mut ctx: SunContext = core::ptr::null_mut();
        if unsafe { SUNContext_Create(SUN_COMM_NULL, &mut ctx) } != SUN_SUCCESS {
            return core::ptr::null_mut();
        }
        unsafe { SUNContext_ClearErrHandlers(ctx) };
        ctx
    }

    /// Smoke test for the wasm runtime's `rt_sundials_selftest` export: a
    /// context and a KINSOL memory block can be allocated and freed.
    pub fn probe() -> bool {
        let ctx = context();
        if ctx.is_null() {
            return false;
        }
        let mut kin = unsafe { KINCreate(ctx) };
        let ok = !kin.is_null();
        unsafe {
            if ok {
                KINFree(&mut kin);
            }
            let mut ctx = ctx;
            SUNContext_Free(&mut ctx);
        }
        ok
    }

    /// One system's KINSOL memory, kept across solves as C keeps its `NLS_KINSOL_DATA`:
    /// the KLU symbolic factorization, the strategy and the step factor all persist.
    pub struct Solver {
        /// Outlives every object below it; freed last.
        ctx: SunContext,
        kin: *mut c_void,
        u: NVector,
        xscale: NVector,
        fscale: NVector,
        ftmp: NVector,
        /// C's `kinsolData->constraints`, the signs kept from min/max.
        constraints: NVector,
        j: SunMatrix,
        ls: SunLinSol,
        n: usize,
        nnz: usize,
        strategy: c_int,
        maxstepfactor: f64,
        /// Set for good once `KIN_LSETUP_FAIL` rejects the analytic Jacobian.
        numeric_jac: bool,
        /// C's `kinsolData->solved == NLS_SOLVED`: the last solve converged to the
        /// full tolerance, so [`f_scaling`](Self::f_scaling) reuses KINSOL's `J`.
        solved: bool,
        /// C's `attemptRetry`, off for gbode's systems.
        pub attempt_retry: bool,
    }

    impl Solver {
        /// Whether this solver was set up for `n` unknowns and `nnz` nonzeros.
        pub fn fits(&self, n: usize, nnz: usize) -> bool {
            self.n == n && self.nnz == nnz
        }

        pub fn new(n: usize, nnz: usize) -> Option<Solver> {
            let ctx = context();
            if ctx.is_null() {
                return None;
            }
            let mut s = Solver {
                ctx,
                kin: unsafe { KINCreate(ctx) },
                u: unsafe { N_VNew_Serial(n as SunIndex, ctx) },
                xscale: unsafe { N_VNew_Serial(n as SunIndex, ctx) },
                fscale: unsafe { N_VNew_Serial(n as SunIndex, ctx) },
                ftmp: unsafe { N_VNew_Serial(n as SunIndex, ctx) },
                constraints: unsafe { N_VNew_Serial(n as SunIndex, ctx) },
                j: unsafe { SUNSparseMatrix(n as SunIndex, n as SunIndex, nnz as SunIndex, CSC_MAT, ctx) },
                ls: core::ptr::null_mut(),
                n,
                nnz,
                strategy: KIN_LINESEARCH,
                maxstepfactor: openmodelica_solvers::solverflags::max_step_factor(),
                numeric_jac: false,
                solved: false,
                attempt_retry: true,
            };
            if s.kin.is_null()
                || s.j.is_null()
                || [s.u, s.xscale, s.fscale, s.ftmp, s.constraints]
                    .iter()
                    .any(|v| v.is_null())
            {
                return None;
            }
            s.ls = unsafe { SUNLinSol_KLU(s.u, s.j, s.ctx) };
            if s.ls.is_null() {
                return None;
            }
            openmodelica_solvers::omclog::info(
                openmodelica_solvers::omclog::NLS,
                false,
                "KINSOL: Using linear solver method klu",
            );
            unsafe {
                if KINInit(s.kin, residual, s.u) != KIN_SUCCESS
                    || KINSetLinearSolver(s.kin, s.ls, s.j) != KIN_SUCCESS
                    || KINSetJacFn(s.kin, jacobian) != KIN_SUCCESS
                {
                    return None;
                }
                KINSetFuncNormTol(s.kin, openmodelica_solvers::solverflags::newton_ftol());
                KINSetScaledStepTol(s.kin, openmodelica_solvers::solverflags::newton_xtol());
                KINSetNumMaxIters(s.kin, 100 * n as c_long);
                KINSetNoInitSetup(s.kin, 0);
            }
            Some(s)
        }

        pub fn dims(&self) -> (usize, usize) {
            (self.n, self.nnz)
        }

        /// C's `set_kinsol_parameters`, which gbode applies before each phase.
        pub fn configure(&mut self, p: &openmodelica_solvers::gbode::nls_hook::KinsolParams) {
            configure(self.kin, p);
        }

        /// `xScale[i] = 1/max(nominal_i, |x_i|)` at the start point (C's
        /// `SCALING_NOMINALSTART`).
        fn x_scaling(&mut self, positive_nominal: &[f64]) {
            if openmodelica_solvers::solverflags::no_scaling() {
                data(self.xscale, self.n).fill(1.0);
                return;
            }
            let start = data(self.u, self.n);
            for (s, (nom, x)) in data(self.xscale, self.n)
                .iter_mut()
                .zip(positive_nominal.iter().zip(start.iter()))
            {
                *s = 1.0 / fmath::fmax(*nom, fmath::fabs(*x));
            }
        }

        /// `fScale[i] = 1/max_j |J_ij / xScale_j|` from the Jacobian at the start
        /// point (C's `SCALING_JACOBIAN`), with C's `1e-12` floor on the row maximum.
        /// The Jacobian is re-evaluated unless the last solve reached full accuracy,
        /// where C scales the one still in memory.
        fn f_scaling(&mut self, ud: &mut Ud) {
            if openmodelica_solvers::solverflags::no_scaling() {
                data(self.fscale, self.n).fill(1.0);
                return;
            }
            // C scales from KINSOL's own `J`: assembled into it here unless the last
            // solve converged, and read back from it either way.
            let vals = unsafe { core::slice::from_raw_parts_mut(SUNSparseMatrix_Data(self.j), self.nnz) };
            if !self.solved {
                unsafe {
                    put_index(SUNSparseMatrix_IndexPointers(self.j), &ud.colptr[..ud.n + 1]);
                    put_index(SUNSparseMatrix_IndexValues(self.j), &ud.rowidx[..ud.nnz]);
                }
                let x = data(self.u, self.n);
                if ud.numeric {
                    // C differences this one through `nlsSparseJac`, so it lands in
                    // `numberOfJEval` like any other.
                    crate::note_jac_eval();
                    let mut fx = vec![0.0f64; ud.n];
                    (ud.eval)(x, &mut fx);
                    numeric_csc(ud, x, &fx, vals);
                } else {
                    (ud.assemble)(x, vals);
                }
                derivative_test(ud, x, vals);
            }
            let xscale = data(self.xscale, self.n);
            let fscale = data(self.fscale, self.n);
            fscale.fill(1e-12);
            for c in 0..self.n {
                for k in ud.colptr[c] as usize..ud.colptr[c + 1] as usize {
                    let v = fmath::fabs(vals[k] / xscale[c]);
                    let row = &mut fscale[ud.rowidx[k] as usize];
                    if *row < v {
                        *row = v;
                    }
                }
            }
            for s in fscale.iter_mut() {
                *s = 1.0 / *s;
            }
        }

        /// C's `nlsKinsolSetConstraints`: keep the sign of a variable with a
        /// non-negative min or non-positive max, if the start point has it clearly.
        fn set_constraints(&mut self, min: &[f64], max: &[f64], positive_nominal: &[f64]) {
            let x = data(self.u, self.n);
            let c = data(self.constraints, self.n);
            for i in 0..self.n {
                let (lo, hi) = (
                    min.get(i).copied().unwrap_or(f64::MIN),
                    max.get(i).copied().unwrap_or(f64::MAX),
                );
                // a variable on the bound, up to rounding, would block every step that points outside
                let tol = fmath::sqrt(f64::EPSILON) * positive_nominal.get(i).copied().unwrap_or(1.0);
                c[i] = if lo >= 0.0 && x[i] > tol {
                    if lo > 0.0 { 2.0 } else { 1.0 }
                } else if hi <= 0.0 && x[i] < -tol {
                    if hi < 0.0 { -2.0 } else { -1.0 }
                } else {
                    0.0
                };
            }
            unsafe { KINSetConstraints(self.kin, self.constraints) };
        }

        /// `mxnewtstep = maxstepfactor * ‖xScale‖₂` (C's `nlsKinsolSetMaxNewtonStep`).
        fn max_newton_step(&mut self) {
            unsafe {
                N_VConst(self.maxstepfactor, self.ftmp);
                let step = N_VWL2Norm(self.xscale, self.ftmp);
                KINSetMaxNewtonStep(self.kin, step);
            }
        }

        /// C's `nlsKinsolErrorHandler`: `true` to try again. C also re-picks the
        /// scaling and the start point per retry, but [`solve`](Self::solve) applies
        /// both again before the next `KINSol`, so only what is set here survives.
        fn handle_error(&mut self, code: c_int, retries: &mut i32, reset_tol: &mut bool) -> bool {
            unsafe { KINSetNoInitSetup(self.kin, 0) };
            match code {
                KIN_MEM_NULL | KIN_ILL_INPUT | KIN_NO_MALLOC | KIN_LINIT_FAIL => return false,
                KIN_MXNEWT_5X_EXCEEDED => {
                    self.maxstepfactor *= 1e5;
                    self.max_newton_step();
                    return true;
                }
                KIN_LINESEARCH_NONCONV => {
                    self.strategy = KIN_NONE;
                    *retries -= 1;
                    return true;
                }
                KIN_LSOLVE_FAIL => {
                    // An out-of-date factorization; redo it from the pattern.
                    unsafe { SUNLinSol_KLUReInit(self.ls, self.j, self.nnz as SunIndex, SUNKLU_REINIT_PARTIAL) };
                    return true;
                }
                // A Jacobian KLU cannot factorize (all-zero at the start point, say):
                // difference it from here on, as C re-points `KINSetJacFn`.
                KIN_LSETUP_FAIL => self.numeric_jac = true,
                // the step got too small but the residual is not (checked by the caller)
                KIN_STEP_LT_STPTOL | KIN_MAXITER_REACHED | KIN_REPTD_SYSFUNC_ERR | KIN_LINESEARCH_BCFAIL => {}
                _ => return false,
            }
            let mut fnorm = 0.0;
            unsafe { KINGetFuncNorm(self.kin, &mut fnorm) };
            // a stalled step was checked already
            if code != KIN_STEP_LT_STPTOL && fnorm < FTOL_LESS_ACCURACY {
                // C's "move forward with a less accurate solution".
                unsafe {
                    KINSetFuncNormTol(self.kin, FTOL_LESS_ACCURACY);
                    KINSetScaledStepTol(self.kin, FTOL_LESS_ACCURACY);
                }
                *reset_tol = true;
                return true;
            }
            match *retries {
                0 => {}
                1 => self.strategy = KIN_LINESEARCH,
                2 => self.strategy = KIN_NONE,
                3 | 4 => {
                    unsafe { KINSetMaxSetupCalls(self.kin, 1) };
                    self.strategy = KIN_LINESEARCH;
                }
                _ => return false,
            }
            true
        }

        /// C's `nlsKinsolSolve`: solve from `guess`, retrying per
        /// [`handle_error`](Self::handle_error) until it gives up or `RETRY_MAX`.
        /// On success `x` is the solution.
        #[allow(clippy::too_many_arguments)]
        pub fn solve(
            &mut self,
            guess: &[f64],
            positive_nominal: &[f64],
            pat: &super::Pattern,
            x: &mut [f64],
            eq_index: u32,
            time: f64,
            has_jacobian: bool,
            eval: &mut dyn FnMut(&[f64], &mut [f64]),
            assemble: &mut dyn FnMut(&[f64], &mut [f64]),
        ) -> bool {
            // C's `KINSetJacFn(.., nlsSparseJac)` for a system without an
            // analytical Jacobian: differenced from the start.
            if !has_jacobian {
                self.numeric_jac = true;
            }
            let mut ud = Ud {
                n: self.n,
                nnz: self.nnz,
                colptr: pat.colptr,
                rowidx: pat.rowidx,
                colors: pat.colors,
                max: pat.max,
                eval,
                assemble,
                numeric: self.numeric_jac,
                eq_index,
                time,
            };
            unsafe { KINSetUserData(self.kin, &mut ud as *mut Ud as *mut c_void) };
            let mut success;
            let mut reset_tol = false;
            let mut retries = 0;
            let mut passes = 0;
            loop {
                data(self.u, self.n).copy_from_slice(guess);
                self.x_scaling(positive_nominal);
                self.f_scaling(&mut ud);
                self.max_newton_step();
                self.set_constraints(pat.min, pat.max, positive_nominal);
                let flag = unsafe { KINSol(self.kin, self.u, self.strategy, self.xscale, self.fscale) };
                let mut iters: c_long = 0;
                unsafe { KINGetNumNonlinSolvIters(self.kin, &mut iters) };
                crate::note_nls_iters(iters.max(0) as u64);
                // a step below the tolerance only solves the system if the residual is small
                // (KINGetFuncNorm is not set if no step was taken, evaluate the scaled residual)
                let mut stalled = false;
                if flag == KIN_STEP_LT_STPTOL {
                    let x = data(self.u, self.n).to_vec();
                    let mut f = vec![0.0f64; self.n];
                    (ud.eval)(&x, &mut f);
                    let fscale = data(self.fscale, self.n);
                    let fnorm = fmath::sqrt(
                        f.iter()
                            .zip(fscale.iter())
                            .map(|(fi, si)| fi * si * fi * si)
                            .sum::<f64>(),
                    );
                    stalled = !(fnorm < FTOL_LESS_ACCURACY);
                }
                success =
                    matches!(flag, KIN_SUCCESS | KIN_INITIAL_GUESS_OK) || (flag == KIN_STEP_LT_STPTOL && !stalled);
                let retry = self.attempt_retry
                    && (flag < 0 || stalled)
                    && self.handle_error(flag, &mut retries, &mut reset_tol);
                ud.numeric = self.numeric_jac;
                retries += 1;
                passes += 1;
                if success || !retry || retries >= RETRY_MAX || passes >= 2 * RETRY_MAX {
                    break;
                }
            }
            self.solved = success && !reset_tol;
            if reset_tol {
                unsafe {
                    KINSetFuncNormTol(self.kin, openmodelica_solvers::solverflags::newton_ftol());
                    KINSetScaledStepTol(self.kin, openmodelica_solvers::solverflags::newton_xtol());
                }
            }
            if success {
                x.copy_from_slice(data(self.u, self.n));
            }
            unsafe { KINSetUserData(self.kin, core::ptr::null_mut()) };
            success
        }
    }

    impl Drop for Solver {
        fn drop(&mut self) {
            unsafe {
                if !self.kin.is_null() {
                    KINFree(&mut self.kin);
                }
                if !self.ls.is_null() {
                    SUNLinSolFree(self.ls);
                }
                if !self.j.is_null() {
                    SUNMatDestroy(self.j);
                }
                for v in [self.u, self.xscale, self.fscale, self.ftmp, self.constraints] {
                    if !v.is_null() {
                        N_VDestroy(v);
                    }
                }
                // Last: everything above was created with it.
                if !self.ctx.is_null() {
                    SUNContext_Free(&mut self.ctx);
                }
            }
        }
    }
}

/// Whether the entry points below are the real KINSOL rather than the stubs at the
/// end of this file. Each crate's `cfg(sundials)` comes from its own build script,
/// so a host must ask rather than test its own.
pub const AVAILABLE: bool = cfg!(sundials);

/// One solver per system `handle`, kept for the run so KINSOL and KLU reuse their
/// setup. Keyed, not scanned: a model can have one system per discretization
/// volume. Single-threaded, as the rest of this crate's rosters are.
#[cfg(sundials)]
struct Cache<T> {
    map: core::cell::UnsafeCell<alloc::collections::BTreeMap<u32, T>>,
    /// The map is shared, where the solve itself runs detached from it: two
    /// `--parmodauto` tasks can be inside two sparse systems at the same time.
    lock: core::sync::atomic::AtomicU32,
}
#[cfg(sundials)]
unsafe impl<T> Sync for Cache<T> {}

#[cfg(sundials)]
impl<T> Cache<T> {
    const fn new() -> Cache<T> {
        Cache {
            map: core::cell::UnsafeCell::new(alloc::collections::BTreeMap::new()),
            lock: core::sync::atomic::AtomicU32::new(0),
        }
    }

    fn locked<R>(&self, f: impl FnOnce(&mut alloc::collections::BTreeMap<u32, T>) -> R) -> R {
        use core::sync::atomic::Ordering;
        while self
            .lock
            .compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        let out = f(unsafe { &mut *self.map.get() });
        self.lock.store(0, Ordering::Release);
        out
    }

    /// Detach the solver for `handle` so a model callback can re-enter for a nested
    /// system, run `f`, then put it back.
    fn with(&self, handle: u32, new: impl FnOnce() -> Option<T>, f: impl FnOnce(&mut T) -> bool) -> bool {
        let mut solver = match self.locked(|m| m.remove(&handle)) {
            Some(s) => s,
            None => match new() {
                Some(s) => s,
                None => return false,
            },
        };
        let ok = f(&mut solver);
        self.locked(|m| m.insert(handle, solver));
        ok
    }
}

#[cfg(sundials)]
static KIN_CACHE: Cache<sun::Solver> = Cache::new();

/// gbode's own systems (`-gbnls=kinsol`), by gbode handle.
#[cfg(sundials)]
static GB_KIN_CACHE: Cache<sun::Solver> = Cache::new();

/// Drop every per-system KINSOL/KLU memory; they belong to one run.
#[cfg(sundials)]
pub fn reset_caches() {
    KIN_CACHE.locked(|m| m.clear());
    GB_KIN_CACHE.locked(|m| m.clear());
}

/// C's `nlsKinsolSolve` on a gbode system, without retries.
#[cfg(sundials)]
pub fn gb_solve(req: &mut openmodelica_solvers::gbode::nls_hook::GbNlsRequest) -> bool {
    let (n, nnz, handle) = (req.n, req.rowidx.len(), req.handle);
    GB_KIN_CACHE.locked(|m| {
        if m.get(&handle).is_some_and(|s| s.dims() != (n, nnz)) {
            m.remove(&handle);
        }
    });
    let pat = Pattern {
        nnz,
        colptr: req.colptr,
        rowidx: req.rowidx,
        colors: req.colors,
        max: req.max,
        min: req.min,
    };
    let (start, positive_nominal, kinsol, time) = (req.start, req.nominal, req.kinsol, req.time);
    let has_jacobian = req.jacobian.is_some();
    let mut jacobian = req.jacobian.as_deref_mut();
    let mut assemble = |x: &[f64], vals: &mut [f64]| {
        if let Some(j) = jacobian.as_mut() {
            crate::note_jac_eval();
            j(x, vals);
        }
    };
    let eval: &mut dyn FnMut(&[f64], &mut [f64]) = &mut *req.eval;
    let x = &mut *req.x;
    GB_KIN_CACHE.with(
        handle,
        || sun::Solver::new(n, nnz),
        |solver| {
            solver.attempt_retry = false;
            solver.configure(&kinsol);
            solver.solve(
                start,
                positive_nominal,
                &pat,
                x,
                u32::MAX,
                time,
                has_jacobian,
                eval,
                &mut assemble,
            )
        },
    )
}

/// Solve system `handle` with KINSOL + KLU from `guess`, writing the solution into
/// `x`. `eval` evaluates the residual, `assemble` the `nnz` CSC Jacobian values.
#[cfg(sundials)]
#[allow(clippy::too_many_arguments)]
pub fn solve(
    handle: u32,
    n: usize,
    pat: &Pattern,
    positive_nominal: &[f64],
    guess: &[f64],
    x: &mut [f64],
    eq_index: u32,
    time: f64,
    has_jacobian: bool,
    eval: &mut dyn FnMut(&[f64], &mut [f64]),
    assemble: &mut dyn FnMut(&[f64], &mut [f64]),
) -> bool {
    KIN_CACHE.with(
        handle,
        || sun::Solver::new(n, pat.nnz),
        |solver| {
            // A handle another system of a different size used before, e.g. in
            // another FMU instance in the same process.
            if !solver.fits(n, pat.nnz) {
                match sun::Solver::new(n, pat.nnz) {
                    Some(s) => *solver = s,
                    None => return false,
                }
            }
            solver.solve(
                guess,
                positive_nominal,
                pat,
                x,
                eq_index,
                time,
                has_jacobian,
                eval,
                assemble,
            )
        },
    )
}

// ---------------------------------------------------------------------------
// Without the archives
// ---------------------------------------------------------------------------

/// A host still calls these; they report that they solved nothing, and
/// [`AVAILABLE`] is what tells it to take the dense ladder instead.
#[cfg(not(sundials))]
mod stub {
    pub fn reset_caches() {}

    #[allow(clippy::too_many_arguments)]
    pub fn solve(
        _handle: u32,
        _n: usize,
        _pat: &super::Pattern,
        _nominal: &[f64],
        _guess: &[f64],
        _x: &mut [f64],
        _eq_index: u32,
        _time: f64,
        _has_jacobian: bool,
        _eval: &mut dyn FnMut(&[f64], &mut [f64]),
        _assemble: &mut dyn FnMut(&[f64], &mut [f64]),
    ) -> bool {
        false
    }
}

#[cfg(not(sundials))]
pub use stub::{reset_caches, solve};

#[cfg(not(sundials))]
pub fn gb_solve(_req: &mut openmodelica_solvers::gbode::nls_hook::GbNlsRequest) -> bool {
    false
}
