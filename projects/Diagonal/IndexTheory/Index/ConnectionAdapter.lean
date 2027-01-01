import DifferentialGeometry.Geometry.Connection.ConnectionForm
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import IndexTheory.Index.MovingFrames4

/-!
# Variable-frame curvature covariance

This module differentiates the connection transition law. In particular, the
curvature transformation is a conclusion, rather than an extra hypothesis in
the pointwise invariant-polynomial calculation. The local connection and
curvature are the actual upstream definitions.
-/

namespace IndexTheory.Index

noncomputable section
open DifferentialGeometry.Geometry.Connection Filter
open scoped Topology ContDiff

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fderiv_bundleMapCovDeriv
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x) (X Y : V) (u : E) :
    fderiv ℝ (fun y => bundleMapCovDeriv A C J y Y u) x X =
      fderiv ℝ (fderiv ℝ J) x X Y u +
        fderiv ℝ C x X Y (J x u) + C x Y (fderiv ℝ J x X u) -
        (fderiv ℝ J x X (A x Y u) + J x (fderiv ℝ A x X Y u)) := by
  have hJ' := hJ.differentiableAt (by norm_num)
  have hdJ := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hCJ := ((hC.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hJ'.hasFDerivAt.clm_apply (hasFDerivAt_const u x)))
  have hJA := hJ'.hasFDerivAt.clm_apply
    ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
      (hasFDerivAt_const u x))
  have hdJJ := (hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hasFDerivAt_const u x)
  rw [show (fun y => bundleMapCovDeriv A C J y Y u) =
    (fun y => fderiv ℝ J y Y u + C y Y (J y u) - J y (A y Y u)) from rfl,
    ((hdJJ.fun_add hCJ).fun_sub hJA).fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel_nf

/-- Naturality of the actual local curvature under a parallel bundle map.
The first-order law is required on a neighborhood, so its derivative vanishes;
the second derivative of the variable transition cancels by symmetry. No
invertibility, metric or spin structure is required. -/
theorem connectionFormCurvature_naturality
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x)
    (htrans : ∀ᶠ y in 𝓝 x, ∀ X u,
      fderiv ℝ J y X u + C y X (J y u) = J y (A y X u))
    (X Y : V) (u : E) :
    connectionFormCurvature C x X Y (J x u) =
      J x (connectionFormCurvature A x X Y u) := by
  have hzero : ∀ᶠ y in 𝓝 x, ∀ Z v, bundleMapCovDeriv A C J y Z v = 0 :=
    htrans.mono fun y hy Z v => sub_eq_zero.mpr (hy Z v)
  have hzeroAt := hzero.self_of_nhds
  have hd (Z : V) : fderiv ℝ (fun y => bundleMapCovDeriv A C J y Z u) x = 0 :=
    (show (fun y => bundleMapCovDeriv A C J y Z u) =ᶠ[𝓝 x] (fun _ => 0) from
      hzero.mono fun y hy => hy Z u).fderiv_eq.trans (fderiv_const_apply (0 : W))
  have hc : connectionFormCurvature C x X Y (J x u) =
      J x (connectionFormCurvature A x X Y u) +
        bundleMapCovDeriv A C J x X (A x Y u) -
        bundleMapCovDeriv A C J x Y (A x X u) +
        connectionFormCovDeriv C (fun y => bundleMapCovDeriv A C J y Y u) X x -
        connectionFormCovDeriv C (fun y => bundleMapCovDeriv A C J y X u) Y x := by
    simp only [connectionFormCovDeriv]
    rw [fderiv_bundleMapCovDeriv hA hC hJ X Y u,
      fderiv_bundleMapCovDeriv hA hC hJ Y X u]
    simp only [bundleMapCovDeriv, connectionFormCurvature, map_add, map_sub]
    rw [(hJ.isSymmSndFDerivAt (by norm_num)).eq X Y]
    abel_nf
  simpa only [connectionFormCovDeriv, hd, zero_apply, hzeroAt,
    map_zero, add_zero, sub_zero] using hc

/-- Gauge covariance from the differentiated connection transformation.
For `e' = e g`, take `A` to be the primed connection and `C` the old one;
then this says `Ω' = g⁻¹ Ω g`. The transition is allowed to vary with the base. -/
theorem connectionFormCurvature_gauge
    {A C : V → V →L[ℝ] E →L[ℝ] E} {g : V → E ≃L[ℝ] E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hg : ContDiffAt ℝ 2 (fun y => (g y).toContinuousLinearMap) x)
    (htrans : ∀ᶠ y in 𝓝 x, ∀ X u,
      fderiv ℝ (fun z => (g z).toContinuousLinearMap) y X u + C y X (g y u) =
        g y (A y X u))
    (X Y : V) (u : E) :
    connectionFormCurvature A x X Y u =
      (g x).symm (connectionFormCurvature C x X Y (g x u)) := by
  apply (g x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (connectionFormCurvature_naturality hA hC hg htrans X Y u).symm

/-- The endomorphism-valued local curvature, bundling the upstream pointwise
formula without changing its sign or ordered-pair convention. -/
def connectionFormCurvatureEnd (A : V → V →L[ℝ] E →L[ℝ] E)
    (x X Y : V) : E →L[ℝ] E :=
  fderiv ℝ A x X Y - fderiv ℝ A x Y X +
    (A x X).comp (A x Y) - (A x Y).comp (A x X)

@[simp] theorem connectionFormCurvatureEnd_apply
    (A : V → V →L[ℝ] E →L[ℝ] E) (x X Y : V) (u : E) :
    connectionFormCurvatureEnd A x X Y u = connectionFormCurvature A x X Y u := rfl

/-- The genuine Cartan curvature as a continuous alternating two-form at a
point. No smoothness hypothesis is needed for this algebraic bundling of the
upstream derivative; differentiability is needed in the transformation law. -/
def connectionFormCurvatureTwoForm (A : V → V →L[ℝ] E →L[ℝ] E) (x : V) :
    V [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) where
  toFun v := connectionFormCurvatureEnd A x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [connectionFormCurvatureEnd, map_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    all_goals abel
  map_update_smul' v i c a := by
    fin_cases i <;> simp [connectionFormCurvatureEnd, map_smul,
      ContinuousLinearMap.smul_comp]
    all_goals module
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      simp [connectionFormCurvatureEnd, hv]
    · change v 1 = v 0 at hv
      simp [connectionFormCurvatureEnd, hv]
    · exact False.elim (hij rfl)
  cont := by
    simp only [connectionFormCurvatureEnd]
    fun_prop

@[simp] theorem connectionFormCurvatureTwoForm_apply
    (A : V → V →L[ℝ] E →L[ℝ] E) (x : V) (v : Fin 2 → V) (u : E) :
    connectionFormCurvatureTwoForm A x v u =
      connectionFormCurvature A x (v 0) (v 1) u := rfl

section ActualConnection

open Bundle Manifold Set
open scoped Manifold

variable {B : V → Type*} [TopologicalSpace (TotalSpace E B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle E B] [VectorBundle ℝ E B]
  [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ E B 𝓘(ℝ, V)]

/-- The local form of an actual covariant derivative over a vector-space chart.
This uses the upstream connection form without choosing a global frame. -/
def modelConnectionForm (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x : V) : V →L[ℝ] E →L[ℝ] E :=
  (cov.connectionForm e x).comp
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm.toContinuousLinearMap

/-- The differentiated transition law for genuine local trivializations. -/
theorem modelConnectionForm_coordChange
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (X : V) (u : E) :
    fderiv ℝ (fun y => (e'.coordChangeL ℝ e y).toContinuousLinearMap) x X u +
      modelConnectionForm cov e x X (e'.coordChangeL ℝ e x u) =
        e'.coordChangeL ℝ e x (modelConnectionForm cov e' x X u) := by
  have hg := (contMDiffAt_coordChangeL (IB := 𝓘(ℝ, V))
    (n := (∞ : WithTop ℕ∞)) hx' hx).contDiffAt.differentiableAt (by simp)
  have hd := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  simp only [ContinuousLinearEquiv.coe_coe] at hd
  have h := cov.connectionForm_coordChange e e' hx hx'
    ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm X) u
  rw [DifferentialGeometry.mvfderiv_model_apply_eq_fderiv, hd] at h
  simpa only [modelConnectionForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.coe_coe, add_apply, zero_apply, map_zero, zero_add] using h.symm

/-- Smoothness of the coordinate connection supplied by a smooth covariant
derivative. Finite dimensionality is used to recover smoothness of the
operator-valued coefficient from its evaluations. -/
theorem contDiffAt_modelConnectionForm [FiniteDimensional ℝ V]
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] {x : V} (hx : x ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (modelConnectionForm cov e) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y : V => (⟨y, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) y).symm X⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hA := (cov.contMDiffOn_connectionForm hcov e).contMDiffAt
    ((e.open_baseSet.preimage
      (FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V) : V → Type _))).mem_nhds
        (show (⟨x, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) x).symm X⟩ : TangentBundle 𝓘(ℝ, V) V) ∈
            TotalSpace.proj ⁻¹' e.baseSet from hx))
  exact hA.comp x hs.contMDiffAt

/-- Curvature in one genuine local trivialization of a covariant derivative.
The domain need only be a chart domain; the definition outside the base set is
irrelevant to all overlap statements below. -/
def modelConnectionCurvature (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x X Y : V) (u : E) : E :=
  connectionFormCurvature (modelConnectionForm cov e) x X Y u

/-- Curvature covariance on an actual overlap, with the variable transition
and all derivative hypotheses supplied by the smooth bundle and connection.
This establishes the differentiating step preceding invariant-polynomial
descent; it does not assert existence of a global trivialization. -/
theorem modelConnectionCurvature_coordChange [FiniteDimensional ℝ V]
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (X Y : V) (u : E) :
    modelConnectionCurvature cov e' x X Y u =
      (e'.coordChangeL ℝ e x).symm
        (modelConnectionCurvature cov e x X Y (e'.coordChangeL ℝ e x u)) := by
  apply connectionFormCurvature_gauge
    ((contDiffAt_modelConnectionForm cov hcov e' hx').differentiableAt (by simp))
    ((contDiffAt_modelConnectionForm cov hcov e hx).differentiableAt (by simp))
    ((contMDiffAt_coordChangeL (IB := 𝓘(ℝ, V))
      (n := (∞ : WithTop ℕ∞)) hx' hx).contDiffAt.of_le (by simp))
  filter_upwards [e.open_baseSet.mem_nhds hx, e'.open_baseSet.mem_nhds hx'] with y hy hy'
  exact modelConnectionForm_coordChange cov e e' hy hy'

/-- Matrix coefficients of the genuine local curvature in a fixed model basis.
The frame may vary: its variation is already included in `modelConnectionForm`.
-/
def modelCurvatureMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x X Y : V) : Matrix n n ℝ :=
  LinearMap.toMatrix b b
    (connectionFormCurvatureEnd (modelConnectionForm cov e) x X Y).toLinearMap

/-- The usual matrix conjugation law follows from the actual overlap theorem.
Both matrices of the transition are derived from the same bundle transition. -/
theorem modelCurvatureMatrix_coordChange [FiniteDimensional ℝ V]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ E)
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (X Y : V) :
    modelCurvatureMatrix b cov e' x X Y =
      LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).symm.toLinearMap *
        modelCurvatureMatrix b cov e x X Y *
          LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).toLinearMap := by
  simp only [modelCurvatureMatrix, ← LinearMap.toMatrix_mul]
  congr 1
  ext u
  exact modelConnectionCurvature_coordChange cov hcov e e' hx hx' X Y u

/-- Frame independence of the trace pairing of two actual curvature values.
Alternating the four vector arguments gives the trace of `Ω ∧ Ω`. -/
theorem modelCurvatureMatrix_trace_pair_coordChange [FiniteDimensional ℝ V]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ E)
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (X Y Z T : V) :
    (modelCurvatureMatrix b cov e' x X Y * modelCurvatureMatrix b cov e' x Z T).trace =
      (modelCurvatureMatrix b cov e x X Y * modelCurvatureMatrix b cov e x Z T).trace := by
  let P := LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).toLinearMap
  let Q := LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b
      ((e'.coordChangeL ℝ e x).toLinearMap *
        (e'.coordChangeL ℝ e x).symm.toLinearMap) = 1
    rw [show (e'.coordChangeL ℝ e x).toLinearMap *
        (e'.coordChangeL ℝ e x).symm.toLinearMap = 1 by
      ext u
      exact ContinuousLinearEquiv.apply_symm_apply _ u,
      LinearMap.toMatrix_one]
  rw [modelCurvatureMatrix_coordChange b cov hcov e e' hx hx',
    modelCurvatureMatrix_coordChange b cov hcov e e' hx hx']
  change (Q * _ * P * (Q * _ * P)).trace = _
  rw [mul_assoc, ← mul_assoc P, ← mul_assoc P, hPQ, one_mul,
    ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hPQ, one_mul]

/-- Actual scalar curvature two-forms in a local frame, evaluated in the model
fiber basis. These are pointwise continuous alternating forms; global smooth
section gluing is a further step. -/
def modelCurvatureTwoFormMatrix {n : Type*}
    (b : Module.Basis n ℝ E) (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x : V) : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  fun i j => ((b.coord i).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ E (b j))).compContinuousAlternatingMap
      (connectionFormCurvatureTwoForm (modelConnectionForm cov e) x)

@[simp] theorem modelCurvatureTwoFormMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x : V) (i j : n) (v : Fin 2 → V) :
    modelCurvatureTwoFormMatrix b cov e x i j v =
      modelCurvatureMatrix b cov e x (v 0) (v 1) i j := by
  change (b.coord i) (connectionFormCurvatureTwoForm
    (modelConnectionForm cov e) x v (b j)) = _
  rw [connectionFormCurvatureTwoForm_apply]
  simp only [modelCurvatureMatrix, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    ContinuousLinearMap.coe_coe, connectionFormCurvatureEnd_apply]

/-- The two-form matrix obeys the precise module-valued matrix law consumed by
the existing Pontryagin invariant-polynomial API. -/
theorem modelCurvatureTwoFormMatrix_coordChange [FiniteDimensional ℝ V]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ E)
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    modelCurvatureTwoFormMatrix b cov e' x =
      scalarMatrixLeft (LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).symm.toLinearMap)
        (scalarMatrixRight (modelCurvatureTwoFormMatrix b cov e x)
          (LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).toLinearMap)) := by
  ext i j v
  have h := congrArg (fun A : Matrix n n ℝ => A i j)
    (modelCurvatureMatrix_coordChange b cov hcov e e' hx hx' (v 0) (v 1))
  rw [Matrix.mul_assoc] at h
  simpa [scalarMatrixLeft, scalarMatrixRight, Matrix.mul_apply,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

private def fiberTwoFormWedgeBilinear : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
    (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin 4]→L[ℝ] ℝ) where
  toFun α :=
    { toFun := fun β => ContinuousAlternatingMap.wedgeProduct α β
        (ContinuousLinearMap.mul ℝ ℝ)
      map_add' := fun β γ => ContinuousAlternatingMap.wedge_add α β γ _
      map_smul' := fun c β => ContinuousAlternatingMap.wedge_smul c α β _ }
  map_add' α β := by
    ext γ : 1
    exact ContinuousAlternatingMap.add_wedge α β γ _
  map_smul' c α := by
    ext β : 1
    exact ContinuousAlternatingMap.smul_wedge c α β _

/-- The first Pontryagin four-form polynomial at a point, now applied to the
curvature of an actual local connection. This is the same `-1/(8π²)`
normalization and exterior product as `pontryaginForm4`. -/
def modelPontryaginFourFormAt (b : Module.Basis (Fin 4) ℝ E)
    (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x : V) : V [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2))) • bilinearMatrixTrace fiberTwoFormWedgeBilinear
    (modelCurvatureTwoFormMatrix b cov e x) (modelCurvatureTwoFormMatrix b cov e x)

/-- Actual local connection curvatures give equal Pontryagin four-forms on
overlaps. The conclusion combines the differentiated transition law with the
existing invariant-polynomial proof. Smooth global section descent and
comparison with the topological Pontryagin class remain separate. -/
theorem modelPontryaginFourFormAt_coordChange [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 4) ℝ E) (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : V}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    modelPontryaginFourFormAt b cov e' x = modelPontryaginFourFormAt b cov e x := by
  let P := LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).toLinearMap
  let Q := LinearMap.toMatrix b b (e'.coordChangeL ℝ e x).symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b
      ((e'.coordChangeL ℝ e x).toLinearMap *
        (e'.coordChangeL ℝ e x).symm.toLinearMap) = 1
    rw [show (e'.coordChangeL ℝ e x).toLinearMap *
        (e'.coordChangeL ℝ e x).symm.toLinearMap = 1 by
      ext u
      exact ContinuousLinearEquiv.apply_symm_apply _ u,
      LinearMap.toMatrix_one]
  unfold modelPontryaginFourFormAt
  rw [modelCurvatureTwoFormMatrix_coordChange b cov hcov e e' hx hx']
  congr 1
  exact bilinearMatrixTrace_conjugate fiberTwoFormWedgeBilinear P Q hPQ _

/-- Compatibility with the existing bundled smooth-form polynomial. Once the
actual curvature coefficients have been packaged as smooth two-forms, the
pointwise overlap theorem applies to exactly `pontryaginForm4`, with no new
normalization or exterior product. The coefficient identification is the only
remaining input to this representation lemma. -/
theorem pontryaginForm4_apply_eq_modelPontryaginFourFormAt
    (b : Module.Basis (Fin 4) ℝ E) (cov : CovariantDerivative 𝓘(ℝ, V) E B)
    (e : Trivialization E (TotalSpace.proj : TotalSpace E B → V))
    [MemTrivializationAtlas e] (x : V)
    (Ω : Fin 4 → Fin 4 → DifferentialGeometry.DifferentialForm 𝓘(ℝ, V) V 2)
    (hΩ : ∀ i j, Ω i j x = modelCurvatureTwoFormMatrix b cov e x i j) :
    pontryaginForm4 Ω x = modelPontryaginFourFormAt b cov e x := by
  let ev : DifferentialGeometry.DifferentialForm 𝓘(ℝ, V) V 4 →ₗ[ℝ]
      (V [⋀^Fin 4]→L[ℝ] ℝ) :=
    { toFun := fun α => α x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev ((-(1 / (8 * Real.pi ^ 2))) •
    ∑ i, ∑ j, DifferentialGeometry.DifferentialForm.wedge (Ω i j) (Ω j i)) = _
  simp only [map_smul, map_sum]
  change (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct (Ω i j x) (Ω j i x)
      (ContinuousLinearMap.mul ℝ ℝ)) = _
  simp only [hΩ]
  rfl

end ActualConnection

end
end IndexTheory.Index
