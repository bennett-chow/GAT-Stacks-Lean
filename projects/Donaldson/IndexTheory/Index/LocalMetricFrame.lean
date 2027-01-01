import IndexTheory.Index.ManifoldPontryagin
import IndexTheory.Index.MetricPontryaginForm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-!
# Cartan coefficients from orthonormal frames on open domains

A frame is required to be smooth only on its open domain. It may be a coframe
along a parametrization into an arbitrary manifold. The sign is the column
convention `d + ω`, hence the negative of the upstream principal coframe form.

The differentiated curvature is identified with the actual covariant curvature
under arbitrary smooth parameterizations. Metric adapters install the chosen
Riemannian metric on the tangent fibers while preserving their topology. They
provide local frame existence, the first Cartan torsion identity, exact gauge
transformation laws, and the intrinsic Pontryagin four-form comparison. No
global smooth frame or rank condition on the parameterization is assumed.
-/

namespace IndexTheory.Index

noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- The actual metric Cartan coefficient along a parametrized coframe. -/
def parametrizedCartanFrameConnection (cov : CovariantDerivative I F B)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) : V →L[ℝ] F →L[ℝ] F :=
  (-cov.coframeConnectionForm (IP := 𝓘(ℝ, V)) q x).comp
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_tangentOfParameter
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (X : V) :
    ContMDiffAt 𝓘(ℝ, V) I.tangent ∞
      (fun y => (⟨f y, mfderiv 𝓘(ℝ, V) I f y
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) y).symm X)⟩ : TangentBundle I M)) x := by
  have hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y : V => (⟨y, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) y).symm X⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf

/-- Smoothness of Cartan coefficients from a genuine coframe smooth on an
open parameter domain. No smooth extension outside that domain is assumed. -/
theorem contDiffAt_parametrizedCartanFrameConnection
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (parametrizedCartanFrameConnection cov q) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  apply contMDiffAt_clm_of_pointwise
  intro u
  have hK := (cov.contMDiff_connector hcov).contMDiffAt.comp x
    (contMDiffAt_tangentOfParameter ((hq u).contMDiffAt (hU.mem_nhds hx)) X)
  let a := stdOrthonormalBasis ℝ F
  have hs : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞
      (fun y : V => ∑ i,
        inner ℝ ((q y).symm (a i))
          (cov.connector (⟨f y, (q y).symm u⟩ : TotalSpace F B)
            (mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F))
              (fun z => (⟨f z, (q z).symm u⟩ : TotalSpace F B)) y
                ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
                  (I := 𝓘(ℝ, V)) y).symm X))) • a i) x := by
    apply ContMDiffAt.sum
    intro i _
    exact ((((hq (a i)).contMDiffAt (hU.mem_nhds hx)).inner_bundle hK).smul contMDiffAt_const)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  simp only [parametrizedCartanFrameConnection, ContinuousLinearMap.comp_apply, neg_apply]
  rw [cov.coframeConnectionForm_apply q
    (fun v => ((hq v).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)), neg_neg]
  rw [← a.sum_repr (q y _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [a.repr_apply_apply]
  congr 1
  simpa only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe] using
    (q y).inner_map_map ((q y).symm (a i)) _


omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [IsContMDiffRiemannianBundle I ∞ F B] in
/-- The sign of the local coefficient is fixed by the actual connector:
`ω(X)u` is the coframe coordinate of the derivative of its `u` frame vector. -/
theorem parametrizedCartanFrameConnection_apply
    (cov : CovariantDerivative I F B) {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x) (X : V) (u : F) :
    parametrizedCartanFrameConnection cov q x X u =
      q x (cov.connector (⟨f x, (q x).symm u⟩ : TotalSpace F B)
        (mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F))
          (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x
            ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(ℝ, V)) x).symm X))) := by
  simp only [parametrizedCartanFrameConnection, ContinuousLinearMap.comp_apply,
    neg_apply, cov.coframeConnectionForm_apply q hq, neg_neg,
    ContinuousLinearEquiv.coe_coe]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] in
/-- A smooth metric connection has skew-adjoint Cartan coefficients in each
local orthonormal frame, including frames along a parametrization. -/
theorem parametrizedCartanFrameConnection_mem_skewAdjoint
    {cov : CovariantDerivative I F B} (hmetric : cov.IsMetricCompatible)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x) (X : V) :
    parametrizedCartanFrameConnection cov q x X ∈
      skewAdjoint.submodule ℝ (F →L[ℝ] F) :=
  (skewAdjoint.submodule ℝ (F →L[ℝ] F)).neg_mem
    (hmetric.coframeConnectionForm_mem_skewAdjoint q hq
      ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) x).symm X))

/-- Skew curvature is produced by metric compatibility and local frame
smoothness. The curvature has the `dω + ω ∧ ω` column convention. -/
theorem parametrizedCartanFrameCurvature_mem_skewAdjoint
    {cov : CovariantDerivative I F B} (hcov : cov.ContMDiffCovariantDerivative ∞)
    (hmetric : cov.IsMetricCompatible)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (X Y : V) :
    connectionFormCurvatureEnd (parametrizedCartanFrameConnection cov q) x X Y ∈
      skewAdjoint.submodule ℝ (F →L[ℝ] F) := by
  apply connectionFormCurvatureEnd_mem_skewAdjoint
    ((contDiffAt_parametrizedCartanFrameConnection cov hcov q hU hq hx).differentiableAt
      (by simp))
  filter_upwards [hU.mem_nhds hx] with y hy Z
  exact parametrizedCartanFrameConnection_mem_skewAdjoint hmetric q
    (fun u => ((hq u).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)) Z

/-- Coordinates of the local orthonormal frame in any actual bundle chart. -/
def parametrizedCoframeCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) : F →L[ℝ] F :=
  (e.continuousLinearMapAt ℝ (f x)).comp
    (q x).symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [IsContMDiffRiemannianBundle I ∞ F B]
    [ContMDiffVectorBundle ∞ F B I] in
/-- Coordinates of a locally smooth orthonormal frame are smooth inside the
actual bundle chart; no extension assumption is imposed. -/
theorem contDiffAt_parametrizedCoframeCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V} {n : ℕ∞ω}
    [ContMDiffVectorBundle n F B I]
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (he : f x ∈ e.baseSet) :
    ContDiffAt ℝ n (parametrizedCoframeCoordinates e q) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro u
  have h := (e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp (hq u)
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy ((q y).symm u)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [IsContMDiffRiemannianBundle I ∞ F B] in
/-- The actual first-order transition from an orthonormal frame to a bundle
chart. This is `dJ + A J = J ω`; its derivative yields curvature comparison. -/
theorem parametrizedCartanFrameConnection_chartTransition
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (he : f x ∈ e.baseSet) (X : V) (u : F) :
    fderiv ℝ (parametrizedCoframeCoordinates e q) x X u +
      chartConnectionForm cov e f x X (parametrizedCoframeCoordinates e q x u) =
        parametrizedCoframeCoordinates e q x
          (parametrizedCartanFrameConnection cov q x X u) := by
  rw [parametrizedCartanFrameConnection_apply cov q hq]
  simp only [parametrizedCoframeCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]
  rw [cov.connector_mfderiv_eq e he ((hq u).mdifferentiableAt (by simp)),
    e.continuousLinearMapAt_symmL he,
    DifferentialGeometry.mvfderiv_model_apply_eq_fderiv]
  have hd := (((contDiffAt_parametrizedCoframeCoordinates e q hq he).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  have hd' := congrArg (fun L => L X) hd
  simpa only [parametrizedCoframeCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, add_apply, zero_apply, map_zero,
    zero_add, chartConnectionForm, ContinuousLinearEquiv.apply_symm_apply] using congrArg
      (fun v => v + chartConnectionForm cov e f x X
        (e.continuousLinearMapAt ℝ (f x) ((q x).symm u))) hd'.symm


/-- Differentiating the chart transition identifies the actual Cartan
curvature of a local orthonormal frame with chart curvature. -/
theorem parametrizedCartanFrameCurvature_chartTransition
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (he : f x ∈ e.baseSet) (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e f) x X Y
        (parametrizedCoframeCoordinates e q x u) =
      parametrizedCoframeCoordinates e q x
        (connectionFormCurvature (parametrizedCartanFrameConnection cov q) x X Y u) := by
  have hqAt u := (hq u).contMDiffAt (hU.mem_nhds hx)
  have hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x := by
    have hh := hqAt 0
    rw [Bundle.contMDiffAt_totalSpace] at hh
    exact hh.1
  apply connectionFormCurvature_naturality
    ((contDiffAt_parametrizedCartanFrameConnection cov hcov q hU hq hx).differentiableAt
      (by simp))
    ((contDiffAt_chartConnectionForm cov hcov e hf he).differentiableAt (by simp))
    ((contDiffAt_parametrizedCoframeCoordinates e q hqAt he).of_le (by norm_num))
  filter_upwards [hU.mem_nhds hx,
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy hye
  exact parametrizedCartanFrameConnection_chartTransition cov e q
    (fun v => ((hq v).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)) hye

/-- Solving the chart comparison gives the exact column-frame curvature:
`Ω = J⁻¹ R_chart J`. Only the frame's actual open domain is used. -/
theorem parametrizedCartanFrameCurvature_eq_chartCurvature
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (he : f x ∈ e.baseSet) (X Y : V) (u : F) :
    connectionFormCurvature (parametrizedCartanFrameConnection cov q) x X Y u =
      q x (e.symmL ℝ (f x)
        (connectionFormCurvature (chartConnectionForm cov e f) x X Y
          (e.continuousLinearMapAt ℝ (f x) ((q x).symm u)))) := by
  change _ = q x (e.symmL ℝ (f x)
    (connectionFormCurvature (chartConnectionForm cov e f) x X Y
      (parametrizedCoframeCoordinates e q x u)))
  rw [parametrizedCartanFrameCurvature_chartTransition cov hcov e q hU hq hx he]
  simp only [parametrizedCoframeCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    e.symmL_continuousLinearMapAt he, LinearIsometryEquiv.apply_symm_apply]



/-- Changing between two genuine local orthonormal frames conjugates the
Cartan curvature. The differentiated chart transition above supplies the
curvature law, rather than an assumed curvature transformation. -/
theorem parametrizedCartanFrameCurvature_coordChange
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F)
    {U U' : Set V} (hU : IsOpen U) (hU' : IsOpen U')
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    (hr : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) U')
    {x : V} (hx : x ∈ U) (hx' : x ∈ U') (X Y : V) (u : F) :
    connectionFormCurvature (parametrizedCartanFrameConnection cov r) x X Y u =
      r x ((q x).symm
        (connectionFormCurvature (parametrizedCartanFrameConnection cov q) x X Y
          (q x ((r x).symm u)))) := by
  let e := trivializationAt F B (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F B (f x)
  rw [parametrizedCartanFrameCurvature_eq_chartCurvature cov hcov e r hU' hr hx' he,
    parametrizedCartanFrameCurvature_eq_chartCurvature cov hcov e q hU hq hx he]
  simp only [LinearIsometryEquiv.symm_apply_apply]

/-- Each prescribed orthonormal coframe extends to a smooth frame on a
neighborhood. Its connection coefficients along a smooth local
parametrization therefore have all the regularity required above. -/
theorem exists_local_parametrizedCartanFrame
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} {U : Set V} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, V) I ∞ f U) {x : V} (hx : x ∈ U)
    (q₀ : B (f x) ≃ₗᵢ[ℝ] F) :
    ∃ W : Set V, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F,
        q x = q₀ ∧
        (∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
          (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) W) ∧
        ∀ y ∈ W, ContDiffAt ℝ ∞ (parametrizedCartanFrameConnection cov q) y := by
  obtain ⟨O, hO, hxO, r, hrx, hr⟩ :=
    LinearIsometryEquiv.exists_contMDiff_coframe (I := I) (n := ∞) (f x) q₀
  let W := U ∩ f ⁻¹' O
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU hO
  have hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (r (f y)).symm u⟩ : TotalSpace F B)) W := by
    intro u
    exact (hr u).comp (hf.mono inter_subset_left) (fun y hy => hy.2)
  exact ⟨W, hW, ⟨hx, hxO⟩, inter_subset_left, fun y => r (f y), hrx, hq,
    fun y hy => contDiffAt_parametrizedCartanFrameConnection cov hcov _ hW hq hy⟩


/-- The curvature two-form matrix produced by a local orthonormal frame. -/
def parametrizedFrameCurvatureTwoFormMatrix {n : Type*}
    (b : Module.Basis n ℝ F) (cov : CovariantDerivative I F B)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) :
    Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ) := fun i j =>
  ((b.coord i).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ F (b j))).compContinuousAlternatingMap
      (connectionFormCurvatureTwoForm (parametrizedCartanFrameConnection cov q) x)

/-- The matrix-valued curvature comparison with an actual bundle chart. -/
theorem parametrizedFrameCurvatureTwoFormMatrix_eq_chart
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (he : f x ∈ e.baseSet) :
    let J := (q x).symm.toContinuousLinearEquiv.trans
      (e.continuousLinearEquivAt ℝ (f x) he)
    parametrizedFrameCurvatureTwoFormMatrix b cov q x =
      scalarMatrixLeft (LinearMap.toMatrix b b J.symm.toLinearMap)
        (scalarMatrixRight (chartCurvatureTwoFormMatrix b cov e f x)
          (LinearMap.toMatrix b b J.toLinearMap)) := by
  intro J
  ext i j v
  have hEnd : connectionFormCurvatureEnd (parametrizedCartanFrameConnection cov q)
      x (v 0) (v 1) = J.symm.toContinuousLinearMap.comp
        ((connectionFormCurvatureEnd (chartConnectionForm cov e f) x (v 0) (v 1)).comp
          J.toContinuousLinearMap) := by
    ext u
    have h := parametrizedCartanFrameCurvature_eq_chartCurvature cov hcov e q hU hq hx he
      (v 0) (v 1) u
    change connectionFormCurvature (parametrizedCartanFrameConnection cov q) x
      (v 0) (v 1) u = q x ((e.continuousLinearEquivAt ℝ (f x) he).symm
        (connectionFormCurvature (chartConnectionForm cov e f) x (v 0) (v 1)
          (e.continuousLinearEquivAt ℝ (f x) he ((q x).symm u))))
    rw [e.coe_continuousLinearEquivAt_eq, e.symm_continuousLinearEquivAt_eq]
    exact h
  have hm := congrArg (fun A : F →L[ℝ] F => LinearMap.toMatrix b b A.toLinearMap) hEnd
  have hm' := congrArg (fun A : Matrix n n ℝ => A i j) hm
  simp only [ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp b b b] at hm'
  simpa [parametrizedFrameCurvatureTwoFormMatrix, chartCurvatureTwoFormMatrix,
    LinearMap.toMatrix_apply, scalarMatrixLeft, scalarMatrixRight, Matrix.mul_apply,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hm'

private def frameTwoFormWedgeBilinear : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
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

/-- The Cartan Pontryagin polynomial of the genuine local orthonormal frame,
with the required `-1/(8π²)` normalization. -/
def parametrizedFramePontryaginFourFormAt (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) : V [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2))) • bilinearMatrixTrace frameTwoFormWedgeBilinear
    (parametrizedFrameCurvatureTwoFormMatrix b cov q x)
    (parametrizedFrameCurvatureTwoFormMatrix b cov q x)

/-- The actual orthonormal-frame Cartan polynomial agrees with the actual
chart polynomial. All differentiated transition terms have been accounted for
by the curvature comparison, so this is usable for local descent. -/
theorem parametrizedFramePontryaginFourFormAt_eq_chart
    (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (he : f x ∈ e.baseSet) :
    parametrizedFramePontryaginFourFormAt b cov q x =
      chartPontryaginFourFormAt b cov e f x := by
  let J := (q x).symm.toContinuousLinearEquiv.trans
    (e.continuousLinearEquivAt ℝ (f x) he)
  let P := LinearMap.toMatrix b b J.toLinearMap
  let Q := LinearMap.toMatrix b b J.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b (J.toLinearMap * J.symm.toLinearMap) = 1
    rw [show J.toLinearMap * J.symm.toLinearMap = 1 by
      ext u
      exact J.apply_symm_apply u, LinearMap.toMatrix_one]
  unfold parametrizedFramePontryaginFourFormAt
  rw [parametrizedFrameCurvatureTwoFormMatrix_eq_chart b cov hcov e q hU hq hx he]
  change _ • bilinearMatrixTrace frameTwoFormWedgeBilinear
    (scalarMatrixLeft Q (scalarMatrixRight _ P))
    (scalarMatrixLeft Q (scalarMatrixRight _ P)) = _
  rw [bilinearMatrixTrace_conjugate frameTwoFormWedgeBilinear P Q hPQ]
  rfl

section ModelCurvature

variable {C : V → Type*} [TopologicalSpace (TotalSpace F C)]
  [∀ x, NormedAddCommGroup (C x)] [∀ x, InnerProductSpace ℝ (C x)]
  [FiberBundle F C] [VectorBundle ℝ F C]
  [ContMDiffVectorBundle ∞ F C 𝓘(ℝ, V)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ F C]

/-- The existing model-frame coefficients require only local frame
smoothness at the point where their derivative is taken. -/
theorem contDiffAt_modelCartanFrameConnection
    (cov : CovariantDerivative 𝓘(ℝ, V) F C)
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    (q : ∀ y, C y ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F C)) U)
    {x : V} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (modelCartanFrameConnection cov q) x :=
  contDiffAt_parametrizedCartanFrameConnection cov hcov (f := id) q hU hq hx

omit [FiniteDimensional ℝ V] [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ F C] in
/-- The actual covariant derivative in local model-frame coordinates. -/
theorem modelCartanFrame_covariantDerivative
    (cov : CovariantDerivative 𝓘(ℝ, V) F C)
    (q : ∀ y, C y ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F C)) x)
    {s : ∀ y, C y}
    (hs : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F))
      (fun y => (⟨y, s y⟩ : TotalSpace F C)) x) (X : V) :
    q x (cov s x ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm X)) =
        connectionFormCovDeriv (modelCartanFrameConnection cov q)
          (fun y => q y (s y)) X x := by
  rw [cartanFrame_covariantDerivative cov q hq hs,
    DifferentialGeometry.mvfderiv_model_apply_eq_fderiv,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

open DifferentialGeometry.Geometry.Curvature in
/-- The local Cartan curvature is the actual bundle Riemann operator in the
orthonormal frame. The frame is smooth only on `U`; smooth section extensions
are used solely to evaluate the already defined intrinsic curvature. -/
theorem modelCartanFrameCurvature_eq_riemannOp
    (cov : CovariantDerivative 𝓘(ℝ, V) F C)
    [hcov : cov.ContMDiffCovariantDerivative ∞]
    (q : ∀ y, C y ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F C)) U)
    {x : V} (hx : x ∈ U) (X Y : V) (u : F) :
    connectionFormCurvatureEnd (modelCartanFrameConnection cov q) x X Y u =
      q x (riemannOp cov x
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) x).symm X)
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) x).symm Y) ((q x).symm u)) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨s, hsx⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, V))
    (F := F) (V := C) (n := (⊤ : ℕ∞)) x ((q x).symm u)
  let vf (W : V) : ∀ y : V, TangentSpace 𝓘(ℝ, V) y := fun y =>
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) y).symm W
  have hvf (W : V) : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (T% (vf W)) := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hcvs (W : V) : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) ∞
      (T% (covApply cov (vf W) s)) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn (hvf W) (by simpa using s.contMDiff)
  have hqAt {y : V} (hy : y ∈ U) v := ((hq v).contMDiffAt (hU.mem_nhds hy)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have htrans (W : V) :
      (fun y => q y (covApply cov (vf W) s y)) =ᶠ[𝓝 x]
        connectionFormCovDeriv (modelCartanFrameConnection cov q)
          (fun y => q y (s y)) W := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact modelCartanFrame_covariantDerivative cov q (hqAt hy)
      ((s.contMDiff y).mdifferentiableAt (by simp)) W
  have hiter (W Z : V) :
      connectionFormCovDeriv (modelCartanFrameConnection cov q)
        (connectionFormCovDeriv (modelCartanFrameConnection cov q)
          (fun y => q y (s y)) W) Z x =
        q x (cov (covApply cov (vf W) s) x (vf Z x)) := by
    rw [modelCartanFrame_covariantDerivative cov q (hqAt hx)
      (((hcvs W) x).mdifferentiableAt (by simp))]
    unfold connectionFormCovDeriv
    rw [(htrans W).fderiv_eq, (htrans W).self_of_nhds]
    rfl
  have hqs : ContDiffAt ℝ 2 (fun y => q y (s y)) x := by
    have h := (LinearIsometryEquiv.contMDiffOn_coframe hq).contMDiffAt
      (x := (⟨x, s x⟩ : TotalSpace F C))
      ((hU.preimage (FiberBundle.continuous_proj F C)).mem_nhds hx)
    have hh : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) ∞
        (fun y => (y, q y (s y))) x := h.comp x (s.contMDiff x)
    have hh' : ContDiffAt ℝ ∞ (fun y => q y (s y)) x := hh.snd.contDiffAt
    exact hh'.of_le (by norm_num)
  have hcomm := connectionFormCovDeriv_commutator
    ((contDiffAt_modelCartanFrameConnection cov hcov q hU hq hx).differentiableAt
      (by simp)) hqs X Y
  rw [hiter, hiter, hsx, LinearIsometryEquiv.apply_symm_apply] at hcomm
  have hbr : VectorField.mlieBracket 𝓘(ℝ, V) (vf X) (vf Y) x = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : V => X) (fun _ : V => Y) univ x = 0
    simp [VectorField.lieBracketWithin]
  have hR := riemannOp_apply_smooth cov (hvf X) (hvf Y) s.contMDiff (x := x)
  rw [hsx] at hR
  rw [hR, riemannSec, hbr, map_zero, sub_zero, map_sub]
  exact hcomm.symm

end ModelCurvature

end
end IndexTheory.Index

open Bundle
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open DifferentialGeometry


/-- The tangent-fiber norm determined by the chosen smooth metric, preserving
the existing topology and real module. -/
@[instance_reducible]
def metricTangentNormedAddCommGroup (g : SmoothRiemannianMetric I M) (x : M) :
    NormedAddCommGroup (TangentSpace I x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x

/-- The chosen metric as an actual tangent-fiber inner product. -/
@[instance_reducible]
def metricTangentInnerProductSpace (g : SmoothRiemannianMetric I M) (x : M) :
    letI := metricTangentNormedAddCommGroup g x
    InnerProductSpace ℝ (TangentSpace I x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change @InnerProductSpace ℝ (TangentSpace I x) _
    (Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x).toSeminormedAddCommGroup
  infer_instance


omit [FiniteDimensional ℝ E] in
/-- The metric-induced tangent inner products form a smooth Riemannian bundle. -/
theorem metricTangentIsContMDiffRiemannianBundle (g : SmoothRiemannianMetric I M) :
    letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩

/-- A coframe orthonormal for `g`, independent of any ambient model metric. -/
abbrev MetricTangentCoframe (g : SmoothRiemannianMetric I M) (x : M) :=
  letI := metricTangentNormedAddCommGroup g x
  letI := metricTangentInnerProductSpace g x
  TangentSpace I x ≃ₗᵢ[ℝ] E

omit [FiniteDimensional ℝ E] in
/-- Forget metric norms while retaining the original tangent topology. -/
def MetricTangentCoframe.toContinuousLinearEquiv (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) : TangentSpace I x ≃L[ℝ] E := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact {
    toLinearEquiv := q.toLinearEquiv
    continuous_toFun := q.continuous
    continuous_invFun := q.symm.continuous }

omit [FiniteDimensional ℝ E] in
@[simp] theorem MetricTangentCoframe.inner_symm_continuousLinearEquiv
    (g : SmoothRiemannianMetric I M) {x : M} (q : MetricTangentCoframe g x) (u v : E) :
    g.inner x ((q.toContinuousLinearEquiv g).symm u)
      ((q.toContinuousLinearEquiv g).symm v) = inner ℝ u v := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact q.symm.inner_map_map u v

omit [FiniteDimensional ℝ E] in
@[simp] theorem MetricTangentCoframe.inner_symm (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) (u v : E) :
    letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    g.inner x (q.symm u) (q.symm v) = inner ℝ u v := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact q.symm.inner_map_map u v

open DifferentialGeometry.Geometry.Connection

/-- The intrinsic Levi-Civita connection is compatible with the installed
metric-induced tangent inner products. -/
theorem metricTangent_LeviCivita_isMetricCompatible [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    let := metricTangentIsContMDiffRiemannianBundle g
    @_root_.CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
      (metricTangentInnerProductSpace g) _ (LeviCivita g) _ _ _ _ := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  apply (_root_.CovariantDerivative.isMetricCompatible_iff _).mpr
  intro x X σ τ _hX hσ hτ
  exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X x)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Levi-Civita Cartan coefficients in a `g`-orthonormal parametrized frame. -/
def metricParametrizedCartanFrameConnection (g : SmoothRiemannianMetric I M)
    {f : P → M} (q : ∀ y, MetricTangentCoframe g (f y)) (x : P) :
    P →L[ℝ] E →L[ℝ] E := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact @parametrizedCartanFrameConnection P _ _ E _ _ H _ I M _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) f q x


/-- Local frame smoothness gives smooth actual Levi-Civita coefficients. -/
theorem contDiffAt_metricParametrizedCartanFrameConnection
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (metricParametrizedCartanFrameConnection g q) x := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @contDiffAt_parametrizedCartanFrameConnection P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) f q U hU hq x hx

omit [FiniteDimensional ℝ P] in
/-- Actual Levi-Civita coefficients are skew in the `g`-orthonormal frame. -/
theorem metricParametrizedCartanFrameConnection_mem_skewAdjoint
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {x : P}
    (hq : ∀ u : E, ContMDiffAt 𝓘(ℝ, P) I.tangent 1
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : P) :
    metricParametrizedCartanFrameConnection g q x X ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @parametrizedCartanFrameConnection_mem_skewAdjoint P _ _ E _ _ H _ I M _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (metricTangent_LeviCivita_isMetricCompatible g) f q x hq X


/-- The local metric-frame curvature on a model domain is the actual
Levi-Civita Riemann operator, with the column-frame sign convention. -/
theorem metricModelCartanFrameCurvature_eq_riemannOp
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : E} (hx : x ∈ U) (X Y u : E) :
    connectionFormCurvatureEnd (metricParametrizedCartanFrameConnection g (f := id) q)
      x X Y u =
      (q x).toContinuousLinearEquiv g
        (DifferentialGeometry.Geometry.Curvature.riemannOp (LeviCivita g) x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm X)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm Y)
          (((q x).toContinuousLinearEquiv g).symm u)) := by
  let : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
    metricTangentNormedAddCommGroup g
  let : ∀ x : E, InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @modelCartanFrameCurvature_eq_riemannOp E _ _ _ E _ _ _
    (TangentSpace 𝓘(ℝ, E)) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) q U hU hq x hx X Y u

end
end IndexTheory.Index

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The moving metric frame expressed in the fixed model vector space. -/
def metricModelFrame (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) (x : E) : E ≃L[ℝ] E :=
  ((q x).toContinuousLinearEquiv g).symm.trans
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x)

/-- Levi-Civita coefficient evaluation on an actual local frame section. -/
theorem metricModelCartanFrameConnection_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {x : E}
    (hq : ∀ u : E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) x)
    (X u : E) :
    metricParametrizedCartanFrameConnection g (f := id) q x X u =
      (q x).toContinuousLinearEquiv g
        (LeviCivita g (fun y => ((q y).toContinuousLinearEquiv g).symm u) x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm X)) := by
  let : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
    metricTangentNormedAddCommGroup g
  let : ∀ x : E, InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    metricTangentInnerProductSpace g
  exact @cartanFrameConnection_apply E _ _ E _ 𝓘(ℝ, E) E _ _ E _ _ _
    (TangentSpace 𝓘(ℝ, E)) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x hq
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm X) u

/-- The first Cartan structural equation follows from actual Levi-Civita zero
torsion. No vanishing first jet or normal frame is assumed. -/
theorem metricModelFrame_torsionFree
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {x : E}
    (hq : ∀ u : E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) x)
    (u v : E) :
    fderiv ℝ (fun y => metricModelFrame g q y v) x (metricModelFrame g q x u) -
      fderiv ℝ (fun y => metricModelFrame g q y u) x (metricModelFrame g q x v) =
      metricModelFrame g q x
        (metricParametrizedCartanFrameConnection g (f := id) q x (metricModelFrame g q x u) v) -
      metricModelFrame g q x
        (metricParametrizedCartanFrameConnection g (f := id) q x (metricModelFrame g q x v) u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let vf (u : E) : ∀ y : E, TangentSpace 𝓘(ℝ, E) y :=
    fun y => ((q y).toContinuousLinearEquiv g).symm u
  have htor := ((LeviCivita g).torsion_eq_zero_iff.mp (LeviCivita_torsion_eq_zero g))
    ((hq u).mdifferentiableAt (by simp)) ((hq v).mdifferentiableAt (by simp))
  have hc (a b : E) :
      metricModelFrame g q x
        (metricParametrizedCartanFrameConnection g (f := id) q x (metricModelFrame g q x a) b) =
        LeviCivita g (vf b) x (vf a x) := by
    rw [metricModelCartanFrameConnection_apply g q hq]
    simp only [metricModelFrame, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hc u v, hc v u]
  change _ = tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x
    (LeviCivita g (vf v) x (vf u x) - LeviCivita g (vf u) x (vf v x))
  change LeviCivita g (vf v) x (vf u x) - LeviCivita g (vf u) x (vf v x) =
    VectorField.mlieBracket 𝓘(ℝ, E) (vf u) (vf v) x at htor
  rw [htor]
  rw [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change _ = VectorField.lieBracketWithin ℝ
    (fun y => metricModelFrame g q y u) (fun y => metricModelFrame g q y v) Set.univ x
  simp only [VectorField.lieBracketWithin, fderivWithin_univ]


omit [FiniteDimensional ℝ E] in
/-- Total-space frame smoothness gives ordinary model smoothness. -/
theorem contDiffAt_metricModelFrame_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {x : E} {n : ℕ∞ω} (u : E)
    (hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) x) :
    ContDiffAt ℝ n (fun y => metricModelFrame g q y u) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mp hq

/-- Matrix version of the first Cartan structural equation in any finite basis. -/
theorem metricModelFrame_torsionFree_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {x : E}
    (hq : ∀ u : E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) x)
    (i j : ι) :
    fderiv ℝ (fun y => metricModelFrame g q y (b j)) x (metricModelFrame g q x (b i)) -
      fderiv ℝ (fun y => metricModelFrame g q y (b i)) x (metricModelFrame g q x (b j)) =
      (∑ k, LinearMap.toMatrix b b
        (metricParametrizedCartanFrameConnection g (f := id) q x
          (metricModelFrame g q x (b i))).toLinearMap k j • metricModelFrame g q x (b k)) -
      (∑ k, LinearMap.toMatrix b b
        (metricParametrizedCartanFrameConnection g (f := id) q x
          (metricModelFrame g q x (b j))).toLinearMap k i • metricModelFrame g q x (b k)) := by
  rw [metricModelFrame_torsionFree g q hq]
  have heq (A : E →L[ℝ] E) (j : ι) :
      metricModelFrame g q x (A (b j)) =
        ∑ k, LinearMap.toMatrix b b A.toLinearMap k j • metricModelFrame g q x (b k) := by
    have h := congrArg (metricModelFrame g q x) (b.sum_repr (A (b j)))
    simpa only [map_sum, map_smul, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe] using h.symm
  rw [heq, heq]

end
end IndexTheory.Index

open Bundle Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A pointwise metric coframe exists without any global parallelizability
assumption; smooth local extensions are provided below. -/
def defaultMetricTangentCoframe (g : SmoothRiemannianMetric I M) (x : M) :
    MetricTangentCoframe g x := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).repr.trans (stdOrthonormalBasis ℝ E).repr.symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A prescribed metric coframe extends over a neighborhood of every smooth
parameter value, with smooth actual Levi-Civita coefficients. -/
theorem exists_local_metricParametrizedCartanFrame
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I ∞ f U) {x : P} (hx : x ∈ U)
    (q₀ : MetricTangentCoframe g (f x)) :
    ∃ W : Set P, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ q : ∀ y, MetricTangentCoframe g (f y), q x = q₀ ∧
        (∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
          (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
            TangentBundle I M)) W) ∧
        ∀ y ∈ W, ContDiffAt ℝ ∞ (metricParametrizedCartanFrameConnection g q) y := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @exists_local_parametrizedCartanFrame P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) f U hU hf x hx q₀
end
end IndexTheory.Index

open Bundle Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
theorem MetricTangentCoframe.inner_symm_left (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) (u : E) (v : TangentSpace I x) :
    g.inner x ((q.toContinuousLinearEquiv g).symm u) v =
      inner ℝ u (q.toContinuousLinearEquiv g v) := by
  have h := MetricTangentCoframe.inner_symm_continuousLinearEquiv g q u
    (q.toContinuousLinearEquiv g v)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

/-- Matrix curvature two-form of an actual parametrized metric Cartan connection. -/
def metricParametrizedFrameCurvatureTwoFormMatrix {ι : Type*}
    (b : Module.Basis ι ℝ E) (g : SmoothRiemannianMetric I M)
    {f : P → M} (q : ∀ y, MetricTangentCoframe g (f y)) (x : P) :
    Matrix ι ι (P [⋀^Fin 2]→L[ℝ] ℝ) := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact @parametrizedFrameCurvatureTwoFormMatrix P _ _ E _ _ H _ I M _ _ E _ _ _
    (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ ι b (LeviCivita g) f q x

/-- Transport a model basis to the metric coframe basis in the tangent fiber. -/
def metricCoframeBasis {ι : Type*} (b : Module.Basis ι ℝ E)
    (g : SmoothRiemannianMetric I M) {x : M} (q : MetricTangentCoframe g x) :
    Module.Basis ι ℝ (TangentSpace I x) :=
  b.map ((q.toContinuousLinearEquiv g).symm.toLinearEquiv)

omit [FiniteDimensional ℝ E] in
theorem metricCoframeBasis_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) (i j : ι) :
    g.inner x (metricCoframeBasis b.toBasis g q i) (metricCoframeBasis b.toBasis g q j) =
      if i = j then 1 else 0 := by
  change g.inner x ((q.toContinuousLinearEquiv g).symm (b i))
    ((q.toContinuousLinearEquiv g).symm (b j)) = _
  rw [MetricTangentCoframe.inner_symm_continuousLinearEquiv]
  exact b.inner_eq_ite i j

/-- The differentiated Cartan matrix equals the intrinsic metric curvature
two-form, with its argument directions transported from the model space. -/
theorem metricModelFrameCurvatureTwoFormMatrix_eq_metricCurvature
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : E} (hx : x ∈ U) (i j : ι) :
    metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g (f := id) q x i j =
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j).compContinuousLinearMap
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ext v
  change (b.toBasis.coord i)
    (connectionFormCurvatureTwoForm (metricParametrizedCartanFrameConnection g (f := id) q)
      x v (b j)) = _
  rw [connectionFormCurvatureTwoForm_apply]
  change b.repr (connectionFormCurvatureEnd
    (metricParametrizedCartanFrameConnection g (f := id) q) x (v 0) (v 1) (b j)) i = _
  rw [b.repr_apply_apply, metricModelCartanFrameCurvature_eq_riemannOp g q hU hq hx]
  change _ = metricRm04StandardAt g x
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm (v 1))
    (((q x).toContinuousLinearEquiv g).symm (b j))
    (((q x).toContinuousLinearEquiv g).symm (b i))
  rw [rm04_eq_inner_riem, MetricTangentCoframe.inner_symm_left]


/-- The actual Levi-Civita frame polynomial with coefficient `-1/(8π²)`. -/
def metricParametrizedFramePontryaginFourFormAt
    (b : Module.Basis (Fin 4) ℝ E) (g : SmoothRiemannianMetric I M)
    {f : P → M} (q : ∀ y, MetricTangentCoframe g (f y)) (x : P) :
    P [⋀^Fin 4]→L[ℝ] ℝ := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact @parametrizedFramePontryaginFourFormAt P _ _ E _ _ H _ I M _ _ E _ _ _
    (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ b (LeviCivita g) f q x

set_option maxHeartbeats 800000 in
/-- The local Cartan Chern--Weil polynomial is the intrinsic smooth metric
Pontryagin form. Both the curvature sign and exterior normalization are proved. -/
theorem metricModelFramePontryaginFourFormAt_eq_metricPontryaginFourForm
    [CompleteSpace E] (b : OrthonormalBasis (Fin 4) ℝ E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : E} (hx : x ∈ U) :
    metricParametrizedFramePontryaginFourFormAt b.toBasis g (f := id) q x =
      (metricPontryaginFourForm g x).compContinuousLinearMap
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap := by
  rw [metricPontryaginFourForm_eq_curvaturePolynomial g
    (metricCoframeBasis b.toBasis g (q x)) (metricCoframeBasis_inner b g (q x))]
  change (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g (f := id) q x i j)
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g (f := id) q x j i)
      (ContinuousLinearMap.mul ℝ ℝ)) = _
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metricModelFrameCurvatureTwoFormMatrix_eq_metricCurvature b g q hU hq hx,
    metricModelFrameCurvatureTwoFormMatrix_eq_metricCurvature b g q hU hq hx]
  exact congrArg (fun T : E [⋀^Fin 4]→L[ℝ] ℝ => T v)
    (DifferentialForm.wedge_product_compContinuousLinearMap
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j)
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) j i)
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap).symm

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [IsContMDiffRiemannianBundle I ∞ F B] in
/-- Cartan coefficients pull back along a smooth change of parameters. -/
theorem parametrizedCartanFrameConnection_comp
    (cov : CovariantDerivative I F B) {b : V → M}
    (q : ∀ y, B (b y) ≃ₗᵢ[ℝ] F) {f : W → V} {x : W}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨b y, (q y).symm u⟩ : TotalSpace F B)) (f x))
    (hf : ContDiffAt ℝ 1 f x) :
    parametrizedCartanFrameConnection cov (fun y => q (f y)) x =
      pullbackConnectionForm (parametrizedCartanFrameConnection cov q) f x := by
  ext X u
  simp only [parametrizedCartanFrameConnection, pullbackConnectionForm,
    ContinuousLinearMap.comp_apply, neg_apply]
  rw [cov.coframeConnectionForm_comp_apply q hq hf.contMDiffAt]
  congr 2
  rw [mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ W] in
/-- Curvature reparametrization, including cancellation of the second derivative
of the parameter map. All smoothness assumptions are local. -/
theorem parametrizedCartanFrameCurvature_comp
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {b : V → M} (q : ∀ y, B (b y) ≃ₗᵢ[ℝ] F)
    {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨b y, (q y).symm u⟩ : TotalSpace F B)) U)
    {f : W → V} {S : Set W} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hSU : MapsTo f S U) {x : W} (hx : x ∈ S) (X Y : W) (u : F) :
    connectionFormCurvature (parametrizedCartanFrameConnection cov (fun y => q (f y)))
      x X Y u =
      connectionFormCurvature (parametrizedCartanFrameConnection cov q)
        (f x) (fderiv ℝ f x X) (fderiv ℝ f x Y) u := by
  have heq : parametrizedCartanFrameConnection cov (fun y => q (f y)) =ᶠ[𝓝 x]
      pullbackConnectionForm (parametrizedCartanFrameConnection cov q) f := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact parametrizedCartanFrameConnection_comp cov q
      (fun u => ((hq u).contMDiffAt (hU.mem_nhds (hSU hy))).of_le (by simp))
      ((hf.contDiffAt (hS.mem_nhds hy)).of_le (by simp))
  have hc : connectionFormCurvature
      (parametrizedCartanFrameConnection cov (fun y => q (f y))) x X Y u =
        connectionFormCurvature
          (pullbackConnectionForm (parametrizedCartanFrameConnection cov q) f) x X Y u := by
    simp only [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  rw [hc]
  exact connectionFormCurvature_pullback
    ((contDiffAt_parametrizedCartanFrameConnection cov hcov q hU hq (hSU hx)).differentiableAt
      (by simp)) ((hf.contDiffAt (hS.mem_nhds hx)).of_le (by norm_num)) X Y u
end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Metric Cartan curvature conjugates under two genuine local coframes. -/
theorem metricParametrizedCartanFrameCurvature_coordChange
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q r : ∀ y, MetricTangentCoframe g (f y))
    {U U' : Set P} (hU : IsOpen U) (hU' : IsOpen U')
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    (hr : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((r y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U')
    {x : P} (hx : x ∈ U) (hx' : x ∈ U') (X Y : P) (u : E) :
    connectionFormCurvature (metricParametrizedCartanFrameConnection g r) x X Y u =
      (r x).toContinuousLinearEquiv g (((q x).toContinuousLinearEquiv g).symm
        (connectionFormCurvature (metricParametrizedCartanFrameConnection g q) x X Y
          ((q x).toContinuousLinearEquiv g (((r x).toContinuousLinearEquiv g).symm u)))) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @parametrizedCartanFrameCurvature_coordChange P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) f q r U U' hU hU' hq hr x hx hx' X Y u

/-- Reparametrization of actual Levi-Civita frame curvature. -/
theorem metricParametrizedCartanFrameCurvature_comp
    (g : SmoothRiemannianMetric I M) {b : P → M}
    (q : ∀ y, MetricTangentCoframe g (b y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨b y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {f : W → P} {S : Set W} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hSU : MapsTo f S U) {x : W} (hx : x ∈ S) (X Y : W) (u : E) :
    connectionFormCurvature (metricParametrizedCartanFrameConnection g (fun y => q (f y)))
      x X Y u =
      connectionFormCurvature (metricParametrizedCartanFrameConnection g q)
        (f x) (fderiv ℝ f x X) (fderiv ℝ f x Y) u := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @parametrizedCartanFrameCurvature_comp P _ _ _ W _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) b q U hU hq f S hS hf hSU x hx X Y u

/-- Intrinsic Levi-Civita curvature along any locally smooth parameter map into
a model metric domain. The given frame need only be smooth along the map. -/
theorem metricParametrizedCartanFrameCurvature_eq_riemannOp_model
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : P → E}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : P} (hx : x ∈ U) (X Y : P) (u : E) :
    connectionFormCurvatureEnd (metricParametrizedCartanFrameConnection g q) x X Y u =
      (q x).toContinuousLinearEquiv g
        (riemannOp (LeviCivita g) (f x)
          (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm X))
          (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm Y))
          (((q x).toContinuousLinearEquiv g).symm u)) := by
  have hfM : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ f U :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp_contMDiffOn (hq 0)
  have hf : ContDiffOn ℝ ∞ f U := hfM.contDiffOn
  obtain ⟨O, hO, hfxO, _hOU, r, hrx, hr, _hrA⟩ :=
    exists_local_metricParametrizedCartanFrame g (f := id) isOpen_univ
      contMDiff_id.contMDiffOn (mem_univ (f x)) (q x)
  let S := U ∩ f ⁻¹' O
  have hS : IsOpen S := hf.continuousOn.isOpen_inter_preimage hU hO
  have hxS : x ∈ S := ⟨hx, hfxO⟩
  have hSU : MapsTo f S O := fun _ hy => hy.2
  have hrf : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨f y, ((r (f y)).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) S :=
    fun u => (hr u).comp (hfM.mono inter_subset_left) hSU
  have hc := metricParametrizedCartanFrameCurvature_coordChange g
    (fun y => r (f y)) q hS hU hrf hq hxS hx X Y u
  rw [hrx] at hc
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
  rw [connectionFormCurvatureEnd_apply, hc,
    metricParametrizedCartanFrameCurvature_comp g r hO hr hS
      (hf.mono inter_subset_left) hSU hxS]
  have hR := metricModelCartanFrameCurvature_eq_riemannOp g r hO hr hfxO
    (fderiv ℝ f x X) (fderiv ℝ f x Y) u
  rw [hrx] at hR
  rw [mfderiv_eq_fderiv]
  exact hR


/-- The parametrized Cartan two-form matrix is the pullback of genuine metric
curvature in its pointwise orthonormal basis. -/
theorem metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature_model
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : P → E}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : P} (hx : x ∈ U) (i j : ι) :
    metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x i j =
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j).compContinuousLinearMap ((mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x).comp
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ext v
  change (b.toBasis.coord i)
    (connectionFormCurvatureTwoForm (metricParametrizedCartanFrameConnection g q)
      x v (b j)) = _
  rw [connectionFormCurvatureTwoForm_apply]
  change b.repr (connectionFormCurvatureEnd
    (metricParametrizedCartanFrameConnection g q) x (v 0) (v 1) (b j)) i = _
  rw [b.repr_apply_apply, metricParametrizedCartanFrameCurvature_eq_riemannOp_model g q hU hq hx]
  change _ = metricRm04StandardAt g (f x)
    (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm (v 0)))
    (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm (v 1)))
    (((q x).toContinuousLinearEquiv g).symm (b j))
    (((q x).toContinuousLinearEquiv g).symm (b i))
  rw [rm04_eq_inner_riem, MetricTangentCoframe.inner_symm_left]

set_option maxHeartbeats 800000 in
/-- The parameterized Cartan polynomial equals the pullback of the intrinsic
metric Pontryagin form, without a globally smooth coframe assumption. -/
theorem metricParametrizedFramePontryaginFourFormAt_eq_metricPontryaginFourForm_model
    [CompleteSpace E] (b : OrthonormalBasis (Fin 4) ℝ E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : P → E}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) U)
    {x : P} (hx : x ∈ U) :
    metricParametrizedFramePontryaginFourFormAt b.toBasis g q x =
      (metricPontryaginFourForm g (f x)).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x).comp
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap) := by
  rw [metricPontryaginFourForm_eq_curvaturePolynomial g
    (metricCoframeBasis b.toBasis g (q x)) (metricCoframeBasis_inner b g (q x))]
  change (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x i j)
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x j i)
      (ContinuousLinearMap.mul ℝ ℝ)) = _
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature_model b g q hU hq hx,
    metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature_model b g q hU hq hx]
  exact congrArg (fun T : P [⋀^Fin 4]→L[ℝ] ℝ => T v)
    (DifferentialForm.wedge_product_compContinuousLinearMap
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j)
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) j i)
      ((mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) f x).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap)).symm

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]


omit [FiniteDimensional ℝ W] in
/-- The actual local curvature matrix pulls back under reparametrization. -/
theorem parametrizedFrameCurvatureTwoFormMatrix_comp
    {ι : Type*} (basis : Module.Basis ι ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {b : V → M} (q : ∀ y, B (b y) ≃ₗᵢ[ℝ] F)
    {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨b y, (q y).symm u⟩ : TotalSpace F B)) U)
    {f : W → V} {S : Set W} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hSU : MapsTo f S U) {x : W} (hx : x ∈ S) (i j : ι) :
    parametrizedFrameCurvatureTwoFormMatrix basis cov (fun y => q (f y)) x i j =
      (parametrizedFrameCurvatureTwoFormMatrix basis cov q (f x) i j).compContinuousLinearMap (fderiv ℝ f x) := by
  ext v
  change (basis.coord i)
      (connectionFormCurvatureTwoForm
        (parametrizedCartanFrameConnection cov (fun y => q (f y))) x v (basis j)) =
    (basis.coord i)
      (connectionFormCurvatureTwoForm (parametrizedCartanFrameConnection cov q)
        (f x) ((fderiv ℝ f x) ∘ v) (basis j))
  rw [connectionFormCurvatureTwoForm_apply, connectionFormCurvatureTwoForm_apply]
  rw [parametrizedCartanFrameCurvature_comp cov hcov q hU hq hS hf hSU hx]
  rfl

omit [FiniteDimensional ℝ W] in
/-- The genuine local Cartan Pontryagin polynomial commutes with pullback
through a smooth parameter map, including all differentiated terms. -/
theorem parametrizedFramePontryaginFourFormAt_comp
    (basis : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {b : V → M} (q : ∀ y, B (b y) ≃ₗᵢ[ℝ] F)
    {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨b y, (q y).symm u⟩ : TotalSpace F B)) U)
    {f : W → V} {S : Set W} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hSU : MapsTo f S U) {x : W} (hx : x ∈ S) :
    parametrizedFramePontryaginFourFormAt basis cov (fun y => q (f y)) x =
      (parametrizedFramePontryaginFourFormAt basis cov q (f x)).compContinuousLinearMap
        (fderiv ℝ f x) := by
  change (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
      (parametrizedFrameCurvatureTwoFormMatrix basis cov (fun y => q (f y)) x i j)
      (parametrizedFrameCurvatureTwoFormMatrix basis cov (fun y => q (f y)) x j i)
      (ContinuousLinearMap.mul ℝ ℝ)) =
    ((-(1 / (8 * Real.pi ^ 2))) •
      (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
        (parametrizedFrameCurvatureTwoFormMatrix basis cov q (f x) i j)
        (parametrizedFrameCurvatureTwoFormMatrix basis cov q (f x) j i)
        (ContinuousLinearMap.mul ℝ ℝ))).compContinuousLinearMap (fderiv ℝ f x)
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [parametrizedFrameCurvatureTwoFormMatrix_comp basis cov hcov q hU hq hS hf hSU hx,
    parametrizedFrameCurvatureTwoFormMatrix_comp basis cov hcov q hU hq hS hf hSU hx]
  exact congrArg (fun T : W [⋀^Fin 4]→L[ℝ] ℝ => T v)
    (DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap
      (parametrizedFrameCurvatureTwoFormMatrix basis cov q (f x) i j)
      (parametrizedFrameCurvatureTwoFormMatrix basis cov q (f x) j i) (fderiv ℝ f x)).symm

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
section VariableCommutator
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiating a local covariant derivative in a varying direction adds
the covariant derivative in the derivative of that direction. -/
private theorem frame_fderiv_connectionFormCovDeriv_variable
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hY : DifferentiableAt ℝ Y x) (X : V) :
    fderiv ℝ (fun y => connectionFormCovDeriv B s (Y y) y) x X =
      fderiv ℝ (connectionFormCovDeriv B s (Y x)) x X +
        connectionFormCovDeriv B s (fderiv ℝ Y x X) x := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvar := (hds.hasFDerivAt.clm_apply hY.hasFDerivAt).fun_add
    ((hB.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  have hc := (hds.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).fun_add
    ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  rw [show (fun y => connectionFormCovDeriv B s (Y y) y) =
    (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) from rfl, hvar.fderiv]
  rw [show connectionFormCovDeriv B s (Y x) =
    (fun y => fderiv ℝ s y (Y x) + B y (Y x) (s y)) from rfl, hc.fderiv]
  simp only [connectionFormCovDeriv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel

/-- The actual curvature commutator for variable directions includes their
coordinate Lie bracket. No torsion or metric condition is used here. -/
private theorem frame_connectionFormCovDeriv_variable_commutator
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {X Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (Y y) y) (X x) x -
      connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (X y) y) (Y x) x =
        connectionFormCurvature B x (X x) (Y x) (s x) +
          connectionFormCovDeriv B s (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) x := by
  have hc := connectionFormCovDeriv_commutator hB hs (X x) (Y x)
  simp only [connectionFormCovDeriv] at hc ⊢
  rw [show (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) =
    (fun y => connectionFormCovDeriv B s (Y y) y) from rfl,
    show (fun y => fderiv ℝ s y (X y) + B y (X y) (s y)) =
    (fun y => connectionFormCovDeriv B s (X y) y) from rfl,
    frame_fderiv_connectionFormCovDeriv_variable hB hs hY,
    frame_fderiv_connectionFormCovDeriv_variable hB hs hX]
  simp only [connectionFormCovDeriv, map_sub, sub_apply]
  rw [← hc]
  abel

end VariableCommutator

section FrameChartDirections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinates of a tangent field along an inverse manifold chart. -/
def frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y) (z : E) : E :=
  chartESectionRepr (I := I) a X ((extChartAt I a).symm z)

theorem contDiffAt_frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (T% X)) {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    ContDiffAt ℝ ∞ (frameChartDirection a X) z := by
  have hsrc : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : (extChartAt I a).symm z ∈
      (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have hcoord := (contMDiffAt_section_iff_chartE I a X hbase).mp
    (hX ((extChartAt I a).symm z))
  have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  exact (hcoord.comp z hsymm).contDiffAt

theorem mfderiv_inverseChart_frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y)
    {z : E} (hz : z ∈ (extChartAt I a).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm
        (frameChartDirection a X z)) = X ((extChartAt I a).symm z) := by
  have hsrc : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := a) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hBA
  simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply, frameChartDirection,
    chartESectionRepr, TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
  exact DFunLike.congr_fun hBA (X ((extChartAt I a).symm z))

omit [I.Boundaryless] in
theorem frameChartDirection_center (a : M) (X : ∀ y : M, TangentSpace I y) :
    frameChartDirection a X (extChartAt I a a) =
      tangentSpaceModelContinuousLinearEquiv (I := I) a (X a) := by
  rw [frameChartDirection, (extChartAt I a).left_inv (mem_extChartAt_source a)]
  simp only [chartESectionRepr,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H a),
    mfderiv_extChartAt_self,
    tangentSpaceModelContinuousLinearEquiv_apply]
  rfl
end FrameChartDirections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The actual covariant derivative, transported along a parameter map, has
the chart formula `d + A`. -/
theorem chartConnectionForm_covariantDerivative
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    {s : ∀ y, B y} (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) (f x))
    (he : f x ∈ e.baseSet) (X : V) :
    e.continuousLinearMapAt ℝ (f x)
      (cov s (f x) (mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))) =
      connectionFormCovDeriv (chartConnectionForm cov e f)
        (fun y => e.continuousLinearMapAt ℝ (f y) (s (f y))) X x := by
  have ht := hs.comp x hf
  have hc := cov.connector_mfderiv_eq e he ht
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X)
  have hchain := mfderiv_comp x hs hf
  change mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F))
    (fun y => (⟨f y, s (f y)⟩ : TotalSpace F B)) x = _ at hchain
  rw [hchain, ContinuousLinearMap.comp_apply,
    cov.connector_mfderiv_section hs] at hc
  have h := congrArg (e.continuousLinearMapAt ℝ (f x)) hc
  rw [e.continuousLinearMapAt_symmL he,
    DifferentialGeometry.mvfderiv_model_apply_eq_fderiv,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h


omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [T2Space M]
    [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)] in
private theorem contDiffAt_frameFiberCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {s : ∀ y, B (f y)} {x : V}
    (hs : ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, s y⟩ : TotalSpace F B)) x)
    (he : f x ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (fun y => e.continuousLinearMapAt ℝ (f y) (s y)) x := by
  have h := (e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp hs
  apply (h.2.congr_of_eventuallyEq ?_).contDiffAt
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s y)


set_option maxHeartbeats 1200000 in
/-- The inverse-chart curvature is the intrinsic Riemann operator of the
actual connection. Smooth section extensions only evaluate intrinsic curvature;
no global frame or normal-frame identity is assumed. -/
theorem chartConnectionCurvature_inverseChart_eq_riemannOp [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (a : M) (he : a ∈ e.baseSet) (X Y : E) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e (extChartAt I a).symm)
      (extChartAt I a a) X Y u =
      e.continuousLinearMapAt ℝ a
        (riemannOp cov a ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm X)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm Y) (e.symmL ℝ a u)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨XV, hXV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) a
    ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm X)
  obtain ⟨YV, hYV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) a
    ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm Y)
  obtain ⟨s, hs⟩ := ContMDiffSection.exists_eq_at (I := I) (F := F)
    (V := B) (n := (⊤ : ℕ∞)) a (e.symmL ℝ a u)
  let z := extChartAt I a a
  let φ : E → M := (extChartAt I a).symm
  let A := chartConnectionForm cov e φ
  let co (t : ∀ y, B y) (w : E) := e.continuousLinearMapAt ℝ (φ w) (t (φ w))
  have hz : z ∈ (extChartAt I a).target := mem_extChartAt_target a
  have hφz : φ z = a := (extChartAt I a).left_inv (mem_extChartAt_source a)
  have hφ {w : E} (hw : w ∈ (extChartAt I a).target) :
      ContMDiffAt 𝓘(ℝ, E) I ∞ φ w :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hw)
  have hez : φ z ∈ e.baseSet := hφz ▸ he
  have htrans (Z : ∀ y, TangentSpace I y) (t : ∀ y, B y)
      (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t)) :
      co (covApply cov Z t) =ᶠ[𝓝 z]
        fun w => connectionFormCovDeriv A (co t) (frameChartDirection a Z w) w := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz,
      (hφ hz).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hez)] with w hw hew
    have hh := chartConnectionForm_covariantDerivative cov e
      ((hφ hw).mdifferentiableAt (by simp)) ((ht (φ w)).mdifferentiableAt (by simp))
      hew (frameChartDirection a Z w)
    rw [mfderiv_inverseChart_frameChartDirection a Z hw] at hh
    exact hh
  have hcovS (Z : ∀ y, TangentSpace I y)
      (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov Z s)) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn hZ (by simpa using s.contMDiff)
  have hiter (Z W : ∀ y, TangentSpace I y)
      (hW : ContMDiff I I.tangent ∞ (T% W)) :
      connectionFormCovDeriv A
        (fun w => connectionFormCovDeriv A (co s) (frameChartDirection a W w) w)
        (frameChartDirection a Z z) z = co (covApply cov Z (covApply cov W s)) z := by
    have hw := htrans W s s.contMDiff
    have hh := (htrans Z (covApply cov W s) (hcovS W hW)).self_of_nhds
    rw [hh]
    simp only [connectionFormCovDeriv, hw.fderiv_eq, hw.self_of_nhds]
  have hco : ContDiffAt ℝ 2 (co s) z :=
    (contDiffAt_frameFiberCoordinates e ((s.contMDiff (φ z)).comp z (hφ hz)) hez).of_le
      (by norm_num)
  have hA : DifferentiableAt ℝ A z :=
    (contDiffAt_chartConnectionForm cov hcov e (hφ hz) hez).differentiableAt (by simp)
  have hcomm := frame_connectionFormCovDeriv_variable_commutator hA hco
    ((contDiffAt_frameChartDirection a XV XV.contMDiff hz).differentiableAt (by simp))
    ((contDiffAt_frameChartDirection a YV YV.contMDiff hz).differentiableAt (by simp))
  rw [hiter XV YV YV.contMDiff, hiter YV XV XV.contMDiff] at hcomm
  have hX : frameChartDirection a XV z = X := by
    rw [frameChartDirection_center, hXV, ContinuousLinearEquiv.apply_symm_apply]
  have hY : frameChartDirection a YV z = Y := by
    rw [frameChartDirection_center, hYV, ContinuousLinearEquiv.apply_symm_apply]
  have hu : co s z = u := by
    dsimp only [co]
    rw [hφz, hs, e.continuousLinearMapAt_symmL he]
  let Zbr := VectorField.mlieBracket I XV YV
  have hbr : fderiv ℝ (frameChartDirection a YV) z (frameChartDirection a XV z) -
      fderiv ℝ (frameChartDirection a XV) z (frameChartDirection a YV z) =
      frameChartDirection a Zbr z := by
    rw [frameChartDirection_center, frameChartDirection_center,
      frameChartDirection_center]
    exact (mlieBracket_eq_chart_fderiv_diff_at_center a XV YV
      (by simpa only [(isOpen_extChartAt_target a).interior_eq] using hz)).symm
  have hZbr : co (covApply cov Zbr s) z =
      connectionFormCovDeriv A (co s) (frameChartDirection a Zbr z) z :=
    (htrans Zbr s s.contMDiff).self_of_nhds
  rw [hbr, ← hZbr, hX, hY, hu] at hcomm
  have hR := riemannOp_apply_smooth cov XV.contMDiff YV.contMDiff s.contMDiff (x := a)
  rw [hXV, hYV, hs] at hR
  rw [hR, riemannSec, map_sub, map_sub]
  have hh := (eq_sub_iff_add_eq).mpr hcomm.symm
  dsimp only [co, covApply, Zbr] at hh
  rw [hφz] at hh
  exact hh

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The connection coefficient pulls back by the ordinary chain rule. -/
theorem chartConnectionForm_comp
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {b : V → M} {f : W → V} {x : W}
    (hb : MDifferentiableAt 𝓘(ℝ, V) I b (f x)) (hf : DifferentiableAt ℝ f x) :
    chartConnectionForm cov e (b ∘ f) x =
      pullbackConnectionForm (chartConnectionForm cov e b) f x := by
  ext X u
  simp only [chartConnectionForm, pullbackConnectionForm, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  rw [mfderiv_comp x hb hf.mdifferentiableAt, ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Connection coefficients depend only on the germ of the parameter map. -/
theorem chartConnectionForm_congr_of_eventuallyEq
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f f' : V → M} {x : V} (h : f =ᶠ[𝓝 x] f') :
    chartConnectionForm cov e f x = chartConnectionForm cov e f' x := by
  ext X u
  simp only [chartConnectionForm, ContinuousLinearMap.comp_apply]
  rw [h.mfderiv_eq]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h.self_of_nhds]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Parametrized curvature depends only on the germ of the parameter map. -/
theorem chartConnectionCurvature_congr_of_eventuallyEq
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f f' : V → M} {x : V} (h : f =ᶠ[𝓝 x] f')
    (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
      connectionFormCurvature (chartConnectionForm cov e f') x X Y u := by
  have heq : chartConnectionForm cov e f =ᶠ[𝓝 x] chartConnectionForm cov e f' :=
    h.eventuallyEq_nhds.mono fun _ hy => chartConnectionForm_congr_of_eventuallyEq cov e hy
  simp only [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]

/-- Curvature of chart coefficients is natural under a twice differentiable
change of parameters. -/
theorem chartConnectionCurvature_comp
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {b : V → M} {f : W → V} {x : W}
    (hb : ContMDiffAt 𝓘(ℝ, V) I ∞ b (f x)) (hf : ContDiffAt ℝ 2 f x)
    (he : b (f x) ∈ e.baseSet) (X Y : W) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e (b ∘ f)) x X Y u =
      connectionFormCurvature (chartConnectionForm cov e b)
        (f x) (fderiv ℝ f x X) (fderiv ℝ f x Y) u := by
  have hbnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hb.of_le (by simp))
  have hfnear := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)
  have heq : chartConnectionForm cov e (b ∘ f) =ᶠ[𝓝 x]
      pullbackConnectionForm (chartConnectionForm cov e b) f := by
    filter_upwards [hf.continuousAt.tendsto.eventually hbnear, hfnear] with y hby hfy
    exact chartConnectionForm_comp cov e (hby.mdifferentiableAt (by simp))
      (hfy.differentiableAt (by simp))
  have hc : connectionFormCurvature (chartConnectionForm cov e (b ∘ f)) x X Y u =
      connectionFormCurvature (pullbackConnectionForm (chartConnectionForm cov e b) f) x X Y u := by
    simp only [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  rw [hc]
  exact connectionFormCurvature_pullback
    ((contDiffAt_chartConnectionForm cov hcov e hb he).differentiableAt (by simp)) hf X Y u


set_option maxHeartbeats 800000 in
omit [FiniteDimensional ℝ V] in
/-- Chart coefficients along any locally smooth parametrization recover the
intrinsic curvature operator, evaluated on the derivative of the map. -/
theorem chartConnectionCurvature_eq_riemannOp [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (he : f x ∈ e.baseSet)
    (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
      e.continuousLinearMapAt ℝ (f x)
        (riemannOp cov (f x)
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Y))
          (e.symmL ℝ (f x) u)) := by
  let a := f x
  let c : V → E := (extChartAt I a) ∘ f
  let b : E → M := (extChartAt I a).symm
  have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) a := contMDiffAt_extChartAt
  have hc : ContDiffAt ℝ ∞ c x := (hchart.comp x hf).contDiffAt
  have hct : c x ∈ (extChartAt I a).target := mem_extChartAt_target a
  have hbx : b (c x) = f x := (extChartAt I a).left_inv (mem_extChartAt_source a)
  have hb : ContMDiffAt 𝓘(ℝ, E) I ∞ b (c x) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hct)
  have hbbase : b (c x) ∈ e.baseSet := hbx ▸ he
  have heq : f =ᶠ[𝓝 x] b ∘ c := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) a).mem_nhds (mem_extChartAt_source a))] with y hy
    exact ((extChartAt I a).left_inv hy).symm
  have hd := mfderiv_comp x (hchart.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) c x =
    (mfderiv I 𝓘(ℝ, E) (extChartAt I a) a).comp (mfderiv 𝓘(ℝ, V) I f x) at hd
  have hdir (Z : V) :
      (tangentSpaceModelContinuousLinearEquiv (I := I) a).symm (fderiv ℝ c x Z) =
        mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z) := by
    have hdZ := congrArg (fun L => L
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z)) hd
    rw [mfderiv_eq_fderiv, mfderiv_extChartAt_self] at hdZ
    change (tangentSpaceModelContinuousLinearEquiv (I := I) a).symm (fderiv ℝ c x Z) =
      mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z) at hdZ
    exact hdZ
  calc
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
        connectionFormCurvature (chartConnectionForm cov e (b ∘ c)) x X Y u :=
      chartConnectionCurvature_congr_of_eventuallyEq cov e heq X Y u
    _ = connectionFormCurvature (chartConnectionForm cov e b)
        (c x) (fderiv ℝ c x X) (fderiv ℝ c x Y) u :=
      chartConnectionCurvature_comp cov hcov e hb (hc.of_le (by norm_num)) hbbase X Y u
    _ = e.continuousLinearMapAt ℝ a
        (riemannOp cov a ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm
          (fderiv ℝ c x X)) ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm
          (fderiv ℝ c x Y)) (e.symmL ℝ a u)) :=
      chartConnectionCurvature_inverseChart_eq_riemannOp cov e a he
        (fderiv ℝ c x X) (fderiv ℝ c x Y) u
    _ = _ := by rw [hdir X, hdir Y]

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- The actual curvature of a local column frame is the intrinsic bundle
curvature conjugated by the frame. The parameter map may have arbitrary rank. -/
theorem parametrizedCartanFrameCurvature_eq_riemannOp [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (X Y : V) (u : F) :
    connectionFormCurvatureEnd (parametrizedCartanFrameConnection cov q) x X Y u =
      q x (riemannOp cov (f x)
        (mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))
        (mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Y))
        ((q x).symm u)) := by
  let e := trivializationAt F B (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F B (f x)
  have hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x :=
    ((contMDiff_proj B).comp_contMDiffOn (hq 0)).contMDiffAt (hU.mem_nhds hx)
  rw [connectionFormCurvatureEnd_apply,
    parametrizedCartanFrameCurvature_eq_chartCurvature cov hcov e q hU hq hx he,
    chartConnectionCurvature_eq_riemannOp cov e hf he,
    e.symmL_continuousLinearMapAt he, e.symmL_continuousLinearMapAt he]
end
end IndexTheory.Index

namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Intrinsic Levi-Civita curvature along a genuine local metric coframe on
an arbitrary manifold, expressed in its model fiber. -/
theorem metricParametrizedCartanFrameCurvature_eq_riemannOp
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) (X Y : P) (u : E) :
    connectionFormCurvatureEnd (metricParametrizedCartanFrameConnection g q) x X Y u =
      (q x).toContinuousLinearEquiv g
        (riemannOp (LeviCivita g) (f x)
          (mfderiv 𝓘(ℝ, P) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm X))
          (mfderiv 𝓘(ℝ, P) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm Y))
          (((q x).toContinuousLinearEquiv g).symm u)) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @parametrizedCartanFrameCurvature_eq_riemannOp P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) f q U hU hq x hx X Y u


/-- The parametrized Cartan two-form matrix is the pullback of genuine metric
curvature in its pointwise orthonormal basis. -/
theorem metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) (i j : ι) :
    metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x i j =
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j).compContinuousLinearMap ((mfderiv 𝓘(ℝ, P) I f x).comp
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ext v
  change (b.toBasis.coord i)
    (connectionFormCurvatureTwoForm (metricParametrizedCartanFrameConnection g q)
      x v (b j)) = _
  rw [connectionFormCurvatureTwoForm_apply]
  change b.repr (connectionFormCurvatureEnd
    (metricParametrizedCartanFrameConnection g q) x (v 0) (v 1) (b j)) i = _
  rw [b.repr_apply_apply, metricParametrizedCartanFrameCurvature_eq_riemannOp g q hU hq hx]
  change _ = metricRm04StandardAt g (f x)
    (mfderiv 𝓘(ℝ, P) I f x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm (v 0)))
    (mfderiv 𝓘(ℝ, P) I f x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm (v 1)))
    (((q x).toContinuousLinearEquiv g).symm (b j))
    (((q x).toContinuousLinearEquiv g).symm (b i))
  rw [rm04_eq_inner_riem, MetricTangentCoframe.inner_symm_left]

set_option maxHeartbeats 800000 in
/-- The parameterized Cartan polynomial equals the pullback of the intrinsic
metric Pontryagin form, without a globally smooth coframe assumption. -/
theorem metricParametrizedFramePontryaginFourFormAt_eq_metricPontryaginFourForm
    [CompleteSpace E] (b : OrthonormalBasis (Fin 4) ℝ E)
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) :
    metricParametrizedFramePontryaginFourFormAt b.toBasis g q x =
      (metricPontryaginFourForm g (f x)).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, P) I f x).comp
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap) := by
  rw [metricPontryaginFourForm_eq_curvaturePolynomial g
    (metricCoframeBasis b.toBasis g (q x)) (metricCoframeBasis_inner b g (q x))]
  change (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x i j)
      (metricParametrizedFrameCurvatureTwoFormMatrix b.toBasis g q x j i)
      (ContinuousLinearMap.mul ℝ ℝ)) = _
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature b g q hU hq hx,
    metricParametrizedFrameCurvatureTwoFormMatrix_eq_metricCurvature b g q hU hq hx]
  exact congrArg (fun T : P [⋀^Fin 4]→L[ℝ] ℝ => T v)
    (DifferentialForm.wedge_product_compContinuousLinearMap
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) i j)
      (metricCurvatureTwoFormMatrixAt g (metricCoframeBasis b.toBasis g (q x)) j i)
      ((mfderiv 𝓘(ℝ, P) I f x).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm.toContinuousLinearMap)).symm

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B I]

/-- A coframe pulled back from the manifold evaluates to the genuine
covariant derivative of its frame sections. -/
theorem parametrizedCartanFrameConnection_of_baseFrame
    (cov : CovariantDerivative I F B) (q : ∀ y, B y ≃ₗᵢ[ℝ] F)
    {f : V → M} {x : V}
    (hq : ∀ u : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F B)) (f x))
    (hf : ContMDiffAt 𝓘(ℝ, V) I 1 f x) (X : V) (u : F) :
    parametrizedCartanFrameConnection cov (fun y => q (f y)) x X u =
      q (f x) (cov (fun y => (q y).symm u) (f x)
        (mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))) := by
  change -cov.coframeConnectionForm (fun y => q (f y)) x
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X) u = _
  rw [cov.coframeConnectionForm_comp_apply q hq hf]
  exact cartanFrameConnection_apply cov q hq _ u
end
end IndexTheory.Index

namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- Levi-Civita coefficient evaluation for a pulled-back local metric frame. -/
theorem metricParametrizedCartanFrameConnection_of_baseFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    {f : P → M} {x : P}
    (hq : ∀ u : E, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) (f x))
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f x) (X : P) (u : E) :
    metricParametrizedCartanFrameConnection g (fun y => q (f y)) x X u =
      (q (f x)).toContinuousLinearEquiv g
        (LeviCivita g (fun y => ((q y).toContinuousLinearEquiv g).symm u) (f x)
          (mfderiv 𝓘(ℝ, P) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm X))) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact @parametrizedCartanFrameConnection_of_baseFrame P _ _ E _ _ H _ I M _ _ E _ _ _
    (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q f x hq hf X u

/-- The coordinate directions of a metric frame in a fixed manifold chart. -/
def metricChartFrame (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (z : E) : E →L[ℝ] E :=
  ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ
    ((extChartAt I a).symm z)).comp
      (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- At the chart center, frame coordinates use the canonical tangent-model map. -/
theorem metricChartFrame_center (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (u : E) :
    metricChartFrame g q a (extChartAt I a a) u =
      tangentSpaceModelContinuousLinearEquiv (I := I) a
        (((q a).toContinuousLinearEquiv g).symm u) :=
  frameChartDirection_center a (fun y => ((q y).toContinuousLinearEquiv g).symm u)


omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- A locally smooth metric frame has smooth coordinate directions. -/
theorem contDiffAt_metricChartFrame_apply
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) {n : ℕ∞} (u : E)
    (hq : ContMDiffAt I I.tangent n
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) :
    ContDiffAt ℝ n (fun y => metricChartFrame g q a y u) z := by
  have hsrc : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : (extChartAt I a).symm z ∈
      (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have hcoord := (contMDiffAt_section_iff_chartE I a
    (fun y => ((q y).toContinuousLinearEquiv g).symm u) hbase).mp hq
  have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := n) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)
  exact (hcoord.comp z hsymm).contDiffAt

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- The inverse-chart derivative takes coordinate frame directions back to
the actual metric frame in the tangent bundle. -/
theorem mfderiv_inverseChart_metricChartFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) (u : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm
        (metricChartFrame g q a z u)) =
      ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u :=
  mfderiv_inverseChart_frameChartDirection a
    (fun y => ((q y).toContinuousLinearEquiv g).symm u) hz

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- A prescribed metric coframe extends smoothly on a manifold neighborhood. -/
theorem exists_local_metricCoframe
    (g : SmoothRiemannianMetric I M) (a : M) (q₀ : MetricTangentCoframe g a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      q a = q₀ ∧ ∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact LinearIsometryEquiv.exists_contMDiff_coframe (I := I) (n := ∞) a q₀


omit [T2Space M] [BoundarylessManifold I M] in
/-- Evaluating the chart connection in frame directions is actual covariant
 differentiation of the corresponding manifold frame vectors. -/
theorem metricChartFrame_connection_apply
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : E, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) (u v : E) :
    metricParametrizedCartanFrameConnection g
      (fun y => q ((extChartAt I a).symm y)) z (metricChartFrame g q a z u) v =
      (q ((extChartAt I a).symm z)).toContinuousLinearEquiv g
        (LeviCivita g (fun y => ((q y).toContinuousLinearEquiv g).symm v)
          ((extChartAt I a).symm z)
          (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u)) := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := 1) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)
  rw [metricParametrizedCartanFrameConnection_of_baseFrame g q hq hf,
    mfderiv_inverseChart_metricChartFrame g q a hz]

/-- The torsion-free structural equation holds at every point in the chart
where the underlying metric frame is differentiable. -/
theorem metricChartFrame_torsionFree
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : E, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) (u v : E) :
    fderiv ℝ (fun y => metricChartFrame g q a y v) z (metricChartFrame g q a z u) -
      fderiv ℝ (fun y => metricChartFrame g q a y u) z (metricChartFrame g q a z v) =
      metricChartFrame g q a z
        (metricParametrizedCartanFrameConnection g
          (fun y => q ((extChartAt I a).symm y)) z (metricChartFrame g q a z u) v) -
      metricChartFrame g q a z
        (metricParametrizedCartanFrameConnection g
          (fun y => q ((extChartAt I a).symm y)) z (metricChartFrame g q a z v) u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let vf (u : E) : ∀ y : M, TangentSpace I y :=
    fun y => ((q y).toContinuousLinearEquiv g).symm u
  let p := (extChartAt I a).symm z
  have hsrc : p ∈ (extChartAt I a).source := (extChartAt I a).map_target hz
  have hbase : p ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hsrc
  have hchartz : extChartAt I a p = z := (extChartAt I a).right_inv hz
  have htor := ((LeviCivita g).torsion_eq_zero_iff.mp (LeviCivita_torsion_eq_zero g))
    ((hq u).mdifferentiableAt (by simp)) ((hq v).mdifferentiableAt (by simp))
  have hc (u v : E) :
      metricChartFrame g q a z
        (metricParametrizedCartanFrameConnection g
          (fun y => q ((extChartAt I a).symm y)) z (metricChartFrame g q a z u) v) =
        trivToE I a p (LeviCivita g (vf v) p (vf u p)) := by
    rw [metricChartFrame_connection_apply g q a hz hq]
    simp only [metricChartFrame, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hc u v, hc v u, ← map_sub, htor]
  have hint : extChartAt I a p ∈ interior ((extChartAt I a).target : Set E) := by
    rw [hchartz, (isOpen_extChartAt_target (I := I) a).interior_eq]
    exact hz
  have hbr := mlieBracket_eq_chart_fderiv_diff a p (vf u) (vf v) hsrc hbase hint
    ((hq u).mdifferentiableAt (by simp)) ((hq v).mdifferentiableAt (by simp))
  have heq := congrArg (trivToE I a p) hbr
  rw [trivToE_trivFromE I a hbase, hchartz] at heq
  exact heq.symm

/-- The first Cartan structural equation in a centered manifold chart follows
from the torsion-free Levi-Civita connection, without normal-frame jets. -/
theorem metricChartFrame_torsionFree_center
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (hq : ∀ u : E, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) a)
    (u v : E) :
    fderiv ℝ (fun y => metricChartFrame g q a y v) (extChartAt I a a)
        (metricChartFrame g q a (extChartAt I a a) u) -
      fderiv ℝ (fun y => metricChartFrame g q a y u) (extChartAt I a a)
        (metricChartFrame g q a (extChartAt I a a) v) =
      metricChartFrame g q a (extChartAt I a a)
        (metricParametrizedCartanFrameConnection g
          (fun y => q ((extChartAt I a).symm y)) (extChartAt I a a)
            (metricChartFrame g q a (extChartAt I a a) u) v) -
      metricChartFrame g q a (extChartAt I a a)
        (metricParametrizedCartanFrameConnection g
          (fun y => q ((extChartAt I a).symm y)) (extChartAt I a a)
            (metricChartFrame g q a (extChartAt I a a) v) u) := by
  have hbase := (extChartAt I a).left_inv (mem_extChartAt_source a)
  apply metricChartFrame_torsionFree g q a (mem_extChartAt_target a)
  simpa only [hbase] using hq


end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- A local frame domain expressed in one manifold chart. -/
def metricChartFrameDomain (a : M) (U : Set M) : Set E :=
  (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem isOpen_metricChartFrameDomain (a : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (metricChartFrameDomain (I := I) a U) :=
  (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) a) hU

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem center_mem_metricChartFrameDomain (a : M) {U : Set M} (ha : a ∈ U) :
    extChartAt I a a ∈ metricChartFrameDomain (I := I) a U := by
  refine ⟨mem_extChartAt_target a, ?_⟩
  simpa only [mem_preimage, (extChartAt I a).left_inv (mem_extChartAt_source a)] using ha

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem contMDiffOn_metricChartCoframe
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {U : Set M}
    (hq : ∀ u : E, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    (u : E) :
    ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
      (fun z => (⟨(extChartAt I a).symm z,
        ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (metricChartFrameDomain (I := I) a U) :=
  (hq u).comp ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).mono
    inter_subset_left) (fun _ hz => hz.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- The coordinate frame is an equivalence on the chart domain. -/
def metricChartFrameEquiv (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (z : E)
    (hz : z ∈ (extChartAt I a).target) : E ≃L[ℝ] E := by
  have hbase : (extChartAt I a).symm z ∈
      (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target hz
  exact (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm).trans
    ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ _ hbase)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem metricChartFrameEquiv_apply (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) (u : E) :
    metricChartFrameEquiv g q a z hz u = metricChartFrame g q a z u := by
  simp only [metricChartFrameEquiv, ContinuousLinearEquiv.trans_apply,
    Trivialization.coe_continuousLinearEquivAt_eq, metricChartFrame,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Matrix form of the first Cartan equation in an arbitrary manifold chart. -/
theorem metricChartFrame_torsionFree_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : E, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) (i j : ι) :
    fderiv ℝ (fun y => metricChartFrame g q a y (b j)) z (metricChartFrame g q a z (b i)) -
      fderiv ℝ (fun y => metricChartFrame g q a y (b i)) z (metricChartFrame g q a z (b j)) =
      (∑ k, LinearMap.toMatrix b b
        (metricParametrizedCartanFrameConnection g (fun y => q ((extChartAt I a).symm y)) z
          (metricChartFrame g q a z (b i))).toLinearMap k j • metricChartFrame g q a z (b k)) -
      (∑ k, LinearMap.toMatrix b b
        (metricParametrizedCartanFrameConnection g (fun y => q ((extChartAt I a).symm y)) z
          (metricChartFrame g q a z (b j))).toLinearMap k i • metricChartFrame g q a z (b k)) := by
  rw [metricChartFrame_torsionFree g q a hz hq]
  have heq (A : E →L[ℝ] E) (j : ι) :
      metricChartFrame g q a z (A (b j)) =
        ∑ k, LinearMap.toMatrix b b A.toLinearMap k j • metricChartFrame g q a z (b k) := by
    have h := congrArg (metricChartFrame g q a z) (b.sum_repr (A (b j)))
    simpa only [map_sum, map_smul, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe] using h.symm
  rw [heq, heq]

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]

/-- Transition from the `r` column frame into the `q` column frame. -/
def parametrizedCoframeTransition {f : V → M}
    (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) : F ≃ₗᵢ[ℝ] F :=
  (r x).symm.trans (q x)

/-- Local frame smoothness gives smooth transition coefficients. -/
theorem contDiffAt_parametrizedCoframeTransition
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V} {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n F B]
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x) :
    ContDiffAt ℝ n
      (fun y => (parametrizedCoframeTransition q r y).toContinuousLinearEquiv.toContinuousLinearMap) x := by
  classical
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro u
  let b := stdOrthonormalBasis ℝ F
  have hrepr : (fun y => parametrizedCoframeTransition q r y u) =
      (fun y => ∑ i, inner ℝ ((q y).symm (b i)) ((r y).symm u) • b i) := by
    funext y
    rw [← b.sum_repr (parametrizedCoframeTransition q r y u)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [b.repr_apply_apply]
    exact ((q y).symm.inner_map_map (b i) (parametrizedCoframeTransition q r y u)).symm.trans
      (by simp [parametrizedCoframeTransition])
  change ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) n
    (fun y => parametrizedCoframeTransition q r y u) x
  rw [hrepr]
  apply ContDiffAt.contMDiffAt
  apply ContDiffAt.sum
  intro i _
  exact ((hq (b i)).inner_bundle (hr u)).contDiffAt.smul contDiffAt_const


variable [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- The differentiated transition law for two genuine local column frames. -/
theorem parametrizedCartanFrameConnection_frameTransition
    (cov : CovariantDerivative I F B) {f : V → M}
    (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x)
    (X : V) (u : F) :
    fderiv ℝ (fun y => (parametrizedCoframeTransition q r y).toContinuousLinearEquiv.toContinuousLinearMap)
        x X u + parametrizedCartanFrameConnection cov q x X (parametrizedCoframeTransition q r x u) =
      parametrizedCoframeTransition q r x (parametrizedCartanFrameConnection cov r x X u) := by
  let e := trivializationAt F B (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F B (f x)
  let Q := parametrizedCoframeCoordinates e q
  let R := parametrizedCoframeCoordinates e r
  let G : V → F →L[ℝ] F :=
    fun y => (parametrizedCoframeTransition q r y).toContinuousLinearEquiv.toContinuousLinearMap
  have hQ := (contDiffAt_parametrizedCoframeCoordinates e q hq he).differentiableAt (by simp)
  have hR := (contDiffAt_parametrizedCoframeCoordinates e r hr he).differentiableAt (by simp)
  have hG := (contDiffAt_parametrizedCoframeTransition q r hq hr).differentiableAt (by simp)
  have hQR (y : V) (v : F) : Q y (G y v) = R y v := by
    simp only [Q, R, G, parametrizedCoframeCoordinates, parametrizedCoframeTransition,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hprod := hQ.hasFDerivAt.clm_apply
    (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u x))
  have hRapp := hR.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  have hd := congrArg (fun L => L X)
    ((hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => (hQR y u).symm))).unique hRapp)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_apply,
    zero_apply, map_zero, zero_add] at hd
  have hqC := parametrizedCartanFrameConnection_chartTransition cov e q hq he X (G x u)
  have hrC := parametrizedCartanFrameConnection_chartTransition cov e r hr he X u
  change fderiv ℝ Q x X (G x u) + chartConnectionForm cov e f x X (Q x (G x u)) =
    Q x (parametrizedCartanFrameConnection cov q x X (G x u)) at hqC
  change fderiv ℝ R x X u + chartConnectionForm cov e f x X (R x u) =
    R x (parametrizedCartanFrameConnection cov r x X u) at hrC
  have hinj : Function.Injective (Q x) := by
    intro v w hvw
    have h := congrArg (e.symmL ℝ (f x)) hvw
    simp only [Q, parametrizedCoframeCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      e.symmL_continuousLinearMapAt he] at h
    exact (q x).symm.injective h
  apply hinj
  change Q x (fderiv ℝ G x X u + parametrizedCartanFrameConnection cov q x X (G x u)) =
    Q x (G x (parametrizedCartanFrameConnection cov r x X u))
  rw [map_add, hQR, ← hrC, ← hqC, hQR]
  rw [← hd]
  abel


/-- Solving the genuine transition law gives `Aᵣ = G⁻¹ A_q G + G⁻¹ dG`,
with `G = q ∘ r⁻¹` and column convention `d + A`. -/
theorem parametrizedCartanFrameConnection_gauge
    (cov : CovariantDerivative I F B) {f : V → M}
    (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x)
    (X : V) (u : F) :
    parametrizedCartanFrameConnection cov r x X u =
      (parametrizedCoframeTransition q r x).symm
        (parametrizedCartanFrameConnection cov q x X (parametrizedCoframeTransition q r x u)) +
      (parametrizedCoframeTransition q r x).symm
        (fderiv ℝ (fun y => (parametrizedCoframeTransition q r y).toContinuousLinearEquiv.toContinuousLinearMap)
          x X u) := by
  apply (parametrizedCoframeTransition q r x).injective
  rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    ← parametrizedCartanFrameConnection_frameTransition cov q r hq hr]
  exact add_comm _ _


variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M]

/-- The local curvature transformation in the same transition as the actual
first-order frame law. -/
theorem parametrizedCartanFrameCurvature_gauge
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F)
    {U U' : Set V} (hU : IsOpen U) (hU' : IsOpen U')
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    (hr : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) U')
    {x : V} (hx : x ∈ U) (hx' : x ∈ U') (X Y : V) (u : F) :
    connectionFormCurvature (parametrizedCartanFrameConnection cov r) x X Y u =
      (parametrizedCoframeTransition q r x).symm
        (connectionFormCurvature (parametrizedCartanFrameConnection cov q) x X Y
          (parametrizedCoframeTransition q r x u)) :=
  parametrizedCartanFrameCurvature_coordChange cov hcov q r hU hU' hq hr hx hx' X Y u

/-- The actual Pontryagin four-forms in any two local coframes agree on their
overlap, after the differentiated connection transition has been proved. -/
theorem parametrizedFramePontryaginFourFormAt_frameIndependent
    (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F)
    {U U' : Set V} (hU : IsOpen U) (hU' : IsOpen U')
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    (hr : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) U')
    {x : V} (hx : x ∈ U) (hx' : x ∈ U') :
    parametrizedFramePontryaginFourFormAt b cov q x =
      parametrizedFramePontryaginFourFormAt b cov r x := by
  let e := trivializationAt F B (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F B (f x)
  rw [parametrizedFramePontryaginFourFormAt_eq_chart b cov hcov e q hU hq hx he,
    parametrizedFramePontryaginFourFormAt_eq_chart b cov hcov e r hU' hr hx' he]

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V M : Type*}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : M → Type*}
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]

@[simp] theorem parametrizedCoframeTransition_self {f : V → M}
    (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) :
    parametrizedCoframeTransition q q x = LinearIsometryEquiv.refl ℝ F := by
  ext u
  exact (q x).apply_symm_apply u

@[simp] theorem parametrizedCoframeTransition_trans {f : V → M}
    (q r s : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) :
    (parametrizedCoframeTransition r s x).trans (parametrizedCoframeTransition q r x) =
      parametrizedCoframeTransition q s x := by
  ext u
  simp only [parametrizedCoframeTransition, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem parametrizedCoframeTransition_symm {f : V → M}
    (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) (x : V) :
    (parametrizedCoframeTransition q r x).symm = parametrizedCoframeTransition r q x := by
  simp only [parametrizedCoframeTransition, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm]

variable [FiniteDimensional ℝ F]

theorem linearIsometryEquiv_det_eq_one_or_neg_one (G : F ≃ₗᵢ[ℝ] F) :
    LinearMap.det G.toLinearMap = 1 ∨ LinearMap.det G.toLinearMap = -1 := by
  let b := stdOrthonormalBasis ℝ F
  have hd := b.det_to_matrix_orthonormalBasis_real (b.map G)
  rw [Module.Basis.det_apply] at hd
  rw [← LinearMap.det_toMatrix b.toBasis]
  simpa only [LinearMap.toMatrix_eq_basisToMatrix, OrthonormalBasis.coe_map, OrthonormalBasis.coe_toBasis,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using hd

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [IsContMDiffRiemannianBundle I ∞ F B]

/-- The determinant sign of a smooth coframe transition is locally constant.
In particular, an oriented transition remains oriented after shrinking. -/
theorem parametrizedCoframeTransition_det_eventually_eq
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x) :
    ∀ᶠ y in 𝓝 x,
      LinearMap.det (parametrizedCoframeTransition q r y).toLinearMap =
        LinearMap.det (parametrizedCoframeTransition q r x).toLinearMap := by
  have hG := (contDiffAt_parametrizedCoframeTransition q r hq hr).continuousAt
  have hd := ContinuousLinearMap.continuous_det.continuousAt.comp hG
  rcases linearIsometryEquiv_det_eq_one_or_neg_one (parametrizedCoframeTransition q r x) with hx | hx
  · have hpos : 0 < LinearMap.det (parametrizedCoframeTransition q r x).toLinearMap := by
      rw [hx]; norm_num
    filter_upwards [hd.eventually (lt_mem_nhds hpos)] with y hy
    change 0 < LinearMap.det (parametrizedCoframeTransition q r y).toLinearMap at hy
    rw [hx]
    exact (linearIsometryEquiv_det_eq_one_or_neg_one (parametrizedCoframeTransition q r y)).resolve_right
      (by intro h; rw [h] at hy; norm_num at hy)
  · have hneg : LinearMap.det (parametrizedCoframeTransition q r x).toLinearMap < 0 := by
      rw [hx]; norm_num
    filter_upwards [hd.eventually (gt_mem_nhds hneg)] with y hy
    change LinearMap.det (parametrizedCoframeTransition q r y).toLinearMap < 0 at hy
    rw [hx]
    exact (linearIsometryEquiv_det_eq_one_or_neg_one (parametrizedCoframeTransition q r y)).resolve_left
      (by intro h; rw [h] at hy; norm_num at hy)


/-- A positive transition at one point remains positive on a neighborhood. -/
theorem exists_open_parametrizedCoframeTransition_det_eq_one
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x)
    (hpos : 0 < LinearMap.det (parametrizedCoframeTransition q r x).toLinearMap) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, LinearMap.det (parametrizedCoframeTransition q r y).toLinearMap = 1 := by
  have hx := (linearIsometryEquiv_det_eq_one_or_neg_one
    (parametrizedCoframeTransition q r x)).resolve_right (by
      intro h; rw [h] at hpos; norm_num at hpos)
  have heq := parametrizedCoframeTransition_det_eventually_eq q r hq hr
  rw [hx] at heq
  obtain ⟨U, hU, hopen, hxU⟩ := mem_nhds_iff.mp heq
  exact ⟨U, hopen, hxU, hU⟩

/-- The orientation transported by a local coframe transition is locally
constant, with its actual determinant sign. -/
theorem parametrizedCoframeTransition_orientation_eventually_eq
    {ι : Type*} [Fintype ι] (o : Orientation ℝ F ι)
    (hdim : Fintype.card ι = Module.finrank ℝ F)
    {f : V → M} (q r : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {x : V}
    (hq : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) x)
    (hr : ∀ u : F, ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) 0
      (fun y => (⟨f y, (r y).symm u⟩ : TotalSpace F B)) x) :
    ∀ᶠ y in 𝓝 x,
      Orientation.map ι (parametrizedCoframeTransition q r y).toLinearEquiv o =
        Orientation.map ι (parametrizedCoframeTransition q r x).toLinearEquiv o := by
  filter_upwards [parametrizedCoframeTransition_det_eventually_eq q r hq hr] with y hy
  rw [Orientation.map_eq_det_inv_smul o _ hdim, Orientation.map_eq_det_inv_smul o _ hdim]
  have hu : LinearEquiv.det (parametrizedCoframeTransition q r y).toLinearEquiv =
      LinearEquiv.det (parametrizedCoframeTransition q r x).toLinearEquiv :=
    Units.ext (by simpa only [LinearEquiv.coe_det] using hy)
  rw [hu]

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A metric coframe whose transported model basis realizes a prescribed
pointwise tangent orientation. -/
def positiveMetricTangentCoframe (b : OrthonormalBasis ι ℝ E)
    (g : SmoothRiemannianMetric I M) (x : M) (o : Orientation ℝ (TangentSpace I x) ι) :
    MetricTangentCoframe g x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let b₀ : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    b.map (defaultMetricTangentCoframe g x).symm
  exact (b₀.adjustToOrientation o).repr.trans b.repr.symm

@[simp] theorem positiveMetricTangentCoframe_orientation (b : OrthonormalBasis ι ℝ E)
    (g : SmoothRiemannianMetric I M) (x : M) (o : Orientation ℝ (TangentSpace I x) ι) :
    (metricCoframeBasis b.toBasis g (positiveMetricTangentCoframe b g x o)).orientation = o := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let b₀ : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    b.map (defaultMetricTangentCoframe g x).symm
  let bPos := b₀.adjustToOrientation o
  have hb : metricCoframeBasis b.toBasis g (positiveMetricTangentCoframe b g x o) =
      bPos.toBasis := by
    ext i
    change bPos.repr.symm (b.repr (b i)) = bPos i
    rw [b.repr_self, bPos.repr_symm_single]
  rw [hb]
  exact b₀.orientation_adjustToOrientation o

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffAt_multilinear_of_pointwise {k : ℕ} {n : ℕ∞ω}
    {T : P → ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F} {x : P}
    (hT : ∀ v, ContDiffAt ℝ n (fun y => T y v) x) : ContDiffAt ℝ n T x := by
  induction k with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ V F).symm.contDiff.contDiffAt.comp x (hT 0)
    convert h using 1
    ext y v
    exact congrArg (T y) (Subsingleton.elim _ _)
  | succ k ih =>
    have hc : ContDiffAt ℝ n (fun y => (T y).curryLeft) x := by
      rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro u
      exact (ih (fun v => hT (Fin.cons u v))).contDiffWithinAt
    have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => V) F).symm.contDiff.contDiffAt.comp x hc
    convert h using 1
    funext y
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => V) F).symm_apply_apply (T y)).symm

/-- Pointwise smoothness of a finite-dimensional alternating form implies
smoothness in the normed space of continuous alternating maps. -/
theorem contDiffAt_alternating_of_pointwise {k : ℕ} {n : ℕ∞ω}
    {T : P → V [⋀^Fin k]→L[ℝ] F} {x : P}
    (hT : ∀ v, ContDiffAt ℝ n (fun y => T y v) x) : ContDiffAt ℝ n T x := by
  have h := (ContinuousMultilinearMap.alternatizationCLM (𝕜 := ℝ) (F₁ := V) (F₂ := F)).contDiff.contDiffAt.comp x
    (contDiffAt_multilinear_of_pointwise (T := fun y => (T y).toContinuousMultilinearMap) hT)
  simpa only [Function.comp_def, ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap] using h

set_option maxSynthPendingDepth 3 in
omit [FiniteDimensional ℝ V] in
/-- Curvature loses one derivative from its connection coefficients. -/
theorem contDiffAt_connectionFormCurvature_apply {n : ℕ∞ω}
    {A : V → V →L[ℝ] F →L[ℝ] F} {x : V}
    (hA : ContDiffAt ℝ (n + 1) A x) (X Y : V) (u : F) :
    ContDiffAt ℝ n (fun y => connectionFormCurvature A y X Y u) x := by
  have hA0 : ContDiffAt ℝ n A x := hA.of_le (by exact le_self_add)
  have hd := hA.fderiv_right (m := n) le_rfl
  have hdXY : ContDiffAt ℝ n (fun y => fderiv ℝ A y X Y u) x := ((hd.clm_apply (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))).clm_apply
    (contDiffAt_const (c := u))
  have hdYX : ContDiffAt ℝ n (fun y => fderiv ℝ A y Y X u) x := ((hd.clm_apply (contDiffAt_const (c := Y))).clm_apply (contDiffAt_const (c := X))).clm_apply
    (contDiffAt_const (c := u))
  have hAX : ContDiffAt ℝ n (fun y => A y X) x := hA0.clm_apply (contDiffAt_const (c := X))
  have hAY : ContDiffAt ℝ n (fun y => A y Y) x := hA0.clm_apply (contDiffAt_const (c := Y))
  exact ((hdXY.sub hdYX).add (hAX.clm_apply (hAY.clm_apply contDiffAt_const))).sub
    (hAY.clm_apply (hAX.clm_apply contDiffAt_const))

set_option maxSynthPendingDepth 3 in
omit [FiniteDimensional ℝ V] in
/-- The endomorphism-valued curvature has the expected differential regularity. -/
theorem contDiffAt_connectionFormCurvatureEnd {n : ℕ∞ω}
    {A : V → V →L[ℝ] F →L[ℝ] F} {x : V}
    (hA : ContDiffAt ℝ (n + 1) A x) (X Y : V) :
    ContDiffAt ℝ n (fun y => connectionFormCurvatureEnd A y X Y) x := by
  have hA0 : ContDiffAt ℝ n A x := hA.of_le (by exact le_self_add)
  have hd := hA.fderiv_right (m := n) le_rfl
  have hdXY : ContDiffAt ℝ n (fun y => fderiv ℝ A y X Y) x := (hd.clm_apply (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))
  have hdYX : ContDiffAt ℝ n (fun y => fderiv ℝ A y Y X) x := (hd.clm_apply (contDiffAt_const (c := Y))).clm_apply (contDiffAt_const (c := X))
  have hAX : ContDiffAt ℝ n (fun y => A y X) x := hA0.clm_apply (contDiffAt_const (c := X))
  have hAY : ContDiffAt ℝ n (fun y => A y Y) x := hA0.clm_apply (contDiffAt_const (c := Y))
  exact ((hdXY.sub hdYX).add (hAX.clm_comp hAY)).sub (hAY.clm_comp hAX)

/-- The actual endomorphism-valued curvature two-form is smooth when its
connection coefficients have one more derivative. -/
theorem contDiffAt_connectionFormCurvatureTwoForm {n : ℕ∞ω}
    {A : V → V →L[ℝ] F →L[ℝ] F} {x : V}
    (hA : ContDiffAt ℝ (n + 1) A x) :
    ContDiffAt ℝ n (connectionFormCurvatureTwoForm A) x := by
  apply contDiffAt_alternating_of_pointwise
  intro v
  exact contDiffAt_connectionFormCurvatureEnd hA (v 0) (v 1)

end
end IndexTheory.Index

namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- Each curvature-matrix entry is a smooth two-form on the actual local
parameter domain, as a map into the normed alternating-form space. -/
theorem contDiffAt_parametrizedFrameCurvatureTwoFormMatrix
    {ι : Type*} (b : Module.Basis ι ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => parametrizedFrameCurvatureTwoFormMatrix b cov q y i j) x := by
  have hA := contDiffAt_parametrizedCartanFrameConnection cov hcov q hU hq hx
  apply contDiffAt_alternating_of_pointwise
  intro v
  have hR := contDiffAt_connectionFormCurvature_apply (n := ∞)
    (A := parametrizedCartanFrameConnection cov q) (by simpa using hA) (v 0) (v 1) (b j)
  exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x hR

/-- The actual local Pontryagin polynomial is a smooth map to continuous
four-forms. Its definition imposes no smooth behavior outside the frame domain. -/
theorem contDiffAt_parametrizedFramePontryaginFourFormAt
    (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : V → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set V} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : V} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (parametrizedFramePontryaginFourFormAt b cov q) x := by
  change ContDiffAt ℝ ∞ (fun y => (-(1 / (8 * Real.pi ^ 2))) •
    (∑ i, ∑ j, ContinuousAlternatingMap.wedgeProduct
      (parametrizedFrameCurvatureTwoFormMatrix b cov q y i j)
      (parametrizedFrameCurvatureTwoFormMatrix b cov q y j i)
      (ContinuousLinearMap.mul ℝ ℝ))) x
  apply ContDiffAt.const_smul
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((ContinuousAlternatingMap.wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)).contDiff.contDiffAt.comp x
    (contDiffAt_parametrizedFrameCurvatureTwoFormMatrix b cov hcov q hU hq hx i j)).clm_apply
      (contDiffAt_parametrizedFrameCurvatureTwoFormMatrix b cov hcov q hU hq hx j i)

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Genuine metric-frame curvature entries vary smoothly as continuous
alternating two-forms throughout the local parameter domain. -/
theorem contDiffAt_metricParametrizedFrameCurvatureTwoFormMatrix
    {ι : Type*} (b : Module.Basis ι ℝ E)
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => metricParametrizedFrameCurvatureTwoFormMatrix b g q y i j) x := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @contDiffAt_parametrizedFrameCurvatureTwoFormMatrix P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ ι b (LeviCivita g)
    (LeviCivita_isContMDiff g) f q U hU hq x hx i j

/-- The Levi-Civita Pontryagin polynomial is smooth on every genuine local
metric-frame parameter domain, as a map to continuous four-forms. -/
theorem contDiffAt_metricParametrizedFramePontryaginFourFormAt
    (b : Module.Basis (Fin 4) ℝ E)
    (g : SmoothRiemannianMetric I M) {f : P → M}
    (q : ∀ y, MetricTangentCoframe g (f y)) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {x : P} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (metricParametrizedFramePontryaginFourFormAt b g q) x := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @contDiffAt_parametrizedFramePontryaginFourFormAt P _ _ _ E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ b (LeviCivita g)
    (LeviCivita_isContMDiff g) f q U hU hq x hx

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section

/-- Orthonormal coframes that induce the same basis orientation differ by a
special orthogonal transformation. -/
theorem linearIsometryEquiv_transition_det_eq_one_of_orientation_eq
    {F B : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ F) (q r : B ≃ₗᵢ[ℝ] F)
    (h : (b.map q.symm.toLinearEquiv).orientation =
      (b.map r.symm.toLinearEquiv).orientation) :
    LinearMap.det (r.symm.trans q).toLinearEquiv.toLinearMap = 1 := by
  have hqq : (b.map q.symm.toLinearEquiv).map q.toLinearEquiv = b := by
    ext i
    exact q.apply_symm_apply (b i)
  have hrq : (b.map r.symm.toLinearEquiv).map q.toLinearEquiv =
      b.map (r.symm.trans q).toLinearEquiv := by
    ext i
    rfl
  have hm := congrArg (Orientation.map ι q.toLinearEquiv) h
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_map, hqq, hrq] at hm
  have hpos : 0 < LinearMap.det (r.symm.trans q).toLinearEquiv.toLinearMap :=
    (Orientation.map_eq_iff_det_pos b.orientation (r.symm.trans q).toLinearEquiv
      (Module.finrank_eq_card_basis b).symm).mp (by rw [← Module.Basis.orientation_map]; exact hm.symm)
  rcases linearIsometryEquiv_det_eq_one_or_neg_one (r.symm.trans q) with hdet | hdet
  · exact hdet
  · rw [hdet] at hpos
    norm_num at hpos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The orthogonal change of components from a metric coframe `r` to `q`,
using the actual metric-induced tangent inner product. -/
def MetricTangentCoframe.transition (g : SmoothRiemannianMetric I M) {x : M}
    (q r : MetricTangentCoframe g x) : E ≃ₗᵢ[ℝ] E := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact r.symm.trans q

omit [FiniteDimensional ℝ E] in
@[simp] theorem MetricTangentCoframe.transition_apply
    (g : SmoothRiemannianMetric I M) {x : M} (q r : MetricTangentCoframe g x) (u : E) :
    MetricTangentCoframe.transition g q r u =
      q.toContinuousLinearEquiv g ((r.toContinuousLinearEquiv g).symm u) := rfl

/-- Positive local metric coframes have determinant-one changes of components
at every point of overlap; their common orientation is not chosen anew. -/
theorem MetricTangentCoframe.transition_det_eq_one_of_orientation_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (g : SmoothRiemannianMetric I M) {x : M} (q r : MetricTangentCoframe g x)
    (h : (metricCoframeBasis b g q).orientation = (metricCoframeBasis b g r).orientation) :
    LinearMap.det (MetricTangentCoframe.transition g q r).toLinearEquiv.toLinearMap = 1 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact linearIsometryEquiv_transition_det_eq_one_of_orientation_eq b q r h

end
end IndexTheory.Index

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The pullback of the intrinsic metric Pontryagin form is smooth as a
continuous four-form on any smooth local parameter domain. No frame appears
in the statement and the parameterization may have arbitrary rank. -/
theorem contDiffOn_metricPontryaginFourForm_pullback
    (b : OrthonormalBasis (Fin 4) ℝ E) (g : SmoothRiemannianMetric I M)
    {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => (show P [⋀^Fin 4]→L[ℝ] ℝ from
      (metricPontryaginFourForm g (f y)).compContinuousLinearMap
      ((mfderiv 𝓘(ℝ, P) I f y).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) y).symm.toContinuousLinearMap))) U := by
  intro x hx
  obtain ⟨W, hW, hxW, _, q, _, hq, _⟩ :=
    exists_local_metricParametrizedCartanFrame g hU hf hx
      (defaultMetricTangentCoframe g (f x))
  have h := contDiffAt_metricParametrizedFramePontryaginFourFormAt b.toBasis g q hW hq hxW
  apply ContDiffAt.contDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact (metricParametrizedFramePontryaginFourFormAt_eq_metricPontryaginFourForm
    b g q hW hq hy).symm

end
end IndexTheory.Index
