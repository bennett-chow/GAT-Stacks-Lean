/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTransplantChildrenPrime
import RicciFlow.Bamler.Structure.Thm1560RowTransplantFamilyConvergenceChildren
import RicciFlow.Bamler.Structure.Thm1550SliceChangeOfVariablesProof
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! # Theorem 15.60, the generic transplant: change of variables children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5476–5479 (the pushforward of the test measures).

Two generic leaves of the Theorem 15.60 row transplant rest on one change of variables for an
injective local diffeomorphism `ψ : U → P` of Riemannian manifolds:
`map (ψ|_U) (J · vol_N|_U) = vol_P|_{ψ(U)}`, `J = riemannianTransplantJacobian g_N g_P ψ`.

* (a′) `RiemannianTransplantDensityStatement'` (`Thm1560RowDoubleWeakTransplantChildrenPrime`);
* (F1) `RiemannianTransplantJacobianIdentityStatement`
  (`Thm1560RowTransplantFamilyConvergenceChildren`).

The shared children, frozen here:

* (CV) `RiemannianTransplantChangeOfVariablesStatement`: the change of variables, in integral
  form, with the intrinsic Jacobian `J`;
* (JR) `RiemannianTransplantJacobianRegularityStatement`: `J > 0` and `J` smooth on `U`;
* (R) `RiemannianTransplantRegularityStatement`: the transplant `w ∘ ψ⁻¹` (`thm1550Transplant`)
  of a compactly supported `w` is continuous, resp. smooth, for a generic model `F` (the analogue
  of `thm1550Transplant_contMDiff`, stated there only for `𝓡 d`).

Closers: `riemannianTransplantDensity_of_children` (the full child (a), with the Jacobian
clause), `riemannianTransplantDensity'_of_children` (a′) and
`riemannianTransplantJacobianIdentity_of_children` (F1, through the uniqueness of continuous
transplants, `isMeasureTransplant_unique`). All three children are proved here
(`riemannianTransplantChangeOfVariables`, `riemannianTransplantJacobianRegularity`,
`riemannianTransplantRegularity`), so (a), (a′) and (F1) hold outright
(`riemannianTransplantDensity`, `riemannianTransplantDensity'`,
`riemannianTransplantJacobianIdentity`).

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology NNReal Matrix
namespace RicciFlow.Bamler.Structure

/-! ## Linear algebra: the Jacobian is basis independent -/

/-- The ratio of the Gram determinants of two bilinear forms does not depend on the basis. -/
theorem riemannianTransplant_gramDet_ratio {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (B C : LinearMap.BilinForm ℝ V) (b c : Module.Basis (Fin n) ℝ V) :
    (Matrix.of fun i j => B (c i) (c j)).det / (Matrix.of fun i j => C (c i) (c j)).det =
      (Matrix.of fun i j => B (b i) (b j)).det / (Matrix.of fun i j => C (b i) (b j)).det := by
  have key : ∀ A : LinearMap.BilinForm ℝ V, (Matrix.of fun i j => A (c i) (c j)).det =
      (b.toMatrix c).det * (b.toMatrix c).det * (Matrix.of fun i j => A (b i) (b j)).det := by
    intro A
    have h1 : (Matrix.of fun i j => A (c i) (c j)) =
        (b.toMatrix c)ᵀ * LinearMap.BilinForm.toMatrix b A * b.toMatrix c := by
      rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply]
    have h2 : LinearMap.BilinForm.toMatrix b A = Matrix.of fun i j => A (b i) (b j) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply]
    rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hP : (b.toMatrix c).det ≠ 0 := by
    have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  rw [key B, key C, mul_div_mul_left _ _ (mul_ne_zero hP hP)]

/-! ## Uniqueness of continuous transplants -/

/-- Two continuous transplants of the same `w μ` against an open-positive `ν` agree: test
against `G = e₁ - e₂`. -/
theorem isMeasureTransplant_unique {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [ν.IsOpenPosMeasure] {ψ : X → Y} {w : X → ℝ} {e₁ e₂ : Y → ℝ}
    (h₁ : IsMeasureTransplant μ ν ψ w e₁) (h₂ : IsMeasureTransplant μ ν ψ w e₂) : e₁ = e₂ := by
  have hc : Continuous fun x => e₁ x - e₂ x := h₁.1.sub h₂.1
  obtain ⟨-, hi₁, he₁⟩ := h₁.2 _ hc
  obtain ⟨-, hi₂, he₂⟩ := h₂.2 _ hc
  have hsq : (fun x => (e₁ x - e₂ x) * (e₁ x - e₂ x)) =
      fun x => e₁ x * (e₁ x - e₂ x) - e₂ x * (e₁ x - e₂ x) := by
    funext x
    ring
  have hint : Integrable (fun x => (e₁ x - e₂ x) * (e₁ x - e₂ x)) ν := by
    rw [hsq]
    exact hi₁.sub hi₂
  have h0 : ∫ x, (e₁ x - e₂ x) * (e₁ x - e₂ x) ∂ν = 0 := by
    rw [hsq, integral_sub hi₁ hi₂, ← he₁, ← he₂, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) hint).1 h0
  have hall := (Continuous.ae_eq_iff_eq ν (hc.mul hc) continuous_zero).1 hae
  funext x
  have h := congrFun hall x
  simp only [Pi.mul_apply, Pi.zero_apply, mul_self_eq_zero, sub_eq_zero] at h
  exact h

/-! ## Generic manifold lemmas -/

section Generic

variable {F E' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]

omit [FiniteDimensional ℝ E'] in
/-- The inverse function theorem in the form used by the leaves: a map smooth on an open `U`
with bijective differential at the points of `U` is a local diffeomorphism there. -/
theorem riemannianTransplant_isLocalDiffeomorphAt {ψ : N → P} {U : Set N} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ U)
    (hd : ∀ q ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q)) {q : N} (hq : q ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q := by
  have := FiniteDimensional.complete ℝ F
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, F) q) := inferInstanceAs (FiniteDimensional ℝ F)
  refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU hq hs ⟨(LinearEquiv.ofBijective
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q : TangentSpace 𝓘(ℝ, F) q →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E') (ψ q))
        (hd q hq)).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, F) ∞ N]
  [IsManifold 𝓘(ℝ, E') ∞ P] in
/-- Near `m q`, `q` in the injectivity domain, the transplant is `w` composed with a local
inverse of `m` (`thm1550Transplant_eventuallyEq` for a generic model). -/
theorem riemannianTransplant_eventuallyEq {m : N → P} {U : Set N} {w : N → ℝ}
    (hU : IsOpen U) (hinj : InjOn m U) (hwU : tsupport w ⊆ U) {q : N} (hq : q ∈ U)
    (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ m q) :
    thm1550Transplant m (tsupport w) w =ᶠ[𝓝 (m q)] w ∘ hloc.localInverse := by
  have hopen : IsOpen (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' U) :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse.open_source hU
  have hmem : m q ∈ hloc.localInverse.source ∩ hloc.localInverse ⁻¹' U := by
    refine ⟨hloc.localInverse_mem_source, ?_⟩
    change hloc.localInverse (m q) ∈ U
    rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
    exact hq
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have h1 := hloc.localInverse_right_inv hy.1
  calc thm1550Transplant m (tsupport w) w y
      = thm1550Transplant m (tsupport w) w (m (hloc.localInverse y)) := by rw [h1]
    _ = w (hloc.localInverse y) := thm1550Transplant_apply_of_injOn hinj hwU
          (fun _ h => image_eq_zero_of_notMem_tsupport h) hy.2

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, F) ∞ N]
  [IsManifold 𝓘(ℝ, E') ∞ P] in
/-- The transplant of a continuous `w` is continuous. -/
theorem riemannianTransplant_continuous [T2Space P] {m : N → P} {U : Set N} {w : N → ℝ}
    (hU : IsOpen U) (hm : ContinuousOn m U) (hinj : InjOn m U)
    (hloc : ∀ q ∈ tsupport w, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ m q)
    (hw : Continuous w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U) :
    Continuous (thm1550Transplant m (tsupport w) w) := by
  have hcl : IsClosed (m '' tsupport w) := (hwc.image_of_continuousOn (hm.mono hwU)).isClosed
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hz
    have hl := hloc q hq
    exact (hw.continuousAt.comp hl.contMDiffAt_localInverse.continuousAt).congr
      (riemannianTransplant_eventuallyEq hU hinj hwU (hwU hq) hl).symm
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
    exact (thm1550Transplant_eq_zero_of_notMem hy).symm

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, F) ∞ N]
  [IsManifold 𝓘(ℝ, E') ∞ P] in
/-- The transplant of a smooth `w` is smooth (`thm1550Transplant_contMDiff`, generic model). -/
theorem riemannianTransplant_contMDiff [T2Space P] {m : N → P} {U : Set N} {w : N → ℝ}
    (hU : IsOpen U) (hm : ContinuousOn m U) (hinj : InjOn m U)
    (hloc : ∀ q ∈ tsupport w, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ m q)
    (hw : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U) :
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ (thm1550Transplant m (tsupport w) w) := by
  have hcl : IsClosed (m '' tsupport w) := (hwc.image_of_continuousOn (hm.mono hwU)).isClosed
  intro z
  by_cases hz : z ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hz
    have hl := hloc q hq
    exact (hw.contMDiffAt.comp (m q) hl.contMDiffAt_localInverse).congr_of_eventuallyEq
      (riemannianTransplant_eventuallyEq hU hinj hwU (hwU hq) hl)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
    exact thm1550Transplant_eq_zero_of_notMem hy

variable [T2Space N] [SigmaCompactSpace N] [T2Space P] [SigmaCompactSpace P]

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
/-- On the open subtype `U`, the volume density of the pulled-back metric `(ψ|_U)^* g_P`
against `g_N|_U` is the intrinsic Jacobian `J`: both are `√(det Gram(ψ^* g_P) / det Gram(g_N))`,
in the chart basis, resp. in `Module.finBasis`, and the ratio does not depend on the basis. -/
theorem riemannianTransplant_density_eq_jacobian (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P) (ψ : N → P) (U : Opens N) [SigmaCompactSpace U]
    (hf : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ (fun y : U => ψ y))
    (hfi : Function.Injective (fun y : U => ψ y)) (y : U)
    (hψ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E') ψ y) :
    riemannianVolumeDensity (gN.restrictOpen U)
        (pullbackMetricOfInjectiveLocalDiffeomorph gP (fun y : U => ψ y) hf hfi) y =
      riemannianTransplantJacobian gN gP ψ y := by
  classical
  set pull := pullbackMetricOfInjectiveLocalDiffeomorph gP (fun y : U => ψ y) hf hfi
    with hpulldef
  set b := centeredChartTangentBasis (I := 𝓘(ℝ, F)) y with hb
  set B : LinearMap.BilinForm ℝ F := ((gP.inner (ψ y)).bilinearComp
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ (y : N)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ (y : N))).toBilinForm
    with hB
  set C : LinearMap.BilinForm ℝ F := (gN.inner (y : N)).toBilinForm with hC
  have hpull : chartGramMatrix pull y y = Matrix.of fun i j => B (b i) (b j) := by
    ext i j
    rw [chartGramMatrix_apply, DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self,
      DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self,
      pullbackMetricOfInjectiveLocalDiffeomorph_inner]
    change gP.inner (ψ y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (fun y : U => ψ y) y (b i))
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (fun y : U => ψ y) y (b j)) = _
    rw [thm1550SCV_mfderiv_restrict ψ U y hψ, thm1550SCV_mfderiv_restrict ψ U y hψ]
    rfl
  have hN : chartGramMatrix (gN.restrictOpen U) y y = Matrix.of fun i j => C (b i) (b j) := by
    ext i j
    rw [chartGramMatrix_apply, DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self,
      DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self,
      SmoothRiemannianMetric.restrictOpen_inner]
    rfl
  have hpos : 0 < (chartGramMatrix (gN.restrictOpen U) y y).det :=
    Real.sqrt_pos.mp (chartDensity_pos (I := 𝓘(ℝ, F)) (gN.restrictOpen U) y
      (mem_chart_source F y))
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ y (mem_chart_source F y)]
  unfold chartDensity riemannianTransplantJacobian
  rw [← Real.sqrt_div' _ hpos.le, hpull, hN]
  congr 1
  exact (riemannianTransplant_gramDet_ratio B C b (Module.finBasis ℝ F)).symm

omit [SigmaCompactSpace P] in
/-- The Jacobian is positive and smooth on `U` (it is the volume density of `(ψ|_U)^* g_P`). -/
theorem riemannianTransplantJacobian_pos_contMDiffOn (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P) {ψ : N → P} {U : Set N} (hU : IsOpen U)
    (hloc : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q) (hinj : InjOn ψ U) :
    (∀ q ∈ U, 0 < riemannianTransplantJacobian gN gP ψ q) ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (riemannianTransplantJacobian gN gP ψ) U := by
  set V : Opens N := ⟨U, hU⟩ with hVdef
  have _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) V.isOpen)
  have hf : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ (fun y : V => ψ y) :=
    isLocalDiffeomorph_restrict_open V (fun x => hloc x x.2)
  have hfi : Function.Injective (fun y : V => ψ y) := fun x y hxy =>
    Subtype.ext (hinj x.2 y.2 hxy)
  have heq : (fun y : V => riemannianTransplantJacobian gN gP ψ y) =
      riemannianVolumeDensity (gN.restrictOpen V)
        (pullbackMetricOfInjectiveLocalDiffeomorph gP _ hf hfi) := by
    funext y
    exact (riemannianTransplant_density_eq_jacobian gN gP ψ V hf hfi y
      ((hloc y y.2).mdifferentiableAt (by simp))).symm
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have h := congrFun heq ⟨q, hq⟩
    simp only at h
    rw [h]
    exact riemannianVolumeDensity_pos _ _ _
  · have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞
        (fun y : V => riemannianTransplantJacobian gN gP ψ y) ⟨q, hq⟩ := by
      rw [heq]
      exact (riemannianVolumeDensity_contMDiff _ _).contMDiffAt
    exact (contMDiffAt_subtype_iff.mp h1).contMDiffWithinAt

/-- The change of variables through an injective local diffeomorphism on an open `U`, with the
intrinsic Jacobian (`thm1550SCV_changeOfVariables` without the pinch). -/
theorem riemannianTransplant_changeOfVariables (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P) {ψ : N → P} {U : Set N} (hU : IsOpen U)
    (hloc : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q) (hinj : InjOn ψ U)
    (G : P → ℝ) (hG : ∀ x ∉ ψ '' U, G x = 0) :
    ∫ x, G x ∂riemannianVolumeMeasure 𝓘(ℝ, E') P gP =
      ∫ q, U.indicator (fun q => G (ψ q) * riemannianTransplantJacobian gN gP ψ q) q
        ∂riemannianVolumeMeasure 𝓘(ℝ, F) N gN := by
  classical
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  let _ : MeasurableSpace P := borel P
  have _ : BorelSpace P := ⟨rfl⟩
  set V : Opens N := ⟨U, hU⟩ with hVdef
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  have _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) V.isOpen)
  set f : V → P := fun y => ψ y with hfdef
  have hf : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ f :=
    isLocalDiffeomorph_restrict_open V (fun x => hloc x x.2)
  have hfi : Function.Injective f := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
  set pull := pullbackMetricOfInjectiveLocalDiffeomorph gP f hf hfi with hpull
  set hV := gN.restrictOpen V with hhV
  set ρ := riemannianVolumeDensity hV pull with hρ
  have hρpos : ∀ x, 0 < ρ x := riemannianVolumeDensity_pos hV pull
  have hρc : Continuous ρ := (riemannianVolumeDensity_contMDiff hV pull).continuous
  have hρJ : ∀ y : V, ρ y = riemannianTransplantJacobian gN gP ψ y := fun y =>
    riemannianTransplant_density_eq_jacobian gN gP ψ V hf hfi y
      ((hloc y y.2).mdifferentiableAt (by simp))
  have hemb : MeasurableEmbedding f :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi
      hf.isOpenMap).measurableEmbedding
  have hmap := riemannianVolumeMeasure_map_of_injective_local_isometry pull gP f hf hfi
    (fun x v w => pullbackMetricOfInjectiveLocalDiffeomorph_inner gP f hf hfi x v w)
  have hrange : ψ '' U ⊆ range f := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  have step1 : ∫ x, G x ∂riemannianVolumeMeasure 𝓘(ℝ, E') P gP =
      ∫ x, G (f x) ∂riemannianVolumeMeasure 𝓘(ℝ, F) V pull := by
    rw [← hemb.integral_map, hmap,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG x fun h' => hx (hrange h')]
  have step2 : ∫ x, G (f x) ∂riemannianVolumeMeasure 𝓘(ℝ, F) V pull =
      ∫ x, ρ x * G (f x) ∂riemannianVolumeMeasure 𝓘(ℝ, F) V hV := by
    rw [riemannianVolumeMeasure_eq_withDensity hV pull]
    have hm : Measurable fun x => (ρ x).toNNReal := hρc.measurable.real_toNNReal
    rw [show (fun x => ENNReal.ofReal (ρ x)) = fun x => ((ρ x).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρpos x).le]
  have hval : MeasurableEmbedding (Subtype.val : V → N) :=
    V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have step3 : ∫ x, ρ x * G (f x) ∂riemannianVolumeMeasure 𝓘(ℝ, F) V hV =
      ∫ q, U.indicator (fun q => G (ψ q) * riemannianTransplantJacobian gN gP ψ q) q
        ∂riemannianVolumeMeasure 𝓘(ℝ, F) N gN := by
    have hpt : ∀ x : V, ρ x * G (f x) =
        U.indicator (fun q => G (ψ q) * riemannianTransplantJacobian gN gP ψ q) x := by
      intro x
      rw [indicator_of_mem (show (x : N) ∈ U from x.2), hρJ x, mul_comm]
    simp_rw [hpt]
    rw [← hval.integral_map
        (g := fun q => U.indicator (fun q => G (ψ q) * riemannianTransplantJacobian gN gP ψ q) q),
      riemannianVolumeMeasure_map_restrictOpen gN V]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => indicator_of_notMem hq _
  rw [step1, step2, step3]

end Generic

attribute [local instance] borelOf

/-! ## The children -/

/-- **(CV), generic: the change of variables with the intrinsic Jacobian.** Source: proof of
Theorem 15.60, TeX lines 5476–5479. Let `(N, g_N)`, `(P, g_P)` be Riemannian manifolds without
boundary, `U ⊆ N` open, `ψ` injective on `U` and a local diffeomorphism at every point of `U`.
For every `G : P → ℝ` vanishing off `ψ(U)`,
`∫ G dg_P = ∫ 1_U (G ∘ ψ) J dg_N`, `J = riemannianTransplantJacobian g_N g_P ψ`.

*Route (≈ 150 lines; proved, `riemannianTransplant_changeOfVariables`).* On the open subtype `U`,
`f = ψ|_U` is an injective local diffeomorphism; `map f vol(f^* g_P) = vol_{g_P}|_{range f}`
(`riemannianVolumeMeasure_map_of_injective_local_isometry`), `vol(f^* g_P) = ρ vol(g_N|_U)`
(`riemannianVolumeMeasure_eq_withDensity`), `vol(g_N|_U) = vol(g_N)|_U`
(`riemannianVolumeMeasure_map_restrictOpen`), exactly as in `thm1550SCV_changeOfVariables`; and
`ρ = J` on `U` (`riemannianTransplant_density_eq_jacobian`: both are the square root of a ratio
of Gram determinants of `ψ^* g_P` and `g_N`, the ratio being basis independent,
`riemannianTransplant_gramDet_ratio`).

*Refute pass.* Vacuity: none (`U = ∅` forces `G = 0`). Integrability: none needed, the identity
is an equality of Bochner integrals through a measurable embedding and a density, valid
unconditionally. Junk: `J` is read only on `U` (indicator). Dimensions: a local diffeomorphism
forces `dim N = dim P`. Flat check: `ψ` an isometry onto its image gives `J = 1` and invariance
of volume. Verdict: true; generic. -/
def RiemannianTransplantChangeOfVariablesStatement.{uF, uE', uN, uP} : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E' : Type uE') [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (P : Type uP) [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    [T2Space P] [SigmaCompactSpace P]
    (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N) (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P)
    (ψ : N → P) (U : Set N), IsOpen U →
    (∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q) → InjOn ψ U →
    ∀ G : P → ℝ, (∀ x ∉ ψ '' U, G x = 0) →
      ∫ x, G x ∂riemannianVolumeMeasure 𝓘(ℝ, E') P gP =
        ∫ q, U.indicator (fun q => G (ψ q) * riemannianTransplantJacobian gN gP ψ q) q
          ∂riemannianVolumeMeasure 𝓘(ℝ, F) N gN

/-- **(JR), generic: the Jacobian is positive and smooth on `U`.** Same setting as (CV).

*Route (≈ 40 lines; proved, `riemannianTransplantJacobian_pos_contMDiffOn`).* On the open
subtype, `J` is the volume density `ρ` of `(ψ|_U)^* g_P` against `g_N|_U`
(`riemannianTransplant_density_eq_jacobian`), which is positive and smooth
(`riemannianVolumeDensity_pos`, `riemannianVolumeDensity_contMDiff`); smoothness passes from the
open subtype to `U` (`contMDiffAt_subtype_iff`).

*Refute pass.* Vacuity: none. Junk: off `U` the differential may be singular and `J = 0`; only
`U` is claimed. Verdict: true; generic. -/
def RiemannianTransplantJacobianRegularityStatement.{uF, uE', uN, uP} : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E' : Type uE') [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (P : Type uP) [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    [T2Space P] [SigmaCompactSpace P]
    (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N) (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P)
    (ψ : N → P) (U : Set N), IsOpen U →
    (∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q) → InjOn ψ U →
    (∀ q ∈ U, 0 < riemannianTransplantJacobian gN gP ψ q) ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (riemannianTransplantJacobian gN gP ψ) U

/-- **(R), generic: regularity of the transplant.** Let `m : N → P` be continuous and injective
on an open `U`, a local diffeomorphism at the points of `supp w`, `w` compactly supported in `U`.
Then `thm1550Transplant m (supp w) w` (`w ∘ m⁻¹` on `m(supp w)`, `0` elsewhere) is continuous if
`w` is, and smooth if `w` is.

*Route (≈ 60 lines; proved, `riemannianTransplant_continuous`, `riemannianTransplant_contMDiff`).*
`thm1550Transplant_contMDiff` with the model `𝓡 d` replaced by `𝓘(ℝ, F)`: near `m(q)`,
`q ∈ supp w`, the transplant is `w ∘ m⁻¹_loc` (`riemannianTransplant_eventuallyEq`); off the
compact `m(supp w)` it vanishes on an open set.

*Refute pass.* Vacuity: none. Junk: `m` only continuous on `U`, enough for compactness of
`m(supp w)`. Verdict: true; generic. -/
def RiemannianTransplantRegularityStatement.{uF, uE', uN, uP} : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E' : Type uE') [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (P : Type uP) [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    [T2Space P] [SigmaCompactSpace P]
    (m : N → P) (U : Set N) (w : N → ℝ), IsOpen U → ContinuousOn m U → InjOn m U →
    (∀ q ∈ tsupport w, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ m q) →
    HasCompactSupport w → tsupport w ⊆ U →
    (Continuous w → Continuous (thm1550Transplant m (tsupport w) w)) ∧
      (ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w →
        ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ (thm1550Transplant m (tsupport w) w))

/-! ## The closers -/

/-- **Child (a) over (CV), (JR), (R).** The transplant is `e = (w / J) ∘ ψ⁻¹` on `ψ(supp w)`,
`0` elsewhere (`thm1550Transplant`). -/
theorem riemannianTransplantDensity_of_children.{uF, uE', uN, uP}
    (hcv : RiemannianTransplantChangeOfVariablesStatement.{uF, uE', uN, uP})
    (hjr : RiemannianTransplantJacobianRegularityStatement.{uF, uE', uN, uP})
    (hr : RiemannianTransplantRegularityStatement.{uF, uE', uN, uP}) :
    RiemannianTransplantDensityStatement.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ gN gP ψ U hU hs hi hd w hw hwc hwU
  have _ := borelSpace_borelOf N
  have _ := borelSpace_borelOf P
  have hloc : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ q :=
    fun q hq => riemannianTransplant_isLocalDiffeomorphAt hU hs hd hq
  obtain ⟨hJpos, hJs⟩ := hjr F E' N P gN gP ψ U hU hloc hi
  set J := riemannianTransplantJacobian gN gP ψ with hJdef
  set w' : N → ℝ := fun q => w q / J q with hw'def
  have hsupp' : Function.support w' ⊆ Function.support w := by
    intro q hq
    simp only [Function.mem_support, hw'def] at hq ⊢
    intro h0
    exact hq (by rw [h0, zero_div])
  have htsupp' : tsupport w' ⊆ tsupport w := closure_mono hsupp'
  have hwU' : tsupport w' ⊆ U := htsupp'.trans hwU
  have hwc' : HasCompactSupport w' := hwc.mono hsupp'
  have hw'c : Continuous w' :=
    (hw.continuousOn.div hJs.continuousOn fun q hq =>
      (hJpos q hq).ne').continuous_of_tsupport_subset hU hwU'
  have hw'0 : ∀ q ∉ tsupport w', w' q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport hq
  set e := thm1550Transplant ψ (tsupport w') w' with hedef
  obtain ⟨hec, hes⟩ := hr F E' N P ψ U w' hU hs.continuousOn hi
    (fun q hq => hloc q (hwU' hq)) hwc' hwU'
  have hcpt : IsCompact (ψ '' tsupport w') :=
    hwc'.image_of_continuousOn (hs.continuousOn.mono hwU')
  have he0 : ∀ x ∉ ψ '' tsupport w', e x = 0 := fun x hx =>
    thm1550Transplant_eq_zero_of_notMem hx
  have hte : tsupport e ⊆ ψ '' tsupport w' :=
    closure_minimal (fun x hx => by_contra fun h => hx (he0 x h)) hcpt.isClosed
  have heψ : ∀ q ∈ U, e (ψ q) = w q / J q := fun q hq =>
    thm1550Transplant_apply_of_injOn hi hwU' hw'0 hq
  have hecs : HasCompactSupport e := hcpt.of_isClosed_subset (isClosed_tsupport e) hte
  have hecont : Continuous e := hec hw'c
  refine ⟨e, ⟨hecont, fun G hG => ?_⟩, hte.trans (image_mono htsupp'), fun hws => hes ?_,
    fun q hq => ?_⟩
  · have h1c : Continuous fun q => w q * G (ψ q) := by
      refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
      · exact hw.continuousOn.mul (hG.comp_continuousOn hs.continuousOn)
      · exact tsupport_mul_subset_left.trans hwU
    have h1s : HasCompactSupport fun q => w q * G (ψ q) := hwc.mul_right
    have h2c : Continuous fun x => e x * G x := hecont.mul hG
    have h2s : HasCompactSupport fun x => e x * G x := hecs.mul_right
    have _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, F)) (M := N) gN
    have _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E')) (M := P) gP
    refine ⟨h1c.integrable_of_hasCompactSupport h1s, h2c.integrable_of_hasCompactSupport h2s, ?_⟩
    rw [hcv F E' N P gN gP ψ U hU hloc hi (fun x => e x * G x) fun x hx => by
      rw [he0 x fun h => hx (image_mono hwU' h), zero_mul]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ U
    · simp only [indicator_of_mem hq]
      rw [heψ q hq, mul_right_comm, div_mul_cancel₀ _ (hJpos q hq).ne']
    · rw [indicator_of_notMem hq]
      change w q * G (ψ q) = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hq (hwU h), zero_mul]
  · refine contMDiff_of_tsupport fun q hq => ?_
    exact (hws.contMDiffOn.div₀ hJs fun q hq => (hJpos q hq).ne').contMDiffAt
      (hU.mem_nhds (hwU' hq))
  · rw [heψ q hq]
    exact div_mul_cancel₀ _ (hJpos q hq).ne'

/-- **(a′) over (CV), (JR), (R).** -/
theorem riemannianTransplantDensity'_of_children.{uF, uE', uN, uP}
    (hcv : RiemannianTransplantChangeOfVariablesStatement.{uF, uE', uN, uP})
    (hjr : RiemannianTransplantJacobianRegularityStatement.{uF, uE', uN, uP})
    (hr : RiemannianTransplantRegularityStatement.{uF, uE', uN, uP}) :
    RiemannianTransplantDensityStatement'.{uF, uE', uN, uP} :=
  riemannianTransplantDensity'_of_full (riemannianTransplantDensity_of_children hcv hjr hr)

/-- **(F1) over (CV), (JR), (R).** The explicit transplant of (a) satisfies the identity, and a
continuous transplant is unique (`isMeasureTransplant_unique`, the Riemannian volume charging
open sets). -/
theorem riemannianTransplantJacobianIdentity_of_children.{uF, uE', uN, uP}
    (hcv : RiemannianTransplantChangeOfVariablesStatement.{uF, uE', uN, uP})
    (hjr : RiemannianTransplantJacobianRegularityStatement.{uF, uE', uN, uP})
    (hr : RiemannianTransplantRegularityStatement.{uF, uE', uN, uP}) :
    RiemannianTransplantJacobianIdentityStatement.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ gN gP ψ U hU hs hi hd w hw hwc hwU e he q hq
  obtain ⟨e₀, he₀, -, -, hJ⟩ := riemannianTransplantDensity_of_children hcv hjr hr F E' N P gN
    gP ψ U hU hs hi hd w hw hwc hwU
  have _ := borelSpace_borelOf P
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, E')) (M := P) gP
  rw [isMeasureTransplant_unique he he₀]
  exact hJ q hq

/-! ## The children, proved -/

/-- (CV) holds. -/
theorem riemannianTransplantChangeOfVariables.{uF, uE', uN, uP} :
    RiemannianTransplantChangeOfVariablesStatement.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ gN gP ψ U hU hloc hi G hG
  exact riemannianTransplant_changeOfVariables gN gP hU hloc hi G hG

/-- (JR) holds. -/
theorem riemannianTransplantJacobianRegularity.{uF, uE', uN, uP} :
    RiemannianTransplantJacobianRegularityStatement.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ gN gP ψ U hU hloc hi
  exact riemannianTransplantJacobian_pos_contMDiffOn gN gP hU hloc hi

/-- (R) holds. -/
theorem riemannianTransplantRegularity.{uF, uE', uN, uP} :
    RiemannianTransplantRegularityStatement.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ m U w hU hm hi hloc hwc hwU
  exact ⟨fun hw => riemannianTransplant_continuous hU hm hi hloc hw hwc hwU,
    fun hw => riemannianTransplant_contMDiff hU hm hi hloc hw hwc hwU⟩

/-- **Child (a) holds**, with its Jacobian clause. -/
theorem riemannianTransplantDensity.{uF, uE', uN, uP} :
    RiemannianTransplantDensityStatement.{uF, uE', uN, uP} :=
  riemannianTransplantDensity_of_children riemannianTransplantChangeOfVariables
    riemannianTransplantJacobianRegularity riemannianTransplantRegularity

/-- **(a′) holds.** -/
theorem riemannianTransplantDensity'.{uF, uE', uN, uP} :
    RiemannianTransplantDensityStatement'.{uF, uE', uN, uP} :=
  riemannianTransplantDensity'_of_children riemannianTransplantChangeOfVariables
    riemannianTransplantJacobianRegularity riemannianTransplantRegularity

/-- **(F1) holds.** -/
theorem riemannianTransplantJacobianIdentity.{uF, uE', uN, uP} :
    RiemannianTransplantJacobianIdentityStatement.{uF, uE', uN, uP} :=
  riemannianTransplantJacobianIdentity_of_children riemannianTransplantChangeOfVariables
    riemannianTransplantJacobianRegularity riemannianTransplantRegularity

end RicciFlow.Bamler.Structure
