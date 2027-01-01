/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import DifferentialGeometry.Geometry.Metric.BundleHom
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion

/-! # The actual scalar H1 lift of gradient contraction -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine L2 contraction by d phi has a unique bounded scalar H1 lift. -/
def vectorH1GradientContractionContract (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : Prop :=
  ∃ B C : ℝ, ∃ hB : 0 ≤ B,
    ∃ hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B,
      0 ≤ C ∧
      (∀ x, let A := ((LeviCivita g).toFun (gradG g ⟨φ, hφ⟩) x).toLinearMap
        Real.sqrt ((MetricFiberData.hom (tangentMetricData g x).metric
          (tangentMetricData g x).metric).inner A A) ≤ C) ∧
      ∃! L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0,
        (scalarH1ToL2 g).comp L = (vectorL2GradientContraction g φ hφ B hB hb).comp
          (TensorH1ComplToTensorL2 g 1 0) ∧
        ‖L‖ ≤ Real.sqrt (2 * (B ^ 2 + C ^ 2))

private abbrev fieldEnergy (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :=
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U x).toLinearMap ((LeviCivita g).toFun U x).toLinearMap

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma hom_frame (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner A A =
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (A (smoothOrthoFrame g x i x)) (A (smoothOrthoFrame g x i x)) := by
  classical
  let b := smoothOrthoFrameBasis g x
  let gi : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis g x b gi := by
    intro i j
    have ho : ∀ k, g.inner x (b i) (b k) = if i = k then 1 else 0 := by
      intro k
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      simpa only [b, smoothOrthoFrameBasis_apply] using
        smoothOrthoFrame_orthonormal_at_center g x i k
    constructor <;> simpa [gi] using ho j
  change MetricFiberData.homFlatLinear (tangentMetricData g x).metric
    (tangentMetricData g x).metric A A = _
  rw [hom_inner_eq_basis g x b gi hinv]
  simp only [gi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b i = smoothOrthoFrame g x i x from smoothOrthoFrameBasis_apply g x i]
  rfl

omit [SigmaCompactSpace M] in
private lemma pairing_gradient_bound (g : SmoothRiemannianMetric I M)
    (V U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    g.inner x (gradFun g (fun y => g.inner y (V y) (U y)) x)
      (gradFun g (fun y => g.inner y (V y) (U y)) x) ≤
      2 * (fieldEnergy g V x * g.inner x (U x) (U x) +
        g.inner x (V x) (V x) * fieldEnergy g U x) := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  rw [inner_gradFun_self_eq_sum_sq g _ x b hb]
  have hd (i) := (LeviCivita_isMetricCompatible g).mvfderiv_inner
    (b i) V.mdifferentiableAt U.mdifferentiableAt
  simp_rw [hd]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => by
    have ha := DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.g_inner_cauchy_schwarz_sq
      g x ((LeviCivita g).toFun V x (b i)) (U x)
    have hb' := DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.g_inner_cauchy_schwarz_sq
      g x (V x) ((LeviCivita g).toFun U x (b i))
    have hs := sq_nonneg (g.inner x ((LeviCivita g).toFun V x (b i)) (U x) -
      g.inner x (V x) ((LeviCivita g).toFun U x (b i)))
    change (g.inner x ((LeviCivita g).toFun V x (b i)) (U x) +
      g.inner x (V x) ((LeviCivita g).toFun U x (b i))) ^ 2 ≤
      2 * (g.inner x ((LeviCivita g).toFun V x (b i))
        ((LeviCivita g).toFun V x (b i)) * g.inner x (U x) (U x) +
        g.inner x (V x) (V x) * g.inner x ((LeviCivita g).toFun U x (b i))
          ((LeviCivita g).toFun U x (b i)))
    nlinarith only [ha, hb', hs])
  convert hsum using 1
  simp only [fieldEnergy, hom_frame, b, smoothOrthoFrameBasis_apply,
    ContinuousLinearMap.coe_coe, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

private abbrev TangentHomBundle := TotalSpace (E →L[ℝ] E)
  (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_homPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {A B : ∀ z, TangentSpace I (b z) →L[ℝ] TangentSpace I (b z)}
    (hA : Continuous (fun z => (⟨b z, A z⟩ : TangentHomBundle (I := I) (M := M))))
    (hB : Continuous (fun z => (⟨b z, B z⟩ : TangentHomBundle (I := I) (M := M)))) :
    Continuous (fun z => (MetricFiberData.hom (tangentMetricData g (b z)).metric
      (tangentMetricData g (b z)).metric).inner (A z).toLinearMap (B z).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let G := Bundle.homContMDiffRiemannianMetric (IB := I) (n := ∞)
    (FU := E) (FV := E) (TangentSpace I : M → Type _) (TangentSpace I : M → Type _)
  have hm := G.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂ (𝕜 := ℝ)
    (F₁ := E →L[ℝ] E) (F₂ := E →L[ℝ] E) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₃ := Bundle.Trivial M ℝ) (b := b) hm hA hB
  have h := continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)
  apply h.congr
  intro z
  change G.inner (b z) (A z) (B z) = _
  change G.toRiemannianMetric.inner (b z) (A z) (B z) = _
  rw [Bundle.homContMDiffRiemannianMetric_toRiemannianMetric,
    Bundle.homRiemannianMetric_eq_metricFiberData]
  exact MetricFiberData.hom_inner_congr
    (tangentMetricData g (b z)).metric (tangentMetricData g (b z)).metric
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (A z).toLinearMap (B z).toLinearMap

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fieldEnergy_continuous (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Continuous (fieldEnergy g U) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g).contMDiff.contMDiff
    (show ContMDiffOn I (I.prod 𝓘(ℝ, E)) (∞ + 1)
      (fun x => (⟨x, U x⟩ : TangentBundle I M)) Set.univ from by
        simpa using U.contMDiff.contMDiffOn)
  rw [contMDiffOn_univ] at h
  exact continuous_homPairing g continuous_id h.continuous h.continuous

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fieldEnergy_zero_off (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hx : x ∉ tsupport (U : ∀ x, TangentSpace I x)) : fieldEnergy g U x = 0 := by
  have hn : (tsupport (U : ∀ x, TangentSpace I x))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hx
  have he : ∀ᶠ y in 𝓝 x, U y = (0 : TangentSpace I y) := by
    filter_upwards [hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    U.mdifferentiableAt
    (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt Filter.univ_mem he
  have hz := hc.trans ((LeviCivita g).isCovariantDerivativeOnUniv.zero (by trivial))
  simp only [fieldEnergy, hz]
  change (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).flat 0 0 = 0
  rw [map_zero]

omit [SigmaCompactSpace M] in
private lemma exists_gradient_derivative_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Real.sqrt (fieldEnergy g (gradG g ⟨φ, hφ⟩) x) ≤ C := by
  let V := gradG g ⟨φ, hφ⟩
  have hs := hasCompactSupport_grad_g g ⟨φ, hφ⟩ hc
  have he : HasCompactSupport (fieldEnergy g V) := by
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro x hx
    by_contra hn
    exact hx (fieldEnergy_zero_off g V hn)
  have hsqrt : HasCompactSupport (fun x => Real.sqrt (fieldEnergy g V x)) := by
    apply he.mono
    intro x hx hz
    apply hx
    change Real.sqrt (fieldEnergy g V x) = 0
    rw [hz, Real.sqrt_zero]
  obtain ⟨C, hC⟩ := hsqrt.exists_bound_of_continuous (fieldEnergy_continuous g V).sqrt
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h.trans (le_max_left _ _)

private lemma core_gradient_integrable (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    Integrable (fun x => g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x))
      (riemannianVolumeMeasure I M g) := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth _
  let Z := gradG g ⟨f, hf⟩
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor)
  intro x hx
  by_contra hxnot
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change g.inner x (gradFun g f x) (gradFun g f x) = 0
  simp only [hz, map_zero]

omit [I.Boundaryless] in
private lemma core_scalar_sq_integrable (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    Integrable (fun x => (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2)
      (riemannianVolumeMeasure I M g) :=
  (memLp_two_iff_integrable_sq
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).aestronglyMeasurable).mp
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2)

private lemma core_norm_sq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖S‖ ^ 2 = (∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2
      ∂riemannianVolumeMeasure I M g) +
    ∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  simp only [pow_two]

private lemma vector_core_norm (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖(⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 =
      (∫ x, g.inner x (U.val x) (U.val x) ∂riemannianVolumeMeasure I M g) +
        ∫ x, fieldEnergy g U.val x ∂riemannianVolumeMeasure I M g := by
  have he := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe,
    real_inner_self_eq_norm_sq, vectorCoreToTensorH1, compactTangentTensorEquiv_apply,
    fieldEnergy, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk] using he

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma pairing_support (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (U : Core (I := I) (M := M)) :
    HasCompactSupport (fun x => g.inner x (V x) (U.val x)) := by
  apply (compactlySupportedSmoothTangentSections_support U).mono
  intro x hx hz
  apply hx
  change g.inner x (V x) (U.val x) = 0
  exact (congrArg (g.inner x (V x))
    (show U.val x = (0 : TangentSpace I x) from hz)).trans (map_zero _)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma scalar_core_ext (g : SmoothRiemannianMetric I M)
    {S T : SmoothCcTensorH1 g 0 0}
    (h : TensorRSField.scalar0 S.toCcTensor.toSection =
      TensorRSField.scalar0 T.toCcTensor.toSection) : S = T := by
  rw [SmoothCcTensorH1.eq_ofScalar_scalar0 g S, SmoothCcTensorH1.eq_ofScalar_scalar0 g T]
  congr 2

private def pairingCore (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Core (I := I) (M := M) →ₗ[ℝ] SmoothCcTensorH1 g 0 0 where
  toFun U := ⟨SmoothCcTensor.ofScalar g (fun x => g.inner x (V x) (U.val x))
    (contMDiff_g_inner_of_smooth_sections g V U.val) (pairing_support g V U)⟩
  map_add' U W := by
    apply scalar_core_ext g
    simp only [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensorH1.toCcTensor_add,
      SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
    ext x
    exact map_add _ _ _
  map_smul' r U := by
    apply scalar_core_ext g
    simp only [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensorH1.toCcTensor_smul,
      SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul, RingHom.id_apply]
    ext x
    exact map_smul _ _ _

private lemma pairing_core_bound (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (B C : ℝ)
    (hb : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2)
    (hc : ∀ x, fieldEnergy g V x ≤ C ^ 2) (U : Core (I := I) (M := M)) :
    ‖pairingCore g V U‖ ^ 2 ≤
      2 * (B ^ 2 + C ^ 2) * ‖(⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let m : M → ℝ := fun x => g.inner x (U.val x) (U.val x)
  let e : M → ℝ := fieldEnergy g U.val
  have hm : Integrable m μ := integrable_vectorCore_mass g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  have he : Integrable e μ := integrable_vectorCore_covariant g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  have hpt (x : M) : (g.inner x (V x) (U.val x)) ^ 2 +
      g.inner x (gradFun g (fun y => g.inner y (V y) (U.val y)) x)
        (gradFun g (fun y => g.inner y (V y) (U.val y)) x) ≤
      2 * (B ^ 2 + C ^ 2) * (m x + e x) := by
    have hm0 : 0 ≤ m x := (tangentMetricData g x).metric.inner_nonneg _
    have he0 : 0 ≤ e x := (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner_nonneg _
    have hv := (DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.g_inner_cauchy_schwarz_sq
      g x (V x) (U.val x)).trans (mul_le_mul_of_nonneg_right (hb x) hm0)
    have hd := pairing_gradient_bound g V U.val x
    have ht1 := mul_le_mul_of_nonneg_right (hc x) hm0
    have ht2 := mul_le_mul_of_nonneg_right (hb x) he0
    change _ ≤ B ^ 2 * m x at hv
    change _ ≤ 2 * (fieldEnergy g V x * m x + g.inner x (V x) (V x) * e x) at hd
    nlinarith only [hv, hd, ht1, ht2, mul_nonneg (sq_nonneg B) hm0,
      mul_nonneg (sq_nonneg C) he0]
  have hi := integral_mono
    ((core_scalar_sq_integrable g (pairingCore g V U)).add
      (core_gradient_integrable g (pairingCore g V U)))
    ((hm.add he).const_mul (2 * (B ^ 2 + C ^ 2))) (by
      intro x
      simpa only [pairingCore, LinearMap.coe_mk, AddHom.coe_mk,
        SmoothCcTensor.scalar0_ofScalar, Pi.add_apply] using hpt x)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hm he,
    integral_add (core_scalar_sq_integrable g _) (core_gradient_integrable g _)] at hi
  rw [core_norm_sq, vector_core_norm]
  exact hi

private def contractionCoreLinear (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    SmoothCcTensorH1 g 1 0 →ₗ[ℝ] SmoothCcTensorH1 g 0 0 where
  toFun S := pairingCore g (gradG g ⟨φ, hφ⟩) ((compactTangentTensorEquiv g).symm S.toCcTensor)
  map_add' S T := by simp only [SmoothCcTensorH1.toCcTensor_add, map_add]
  map_smul' r S := by
    simp only [SmoothCcTensorH1.toCcTensor_smul, map_smul, RingHom.id_apply]

private def contractionCoreContinuous (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B C : ℝ)
    (hb : ∀ x, g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2)
    (hc : ∀ x, fieldEnergy g (gradG g ⟨φ, hφ⟩) x ≤ C ^ 2) :
    SmoothCcTensorH1 g 1 0 →L[ℝ] TensorH1Compl g 0 0 :=
  ((smoothToTensorH1Compl g 0 0).toLinearMap.comp (contractionCoreLinear g φ hφ)).mkContinuous
    (Real.sqrt (2 * (B ^ 2 + C ^ 2))) (by
      intro S
      obtain ⟨U, hU⟩ := (compactTangentTensorEquiv g).surjective S.toCcTensor
      have hS : S = ⟨compactTangentTensorEquiv g U⟩ := SmoothCcTensorH1.ext hU.symm
      subst S
      change ‖smoothToTensorH1Compl g 0 0
        (pairingCore g (gradG g ⟨φ, hφ⟩) ((compactTangentTensorEquiv g).symm _))‖ ≤ _
      rw [LinearEquiv.symm_apply_apply, smoothToTensorH1Compl_apply,
        UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact pairing_core_bound g (gradG g ⟨φ, hφ⟩) B C hb hc U)

private lemma exists_contraction_lift (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B C : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, fieldEnergy g (gradG g ⟨φ, hφ⟩) x ≤ C ^ 2) :
    ∃! L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0,
      (scalarH1ToL2 g).comp L = (vectorL2GradientContraction g φ hφ B hB hb).comp
        (TensorH1ComplToTensorL2 g 1 0) ∧ ‖L‖ ≤ Real.sqrt (2 * (B ^ 2 + C ^ 2)) := by
  have hb2 (x) : g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hB).mpr (hb x)
    rwa [Real.sq_sqrt (metric_inner_self_nonneg g x _)] at h
  let F := contractionCoreContinuous g φ hφ B C hb2 hc
  let L := F.fromCompletion
  have hcore (S : SmoothCcTensorH1 g 1 0) :
      L (smoothToTensorH1Compl g 1 0 S) =
        smoothToTensorH1Compl g 0 0 (contractionCoreLinear g φ hφ S) :=
    ContinuousLinearMap.fromCompletion_apply_coe F S
  have hscalar : (scalarH1ToL2 g).comp L =
      (vectorL2GradientContraction g φ hφ B hB hb).comp (TensorH1ComplToTensorL2 g 1 0) := by
    apply ContinuousLinearMap.ext
    apply congrFun ((denseRange_compactTangentTensorH1 g).equalizer
      ((scalarH1ToL2 g).comp L).continuous
      ((vectorL2GradientContraction g φ hφ B hB hb).comp
        (TensorH1ComplToTensorL2 g 1 0)).continuous ?_)
    funext U
    change scalarH1ToL2 g (L (smoothToTensorH1Compl g 1 0
      ⟨compactTangentTensorEquiv g U⟩)) = vectorL2GradientContraction g φ hφ B hB hb
        (TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0
          ⟨compactTangentTensorEquiv g U⟩))
    rw [hcore, scalarH1ToL2_smoothToTensorH1Compl,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, vectorL2GradientContraction_core]
    apply Lp.ext
    filter_upwards [(SmoothCcTensor.memLp_scalar0 g
      (contractionCoreLinear g φ hφ ⟨compactTangentTensorEquiv g U⟩).toCcTensor 2).coeFn_toLp,
      (memLp_compactTangent_contraction g φ hφ U).coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp only [contractionCoreLinear, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.symm_apply_apply, pairingCore, SmoothCcTensor.scalar0_ofScalar]
    rfl
  have hFnorm : ‖F‖ ≤ Real.sqrt (2 * (B ^ 2 + C ^ 2)) :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hLnorm : ‖L‖ ≤ Real.sqrt (2 * (B ^ 2 + C ^ 2)) := by
    apply L.opNorm_le_bound (Real.sqrt_nonneg _)
    intro a
    refine UniformSpace.Completion.induction_on a
      (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro S
    change ‖L (S : TensorH1Compl g 1 0)‖ ≤ _
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact (F.le_opNorm S).trans (mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _))
  refine ⟨L, ⟨hscalar, hLnorm⟩, ?_⟩
  intro T hT
  ext a
  apply scalarH1ToL2_injective g
  exact congrArg (fun R : TensorH1Compl g 1 0 →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M g) => R a) (hT.1.trans hscalar.symm)

/-- Compact smooth scalar functions give the actual, uniquely determined bounded H1 contraction. -/
theorem exists_vectorH1GradientContraction_of_compactSupport
    (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    vectorH1GradientContractionContract g φ hφ := by
  obtain ⟨_, B, _, hB, _, hb⟩ := exists_scalarH1Mul_bounds_of_compactSupport g φ hφ hc
  obtain ⟨C, hC, hCbound⟩ := exists_gradient_derivative_bound g φ hφ hc
  refine ⟨B, C, hB, hb, hC, hCbound, ?_⟩
  apply exists_contraction_lift g φ hφ B C hB hb
  intro x
  have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hC).mpr (hCbound x)
  rwa [Real.sq_sqrt ((MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner_nonneg _)] at h

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
