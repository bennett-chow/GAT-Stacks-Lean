import IndexTheory.Index.WeightedFirstOrderDistribution
import IndexTheory.Index.HermitianSectionChartAE
import IndexTheory.Index.SpinorWeakChartIntegrability4

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Bundle
open scoped Manifold ContDiff Topology ENNReal
namespace IndexTheory.Index.ChartWeightedDistribution
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification
section Generic
variable {E V W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype κ]
/-- Actual first-order locality, including the fallback-zero derivative convention. -/
theorem firstOrder_eq_zero_of_notMem_tsupport
    (a : κ → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : κ → E)
    {ψ : E → V} {x : E} (hx : x ∉ tsupport ψ) : firstOrder a b v ψ x = 0 := by
  simp only [firstOrder, fderiv_of_notMem_tsupport ℝ hx,
    image_eq_zero_of_notMem_tsupport hx, zero_apply, map_zero, Finset.sum_const_zero, add_zero]
end Generic

section MeasureTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
/-- The exact pinned model Haar normalization transports whole complex integrals. -/
theorem integral_comp_toEuclidean (f : EuStd → ℂ) :
    (∫ z, f (toEuclidean z) ∂modelHaar (E := E)) = ∫ y, f y := by
  have he : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
    ⟨toEuclidean.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  exact he.integral_comp toEuclidean.toHomeomorph.measurableEmbedding f

/-- Integrability, not only the total integral, transports through the same map. -/
theorem integrable_comp_toEuclidean_iff (f : EuStd → ℂ) :
    Integrable (fun z => f (toEuclidean z)) (modelHaar (E := E)) ↔ Integrable f volume := by
  have he : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
    ⟨toEuclidean.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  exact he.integrable_comp_emb toEuclidean.toHomeomorph.measurableEmbedding
end MeasureTransport
end IndexTheory.Index.ChartWeightedDistribution

namespace IndexTheory.Index.Spin4.ChartWeightedDistribution4
open Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2 HermitianSectionChartAE
open WeakChartTranspose4 WeakChartIntegrability4 WeakDirac4 ChartCoefficients4
open FirstOrderGraphMollification ChartWeightedDistribution
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual density in the existing EuStd coordinates. -/
def chartWeight (a : M) (y : EuStd) : ℝ := chartDensity g a (chartInverse (I := I) a y)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- Supported EuStd tests pull back into exactly the original base and bundle charts. -/
theorem test_support_comp_toEuclidean (a b : M) {F : Type*} [Zero F]
    {ψ : EuStd → F} (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b) :
    tsupport (ψ ∘ toEuclidean) ⊆ (extChartAt I a).target ∧
    (extChartAt I a).symm '' tsupport (ψ ∘ toEuclidean) ⊆ C.baseSet (C.indexAt b) := by
  have he : tsupport (ψ ∘ toEuclidean) = toEuclidean ⁻¹' tsupport ψ :=
    tsupport_comp_eq_preimage ψ toEuclidean.toHomeomorph
  constructor
  · intro z hz
    rw [he] at hz
    have h := (mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs hz)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.1
  · rintro x ⟨z,hz,rfl⟩
    rw [he] at hz
    have h := (mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs hz)
    simpa only [chartInverse, ContinuousLinearEquiv.symm_apply_apply] using h.2

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The genuine coordinate expansion holds everywhere for a supported test;
outside its support both classical expressions vanish. -/
theorem negativeChartExpression_supported_eq (a b : M) (ψ : EuStd → negativeSpinors)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b) (z : E4) :
    negativeChartExpression A g q a b (ψ ∘ toEuclidean) z =
      firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ (toEuclidean z) := by
  by_cases hz : toEuclidean z ∈ tsupport ψ
  · simpa only [ContinuousLinearEquiv.symm_apply_apply, firstOrder] using
      negativeChartExpression_eq_coefficients A g q a b ψ (hs hz)
  · have hzc : z ∉ tsupport (ψ ∘ toEuclidean) := by
      have he : tsupport (ψ ∘ toEuclidean) = toEuclidean ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ toEuclidean.toHomeomorph
      rw [he]
      exact hz
    rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ hz]
    unfold negativeChartExpression
    simp only [fderiv_of_notMem_tsupport ℝ hzc,
      image_eq_zero_of_notMem_tsupport hzc, map_zero, add_zero]
    apply Finset.sum_eq_zero
    intro r _
    change chiralSymbolMinus (EuclideanSpace.single r 1) (0 : negativeSpinors) = 0
    exact map_zero _

/-- Original positive maximal-transpose data give the literal whole EuStd
weighted test equation, with the original raw inverse-chart coordinates. -/
theorem plusTransposeGraph_euclidean_raw_test (a b : M) (ψ : EuStd → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    {u : PositiveL2Space C g} {f : NegativeL2Space C g}
    (huf : (u,f) ∈ plusTransposeGraph A g q hmatch R) :
    (∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))) =
    ∫ y, (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y)) := by
  have hsup := test_support_comp_toEuclidean (C := C) a b hs
  have he := plusTransposeGraph_weighted_chartEquation A g q hmatch R a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hc.comp_homeomorph toEuclidean.toHomeomorph)
    hsup.1 hsup.2 huf
  let L : EuStd → ℂ := fun y => (chartWeight g a y : ℂ) * inner ℂ
    (firstOrder (negativePrincipalCoefficient (C := C) g q a b)
      (negativeZerothCoefficient A g q a b) dirs ψ y)
    (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))
  let T : EuStd → ℂ := fun y => (chartWeight g a y : ℂ) * inner ℂ (ψ y)
    (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y))
  have hn {z : E4} (hz : z ∉ (extChartAt I a).target) : toEuclidean z ∉ tsupport ψ := by
    intro h
    have ht := ((mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs h)).1
    exact hz (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht)
  have hL : (∫ z in (extChartAt I a).target, L (toEuclidean z) ∂modelHaar (E := E4)) = ∫ y, L y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_comp_toEuclidean]
    intro z hz
    simp only [L, firstOrder_eq_zero_of_notMem_tsupport _ _ _ (hn hz), inner_zero_left, mul_zero]
  have hT : (∫ z in (extChartAt I a).target, T (toEuclidean z) ∂modelHaar (E := E4)) = ∫ y, T y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_comp_toEuclidean]
    intro z hz
    simp only [T, image_eq_zero_of_notMem_tsupport (hn hz), inner_zero_left, mul_zero]
  change (∫ y, L y) = ∫ y, T y
  rw [← hL, ← hT]
  convert he using 1
  · apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
    intro z _
    dsimp only [L,chartWeight,chartInverse]
    rw [ContinuousLinearEquiv.symm_apply_apply, negativeChartExpression_supported_eq A g q a b ψ hs]
  · apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
    intro z _
    dsimp only [T,chartWeight,chartInverse,Function.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The same literal weighted equation holds for the existing completed chartL2
classes. A genuine smooth cutoff is one on the test support; no representative
of an original global section is introduced. -/
theorem plusTransposeGraph_euclidean_chartL2_test
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (ψ : EuStd → negativeSpinors) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ tsupport ψ, η (chartInverse (I := I) a y) = 1)
    {u : PositiveL2Space C g} {f : NegativeL2Space C g}
    (huf : (u,f) ∈ plusTransposeGraph A g q hmatch R) :
    (∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ y)
      (chartL2 I g a b hη hηa hηb u y)) =
    ∫ y, (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (chartL2 I g a b hη hηa hηb f y) := by
  have hu := chartL2_ae I g a b hη hηa hηb u
  have hf := chartL2_ae I g a b hη hηa hηb f
  have ht (y : EuStd) (hy : y ∈ tsupport ψ) : y ∈ chartTargetEuclid (I := I) a := by
    have hz := ((mem_chartCoefficientDomain (C := C) a b y).mp (hs hy)).1
    exact ⟨toEuclidean.symm y,hz,toEuclidean.apply_symm_apply y⟩
  calc
    _ = ∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y)) := by
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hy, pushed_apply_of_mem I a _ (ht y hys)]
        change _ * inner ℂ _ (η (chartInverse (I := I) a y) • _) = _
        rw [hone y hys, one_smul]
        rfl
      · rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ hys]
        simp only [inner_zero_left]
    _ = _ := plusTransposeGraph_euclidean_raw_test A g q hmatch R a b ψ hψ hc hs huf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hy, pushed_apply_of_mem I a _ (ht y hys)]
        change _ = _ * inner ℂ _ (η (chartInverse (I := I) a y) • _)
        rw [hone y hys, one_smul]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport hys]
        simp only [inner_zero_left]

include hmatch R in
/-- Both whole Euclidean raw pairings are genuinely integrable for every
original completed pair, independently of membership in a weak graph. -/
theorem integrable_plus_euclidean_raw_pairings (a b : M) (ψ : EuStd → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    Integrable (fun y => (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))) volume ∧
    Integrable (fun y => (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y))) volume := by
  have hsup := test_support_comp_toEuclidean (C := C) a b hs
  have hi := integrable_plus_chart_pairings A g q hmatch R a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hc.comp_homeomorph toEuclidean.toHomeomorph)
    hsup.1 hsup.2 u f
  have hn {z : E4} (hz : z ∉ (extChartAt I a).target) : toEuclidean z ∉ tsupport ψ := by
    intro h
    have ht := ((mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs h)).1
    exact hz (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht)
  constructor
  · apply (integrable_comp_toEuclidean_iff _).mp
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (extChartAt I a).target)
    · apply hi.1.congr_fun (hs := measurableSet_extChartAt_target a)
      intro z _
      dsimp only [chartWeight,chartInverse]
      rw [ContinuousLinearEquiv.symm_apply_apply, negativeChartExpression_supported_eq A g q a b ψ hs]
    · intro z hz
      rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ (hn hz)]
      simp only [inner_zero_left,mul_zero]
  · apply (integrable_comp_toEuclidean_iff _).mp
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (extChartAt I a).target)
    · apply hi.2.congr_fun (hs := measurableSet_extChartAt_target a)
      intro z _
      dsimp only [chartWeight,chartInverse,Function.comp_apply]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (hn hz)]
      simp only [inner_zero_left,mul_zero]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Multiplying the actual chart density by a genuine supported smooth cutoff
extends smoothly across the chart boundary. -/
theorem contMDiff_density_mul_cutoff (a : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η) (hηa : tsupport η ⊆ (chartAt H a).source) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => chartDensity g a x * η x) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxs : x ∈ (chartAt H a).source := hηa ((tsupport_mul_subset_right (f := chartDensity g a) (g := η)) hx)
  have hd := (chartDensity_contMDiffOn g a).contMDiffAt
    ((chartAt H a).open_source.mem_nhds hxs)
  exact hd.mul hη.contMDiffAt

set_option backward.isDefEq.respectTransparency false in
/-- The actual density-weighted completed positive chart coordinates lie in
ordinary Euclidean L2. The density bound is derived via the genuine compact cutoff. -/
theorem memLp_chartWeight_positive_chartL2 (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (u : PositiveL2Space C g) :
    MemLp (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y) 2 volume := by
  let θ : M → ℝ := fun x => chartDensity g a x * η x
  have hθ : Continuous θ := (contMDiff_density_mul_cutoff g a hη hηa).continuous
  have hθa : tsupport θ ⊆ (chartAt H a).source := (tsupport_mul_subset_right (f := chartDensity g a) (g := η)).trans hηa
  have hm := cutoffPushed_memLp I g a hθ hθa
    (localL2 I (riemannianVolumeMeasure I M g) b u)
  apply (memLp_congr_ae ?_).mpr hm
  filter_upwards [chartL2_ae I g a b hη hηa hηb u] with y hy
  rw [hy]
  by_cases hyt : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hyt, pushed_apply_of_mem I a _ hyt]
    change chartDensity g a (chartInverse (I := I) a y) •
      (η (chartInverse (I := I) a y) • _) =
      (chartDensity g a (chartInverse (I := I) a y) * η (chartInverse (I := I) a y)) • _
    exact smul_smul _ _ _
  · rw [pushed_apply_of_notMem I a _ hyt, pushed_apply_of_notMem I a _ hyt, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The same density multiplication preserves the original negative chart L2 carrier. -/
theorem memLp_chartWeight_negative_chartL2 (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (u : NegativeL2Space C g) :
    MemLp (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y) 2 volume := by
  let θ : M → ℝ := fun x => chartDensity g a x * η x
  have hθ : Continuous θ := (contMDiff_density_mul_cutoff g a hη hηa).continuous
  have hθa : tsupport θ ⊆ (chartAt H a).source := (tsupport_mul_subset_right (f := chartDensity g a) (g := η)).trans hηa
  have hm := cutoffPushed_memLp I g a hθ hθa
    (localL2 I (riemannianVolumeMeasure I M g) b u)
  apply (memLp_congr_ae ?_).mpr hm
  filter_upwards [chartL2_ae I g a b hη hηa hηb u] with y hy
  rw [hy]
  by_cases hyt : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hyt, pushed_apply_of_mem I a _ hyt]
    change chartDensity g a (chartInverse (I := I) a y) •
      (η (chartInverse (I := I) a y) • _) =
      (chartDensity g a (chartInverse (I := I) a y) * η (chartInverse (I := I) a y)) • _
    exact smul_smul _ _ _
  · rw [pushed_apply_of_notMem I a _ hyt, pushed_apply_of_notMem I a _ hyt, smul_zero]

private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual original weak-graph data yield the canonical local vector equation.
The supplied global coefficients agree with the genuine chart coefficients on
Ω; all weighted L2 hypotheses and the complex test equation are proved here. -/
theorem plusTransposeGraph_weighted_weakEquationOn
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (extB : EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = negativePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y = negativeZerothCoefficient A g q a b y)
    {u : PositiveL2Space C g} {f : NegativeL2Space C g}
    (huf : (u,f) ∈ plusTransposeGraph A g q hmatch R) :
    WeightedFirstOrderDistribution.WeakEquationOn volume Ω
      (WeightedFirstOrderDistribution.transposePrincipal extA)
      (WeightedFirstOrderDistribution.transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y)
      (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb f y) := by
  apply WeightedFirstOrderDistribution.weakEquationOn_of_complex_weighted_tests volume Ω
    hA hB dirs (chartWeight g a)
    (chartL2 I g a b hη hηa hηb u) (chartL2 I g a b hη hηa hηb f)
    (memLp_chartWeight_positive_chartL2 g a b hη hηa hηb u)
    (memLp_chartWeight_negative_chartL2 g a b hη hηa hηb f)
  intro ψ hψ hc hs
  have he := plusTransposeGraph_euclidean_chartL2_test A g q hmatch R a b hη hηa hηb
    ψ hψ hc (hs.trans hΩ) (fun y hy => hone y (hs hy)) huf
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport ψ
  · have heop : firstOrder extA extB dirs ψ y =
        firstOrder (negativePrincipalCoefficient (C := C) g q a b)
          (negativeZerothCoefficient A g q a b) dirs ψ y := by
      simp only [firstOrder, heA _ y (hs hy), heB y (hs hy)]
    rw [heop]
  · have hz₁ := firstOrder_eq_zero_of_notMem_tsupport extA extB dirs hy
    have hz₂ := firstOrder_eq_zero_of_notMem_tsupport
      (negativePrincipalCoefficient (C := C) g q a b)
      (negativeZerothCoefficient A g q a b) dirs hy
    rw [hz₁,hz₂]
omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Reverse-chirality counterpart on the same actual carriers and volume. -/
theorem positiveChartExpression_supported_eq (a b : M) (ψ : EuStd → positiveSpinors)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b) (z : E4) :
    positiveChartExpression A g q a b (ψ ∘ toEuclidean) z =
      firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ (toEuclidean z) := by
  by_cases hz : toEuclidean z ∈ tsupport ψ
  · simpa only [ContinuousLinearEquiv.symm_apply_apply, firstOrder] using
      positiveChartExpression_eq_coefficients A g q a b ψ (hs hz)
  · have hzc : z ∉ tsupport (ψ ∘ toEuclidean) := by
      have he : tsupport (ψ ∘ toEuclidean) = toEuclidean ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ toEuclidean.toHomeomorph
      rw [he]
      exact hz
    rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ hz]
    unfold positiveChartExpression
    simp only [fderiv_of_notMem_tsupport ℝ hzc,
      image_eq_zero_of_notMem_tsupport hzc, map_zero, add_zero]
    apply Finset.sum_eq_zero
    intro r _
    change chiralSymbolPlus (EuclideanSpace.single r 1) (0 : positiveSpinors) = 0
    exact map_zero _



/-- Reverse-chirality counterpart on the same actual carriers and volume. -/
theorem minusTransposeGraph_euclidean_raw_test (a b : M) (ψ : EuStd → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    {u : NegativeL2Space C g} {f : PositiveL2Space C g}
    (huf : (u,f) ∈ minusTransposeGraph A g q hmatch R) :
    (∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))) =
    ∫ y, (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y)) := by
  have hsup := test_support_comp_toEuclidean (C := C) a b hs
  have he := minusTransposeGraph_weighted_chartEquation A g q hmatch R a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hc.comp_homeomorph toEuclidean.toHomeomorph)
    hsup.1 hsup.2 huf
  let L : EuStd → ℂ := fun y => (chartWeight g a y : ℂ) * inner ℂ
    (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
      (positiveZerothCoefficient A g q a b) dirs ψ y)
    (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))
  let T : EuStd → ℂ := fun y => (chartWeight g a y : ℂ) * inner ℂ (ψ y)
    (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y))
  have hn {z : E4} (hz : z ∉ (extChartAt I a).target) : toEuclidean z ∉ tsupport ψ := by
    intro h
    have ht := ((mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs h)).1
    exact hz (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht)
  have hL : (∫ z in (extChartAt I a).target, L (toEuclidean z) ∂modelHaar (E := E4)) = ∫ y, L y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_comp_toEuclidean]
    intro z hz
    simp only [L, firstOrder_eq_zero_of_notMem_tsupport _ _ _ (hn hz), inner_zero_left, mul_zero]
  have hT : (∫ z in (extChartAt I a).target, T (toEuclidean z) ∂modelHaar (E := E4)) = ∫ y, T y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_comp_toEuclidean]
    intro z hz
    simp only [T, image_eq_zero_of_notMem_tsupport (hn hz), inner_zero_left, mul_zero]
  change (∫ y, L y) = ∫ y, T y
  rw [← hL, ← hT]
  convert he using 1
  · apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
    intro z _
    dsimp only [L,chartWeight,chartInverse]
    rw [ContinuousLinearEquiv.symm_apply_apply, positiveChartExpression_supported_eq A g q a b ψ hs]
  · apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
    intro z _
    dsimp only [T,chartWeight,chartInverse,Function.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]



set_option backward.isDefEq.respectTransparency false in
/-- Reverse-chirality counterpart on the same actual carriers and volume. -/
theorem minusTransposeGraph_euclidean_chartL2_test
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (ψ : EuStd → positiveSpinors) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ tsupport ψ, η (chartInverse (I := I) a y) = 1)
    {u : NegativeL2Space C g} {f : PositiveL2Space C g}
    (huf : (u,f) ∈ minusTransposeGraph A g q hmatch R) :
    (∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ y)
      (chartL2 I g a b hη hηa hηb u y)) =
    ∫ y, (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (chartL2 I g a b hη hηa hηb f y) := by
  have hu := chartL2_ae I g a b hη hηa hηb u
  have hf := chartL2_ae I g a b hη hηa hηb f
  have ht (y : EuStd) (hy : y ∈ tsupport ψ) : y ∈ chartTargetEuclid (I := I) a := by
    have hz := ((mem_chartCoefficientDomain (C := C) a b y).mp (hs hy)).1
    exact ⟨toEuclidean.symm y,hz,toEuclidean.apply_symm_apply y⟩
  calc
    _ = ∫ y, (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y)) := by
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hy, pushed_apply_of_mem I a _ (ht y hys)]
        change _ * inner ℂ _ (η (chartInverse (I := I) a y) • _) = _
        rw [hone y hys, one_smul]
        rfl
      · rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ hys]
        simp only [inner_zero_left]
    _ = _ := minusTransposeGraph_euclidean_raw_test A g q hmatch R a b ψ hψ hc hs huf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hy, pushed_apply_of_mem I a _ (ht y hys)]
        change _ = _ * inner ℂ _ (η (chartInverse (I := I) a y) • _)
        rw [hone y hys, one_smul]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport hys]
        simp only [inner_zero_left]



include hmatch R in
/-- Reverse-chirality counterpart on the same actual carriers and volume. -/
theorem integrable_minus_euclidean_raw_pairings (a b : M) (ψ : EuStd → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartCoefficientDomain (C := C) a b)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    Integrable (fun y => (chartWeight g a y : ℂ) * inner ℂ
      (firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y))) volume ∧
    Integrable (fun y => (chartWeight g a y : ℂ) * inner ℂ (ψ y)
      (localL2 I (riemannianVolumeMeasure I M g) b f (chartInverse (I := I) a y))) volume := by
  have hsup := test_support_comp_toEuclidean (C := C) a b hs
  have hi := integrable_minus_chart_pairings A g q hmatch R a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hc.comp_homeomorph toEuclidean.toHomeomorph)
    hsup.1 hsup.2 u f
  have hn {z : E4} (hz : z ∉ (extChartAt I a).target) : toEuclidean z ∉ tsupport ψ := by
    intro h
    have ht := ((mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp (hs h)).1
    exact hz (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht)
  constructor
  · apply (integrable_comp_toEuclidean_iff _).mp
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (extChartAt I a).target)
    · apply hi.1.congr_fun (hs := measurableSet_extChartAt_target a)
      intro z _
      dsimp only [chartWeight,chartInverse]
      rw [ContinuousLinearEquiv.symm_apply_apply, positiveChartExpression_supported_eq A g q a b ψ hs]
    · intro z hz
      rw [firstOrder_eq_zero_of_notMem_tsupport _ _ _ (hn hz)]
      simp only [inner_zero_left,mul_zero]
  · apply (integrable_comp_toEuclidean_iff _).mp
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (extChartAt I a).target)
    · apply hi.2.congr_fun (hs := measurableSet_extChartAt_target a)
      intro z _
      dsimp only [chartWeight,chartInverse,Function.comp_apply]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (hn hz)]
      simp only [inner_zero_left,mul_zero]



set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reverse-chirality counterpart on the same actual carriers and volume. -/
theorem minusTransposeGraph_weighted_weakEquationOn
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (extB : EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = positivePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y = positiveZerothCoefficient A g q a b y)
    {u : NegativeL2Space C g} {f : PositiveL2Space C g}
    (huf : (u,f) ∈ minusTransposeGraph A g q hmatch R) :
    WeightedFirstOrderDistribution.WeakEquationOn volume Ω
      (WeightedFirstOrderDistribution.transposePrincipal extA)
      (WeightedFirstOrderDistribution.transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb u y)
      (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb f y) := by
  apply WeightedFirstOrderDistribution.weakEquationOn_of_complex_weighted_tests volume Ω
    hA hB dirs (chartWeight g a)
    (chartL2 I g a b hη hηa hηb u) (chartL2 I g a b hη hηa hηb f)
    (memLp_chartWeight_negative_chartL2 g a b hη hηa hηb u)
    (memLp_chartWeight_positive_chartL2 g a b hη hηa hηb f)
  intro ψ hψ hc hs
  have he := minusTransposeGraph_euclidean_chartL2_test A g q hmatch R a b hη hηa hηb
    ψ hψ hc (hs.trans hΩ) (fun y hy => hone y (hs hy)) huf
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport ψ
  · have heop : firstOrder extA extB dirs ψ y =
        firstOrder (positivePrincipalCoefficient (C := C) g q a b)
          (positiveZerothCoefficient A g q a b) dirs ψ y := by
      simp only [firstOrder, heA _ y (hs hy), heB y (hs hy)]
    rw [heop]
  · have hz₁ := firstOrder_eq_zero_of_notMem_tsupport extA extB dirs hy
    have hz₂ := firstOrder_eq_zero_of_notMem_tsupport
      (positivePrincipalCoefficient (C := C) g q a b)
      (positiveZerothCoefficient A g q a b) dirs hy
    rw [hz₁,hz₂]


end IndexTheory.Index.Spin4.ChartWeightedDistribution4
