import IndexTheory.Index.SpinorH1Dirac4
import IndexTheory.Index.HermitianSectionRellich
import IndexTheory.Index.SpinCBundleSymbol4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.VariationCompact4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open VariationWeitzenbock4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))

/-- The intrinsic squared norm of the actual perturbing real covector. -/
def covectorSizeSq (x : M) : ℝ := β x (metricCovectorSharp g x (β x))

theorem covectorSizeSq_coframe (x : M) (p : MetricTangentCoframe g x) :
    covectorSizeSq g β x = ∑ r : Fin 4,
      (β x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) ^ 2 := by
  rw [covectorSizeSq, ← metricCovectorSharp_norm_sq g x p, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro r _
  rw [metricCovectorSharp_coframe]

theorem covectorSizeSq_nonneg (x : M) : 0 ≤ covectorSizeSq g β x := by
  rw [covectorSizeSq_coframe g β x (defaultMetricTangentCoframe g x)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

include hq in
theorem continuous_covectorSizeSq : Continuous (covectorSizeSq g β) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hn := (C.isOpen_baseSet i).mem_nhds hx
  have hc : ContinuousAt (fun y => ∑ r : Fin 4,
      (β y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) ^ 2) x := by
    apply tendsto_finsetSum
    intro r _
    exact ((contMDiffAt_realOneForm_apply β ((hq i (EuclideanSpace.single r 1)).contMDiffAt hn)).continuousAt).pow 2
  exact hc.congr (Filter.Eventually.of_forall fun y => (covectorSizeSq_coframe g β y (q i y)).symm)

include hq in
/-- One geometry-dependent nonnegative constant, chosen before either family
of spinors, bounds the squared covector length on the compact manifold. -/
theorem exists_uniform_covectorSizeSq [CompactSpace M] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, covectorSizeSq g β x ≤ K := by
  obtain ⟨B,hB⟩ := (isCompact_range (continuous_covectorSizeSq g q hq β)).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x =>
    (hB (mem_range_self x)).trans (le_max_left _ _)⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual smooth zeroth-order variation, on the original measure wrapper. -/
def positiveVariationSmooth : PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
  positiveTestOperator (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) -
  positiveTestOperator (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq)

def negativeVariationSmooth : NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
  negativeTestOperator (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) -
  negativeTestOperator (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq)

set_option backward.isDefEq.respectTransparency false in
theorem positiveVariationSmooth_apply (s : PositiveSmoothL2 C g) (x : M) :
    toSection I (riemannianVolumeMeasure I M g) (positiveVariationSmooth g q hm hq β s) x =
      (Complex.I / 2 : ℂ) • bundleSymbolPlus (C := C) g q x (β x)
        (toSection I (riemannianVolumeMeasure I M g) s x) := by
  let s₀ := toSection I (riemannianVolumeMeasure I M g) s
  change bundleDiracPlus (perturbedGeometricForms g q hm hq β) g q s₀ x -
    bundleDiracPlus (geometricForms g q hm hq) g q s₀ x = _
  rw [perturbedGeometricForms, bundleDiracPlus_addImaginary]
  exact add_sub_cancel_left _ _

set_option backward.isDefEq.respectTransparency false in
theorem negativeVariationSmooth_apply (s : NegativeSmoothL2 C g) (x : M) :
    toSection I (riemannianVolumeMeasure I M g) (negativeVariationSmooth g q hm hq β s) x =
      (Complex.I / 2 : ℂ) • bundleSymbolMinus (C := C) g q x (β x)
        (toSection I (riemannianVolumeMeasure I M g) s x) := by
  let s₀ := toSection I (riemannianVolumeMeasure I M g) s
  change bundleDiracMinus (perturbedGeometricForms g q hm hq β) g q s₀ x -
    bundleDiracMinus (geometricForms g q hm hq) g q s₀ x = _
  rw [perturbedGeometricForms, bundleDiracMinus_addImaginary]
  exact add_sub_cancel_left _ _

theorem norm_positiveVariationSmooth_apply_sq (s : PositiveSmoothL2 C g) (x : M) :
    ‖toSection I (riemannianVolumeMeasure I M g) (positiveVariationSmooth g q hm hq β s) x‖ ^ 2 =
      covectorSizeSq g β x / 4 * ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2 := by
  rw [positiveVariationSmooth_apply, norm_smul, mul_pow, norm_div, Complex.norm_I]
  norm_num
  rw [norm_bundleSymbolPlus_sq]
  dsimp only [covectorSizeSq]
  ring

theorem norm_negativeVariationSmooth_apply_sq (s : NegativeSmoothL2 C g) (x : M) :
    ‖toSection I (riemannianVolumeMeasure I M g) (negativeVariationSmooth g q hm hq β s) x‖ ^ 2 =
      covectorSizeSq g β x / 4 * ‖toSection I (riemannianVolumeMeasure I M g) s x‖ ^ 2 := by
  rw [negativeVariationSmooth_apply, norm_smul, mul_pow, norm_div, Complex.norm_I]
  norm_num
  rw [norm_bundleSymbolMinus_sq]
  dsimp only [covectorSizeSq]
  ring


/-- A pointwise geometric covector bound controls the ORIGINAL L2 norm. -/
theorem norm_positiveVariationSmooth_le (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ x, covectorSizeSq g β x ≤ K) (s : PositiveSmoothL2 C g) :
    ‖positiveVariationSmooth g q hm hq β s‖ ≤ Real.sqrt K / 2 * ‖s‖ := by
  let μ := riemannianVolumeMeasure I M g
  let t := positiveVariationSmooth g q hm hq β s
  have ht : Integrable (fun x => ‖toSection I μ t x‖ ^ 2) μ := by
    apply (integrable_inner I μ t t).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hs : Integrable (fun x => ‖toSection I μ s x‖ ^ 2) μ := by
    apply (integrable_inner I μ s s).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hi : (∫ x, ‖toSection I μ t x‖ ^ 2 ∂μ) ≤
      ∫ x, K / 4 * ‖toSection I μ s x‖ ^ 2 ∂μ := by
    apply integral_mono ht (hs.const_mul (K / 4))
    intro x
    change ‖toSection I μ t x‖ ^ 2 ≤ K / 4 * ‖toSection I μ s x‖ ^ 2
    rw [show ‖toSection I μ t x‖ ^ 2 = covectorSizeSq g β x / 4 *
      ‖toSection I μ s x‖ ^ 2 from norm_positiveVariationSmooth_apply_sq g q hm hq β s x]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbound x) (by norm_num))
      (sq_nonneg _)
  have hsNorm := norm_smoothEmbedding_sq I μ s
  have htNorm := norm_smoothEmbedding_sq I μ t
  rw [LinearIsometry.norm_map] at hsNorm htNorm
  rw [integral_const_mul, ← hsNorm, ← htNorm] at hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (norm_nonneg _))).mp
  calc
    _ ≤ K / 4 * ‖s‖ ^ 2 := hi
    _ = (Real.sqrt K / 2 * ‖s‖) ^ 2 := by rw [mul_pow, div_pow, Real.sq_sqrt hK]; norm_num

/-- A pointwise geometric covector bound controls the ORIGINAL L2 norm. -/
theorem norm_negativeVariationSmooth_le (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ x, covectorSizeSq g β x ≤ K) (s : NegativeSmoothL2 C g) :
    ‖negativeVariationSmooth g q hm hq β s‖ ≤ Real.sqrt K / 2 * ‖s‖ := by
  let μ := riemannianVolumeMeasure I M g
  let t := negativeVariationSmooth g q hm hq β s
  have ht : Integrable (fun x => ‖toSection I μ t x‖ ^ 2) μ := by
    apply (integrable_inner I μ t t).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hs : Integrable (fun x => ‖toSection I μ s x‖ ^ 2) μ := by
    apply (integrable_inner I μ s s).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hi : (∫ x, ‖toSection I μ t x‖ ^ 2 ∂μ) ≤
      ∫ x, K / 4 * ‖toSection I μ s x‖ ^ 2 ∂μ := by
    apply integral_mono ht (hs.const_mul (K / 4))
    intro x
    change ‖toSection I μ t x‖ ^ 2 ≤ K / 4 * ‖toSection I μ s x‖ ^ 2
    rw [show ‖toSection I μ t x‖ ^ 2 = covectorSizeSq g β x / 4 *
      ‖toSection I μ s x‖ ^ 2 from norm_negativeVariationSmooth_apply_sq g q hm hq β s x]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbound x) (by norm_num))
      (sq_nonneg _)
  have hsNorm := norm_smoothEmbedding_sq I μ s
  have htNorm := norm_smoothEmbedding_sq I μ t
  rw [LinearIsometry.norm_map] at hsNorm htNorm
  rw [integral_const_mul, ← hsNorm, ← htNorm] at hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (norm_nonneg _))).mp
  calc
    _ ≤ K / 4 * ‖s‖ ^ 2 := hi
    _ = (Real.sqrt K / 2 * ‖s‖) ^ 2 := by rw [mul_pow, div_pow, Real.sq_sqrt hK]; norm_num

/-- One derived L2 bound applies to both chiral smooth variations. -/
theorem exists_uniform_variationSmooth_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g, ‖positiveVariationSmooth g q hm hq β s‖ ≤ B * ‖s‖) ∧
      (∀ s : NegativeSmoothL2 C g, ‖negativeVariationSmooth g q hm hq β s‖ ≤ B * ‖s‖) := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_covectorSizeSq g q hq β
  exact ⟨Real.sqrt K / 2, div_nonneg (Real.sqrt_nonneg _) (by norm_num),
    norm_positiveVariationSmooth_le g q hm hq β K hK hbound,
    norm_negativeVariationSmooth_le g q hm hq β K hK hbound⟩


/-- The bounded zeroth-order variation on the ORIGINAL complex L2 completions. -/
def positiveVariationL2 : PositiveL2Space C g →L[ℂ] NegativeL2Space C g :=
  ((negativeSmoothEmbedding C g).toLinearMap.comp (positiveVariationSmooth g q hm hq β)).extendOfNorm
    (positiveSmoothEmbedding C g).toLinearMap

@[simp] theorem positiveVariationL2_smooth (s : PositiveSmoothL2 C g) :
    positiveVariationL2 g q hm hq β (positiveSmoothEmbedding C g s) =
      negativeSmoothEmbedding C g (positiveVariationSmooth g q hm hq β s) := by
  obtain ⟨B,hB,hp,hn⟩ := exists_uniform_variationSmooth_bound g q hm hq β
  apply LinearMap.extendOfNorm_eq (denseRange_positiveSmoothEmbedding C g)
  refine ⟨B, fun t => ?_⟩
  simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using
    hp t

theorem positiveVariationL2_unique (T : PositiveL2Space C g →L[ℂ] NegativeL2Space C g)
    (hT : ∀ s : PositiveSmoothL2 C g, T (positiveSmoothEmbedding C g s) =
      negativeSmoothEmbedding C g (positiveVariationSmooth g q hm hq β s)) :
    T = positiveVariationL2 g q hm hq β := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq T.continuous (positiveVariationL2 g q hm hq β).continuous)
  intro s
  rw [hT, positiveVariationL2_smooth]

/-- The bounded zeroth-order variation on the ORIGINAL complex L2 completions. -/
def negativeVariationL2 : NegativeL2Space C g →L[ℂ] PositiveL2Space C g :=
  ((positiveSmoothEmbedding C g).toLinearMap.comp (negativeVariationSmooth g q hm hq β)).extendOfNorm
    (negativeSmoothEmbedding C g).toLinearMap

@[simp] theorem negativeVariationL2_smooth (s : NegativeSmoothL2 C g) :
    negativeVariationL2 g q hm hq β (negativeSmoothEmbedding C g s) =
      positiveSmoothEmbedding C g (negativeVariationSmooth g q hm hq β s) := by
  obtain ⟨B,hB,hp,hn⟩ := exists_uniform_variationSmooth_bound g q hm hq β
  apply LinearMap.extendOfNorm_eq (denseRange_negativeSmoothEmbedding C g)
  refine ⟨B, fun t => ?_⟩
  simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using
    hn t

theorem negativeVariationL2_unique (T : NegativeL2Space C g →L[ℂ] PositiveL2Space C g)
    (hT : ∀ s : NegativeSmoothL2 C g, T (negativeSmoothEmbedding C g s) =
      positiveSmoothEmbedding C g (negativeVariationSmooth g q hm hq β s)) :
    T = negativeVariationL2 g q hm hq β := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq T.continuous (negativeVariationL2 g q hm hq β).continuous)
  intro s
  rw [hT, negativeVariationL2_smooth]

/-- The same geometry-produced constant bounds both actual L2 operator norms. -/
theorem exists_uniform_variationL2_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ‖positiveVariationL2 g q hm hq β‖ ≤ B ∧
      ‖negativeVariationL2 g q hm hq β‖ ≤ B := by
  obtain ⟨B,hB,hp,hn⟩ := exists_uniform_variationSmooth_bound g q hm hq β
  refine ⟨B,hB,?_,?_⟩
  · apply LinearMap.opNorm_extendOfNorm_le (denseRange_positiveSmoothEmbedding C g) hB
    intro s
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using hp s
  · apply LinearMap.opNorm_extendOfNorm_le (denseRange_negativeSmoothEmbedding C g) hB
    intro s
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using hn s

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual named H1 operator difference factors through the SAME original
L2 inclusion, with its genuine bounded zeroth-order multiplier. -/
theorem positiveH1Dirac_difference :
    positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb -
    positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb =
    (positiveVariationL2 g q hm hq β).comp (inclusion I g ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq
      ((positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb).continuous.sub
       (positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb).continuous)
      ((positiveVariationL2 g q hm hq β).continuous.comp (inclusion I g ρ a b ha hb).continuous))
  intro s
  change positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s) -
    positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s) =
    positiveVariationL2 g q hm hq β (inclusion I g ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s))
  rw [positiveH1Dirac_smooth, positiveH1Dirac_smooth, inclusion_smoothEmbedding]
  have he : positiveVariationL2 g q hm hq β
      (smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      negativeSmoothEmbedding C g (positiveVariationSmooth g q hm hq β s) :=
    positiveVariationL2_smooth g q hm hq β s
  rw [he]
  exact ((negativeSmoothEmbedding C g).map_sub _ _).symm

/-- Every genuine smooth determinant perturbation changes the actual named
H1 Dirac map by a compact operator, without a Fredholm or index hypothesis. -/
theorem isCompactOperator_positiveH1Dirac_difference :
    IsCompactOperator (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb -
    positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb) := by
  rw [positiveH1Dirac_difference g q hm hq β ρ a b ha hb]
  exact (HermitianSectionRellich.isCompactOperator_inclusion
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).clm_comp
      (positiveVariationL2 g q hm hq β)

set_option backward.isDefEq.respectTransparency false in
/-- The actual named H1 operator difference factors through the SAME original
L2 inclusion, with its genuine bounded zeroth-order multiplier. -/
theorem negativeH1Dirac_difference :
    negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb -
    negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb =
    (negativeVariationL2 g q hm hq β).comp (inclusion I g ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq
      ((negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb).continuous.sub
       (negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb).continuous)
      ((negativeVariationL2 g q hm hq β).continuous.comp (inclusion I g ρ a b ha hb).continuous))
  intro s
  change negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s) -
    negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s) =
    negativeVariationL2 g q hm hq β (inclusion I g ρ a b ha hb
      (smoothEmbeddingH1 I g ρ a b ha hb s))
  rw [negativeH1Dirac_smooth, negativeH1Dirac_smooth, inclusion_smoothEmbedding]
  have he : negativeVariationL2 g q hm hq β
      (smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      positiveSmoothEmbedding C g (negativeVariationSmooth g q hm hq β s) :=
    negativeVariationL2_smooth g q hm hq β s
  rw [he]
  exact ((positiveSmoothEmbedding C g).map_sub _ _).symm

/-- Every genuine smooth determinant perturbation changes the actual named
H1 Dirac map by a compact operator, without a Fredholm or index hypothesis. -/
theorem isCompactOperator_negativeH1Dirac_difference :
    IsCompactOperator (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb -
    negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb) := by
  rw [negativeH1Dirac_difference g q hm hq β ρ a b ha hb]
  exact (HermitianSectionRellich.isCompactOperator_inclusion
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).clm_comp
      (negativeVariationL2 g q hm hq β)

end IndexTheory.Index.Spin4.VariationCompact4
