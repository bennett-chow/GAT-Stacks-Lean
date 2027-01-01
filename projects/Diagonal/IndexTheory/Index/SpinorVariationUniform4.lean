import IndexTheory.Index.SpinorDiracVariationCompact4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.VariationUniform4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open VariationWeitzenbock4 BundleDiracComposition4 VariationCompact4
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



/-- Real linearity in the actual covector, before any Sobolev completion. -/
theorem bundleSymbolPlus_covector_add (x : M)
    (b c : TangentSpace I x →L[ℝ] ℝ) (u : C.positiveCore.Fiber x) :
    bundleSymbolPlus g q x (b + c) u =
      bundleSymbolPlus g q x b u + bundleSymbolPlus g q x c u := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (b + c))) ((show positiveSpinors from u) : SpinorFiber) =
      fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x b)) ((show positiveSpinors from u) : SpinorFiber) +
      fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x c)) ((show positiveSpinors from u) : SpinorFiber)
  simp [fiberSymbol, cliffordSymbol, metricCovectorSharp, map_add]

/-- Real homogeneity preserves the genuine metric and Clifford convention. -/
theorem bundleSymbolPlus_covector_smul (x : M) (r : ℝ)
    (b : TangentSpace I x →L[ℝ] ℝ) (u : C.positiveCore.Fiber x) :
    bundleSymbolPlus g q x (r • b) u = r • bundleSymbolPlus g q x b u := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (r • b))) ((show positiveSpinors from u) : SpinorFiber) =
      r • fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x b)) ((show positiveSpinors from u) : SpinorFiber)
  simp [fiberSymbol, cliffordSymbol, metricCovectorSharp, map_smul]

/-- Real linearity in the actual covector, before any Sobolev completion. -/
theorem bundleSymbolMinus_covector_add (x : M)
    (b c : TangentSpace I x →L[ℝ] ℝ) (u : C.negativeCore.Fiber x) :
    bundleSymbolMinus g q x (b + c) u =
      bundleSymbolMinus g q x b u + bundleSymbolMinus g q x c u := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (b + c))) ((show negativeSpinors from u) : SpinorFiber) =
      fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x b)) ((show negativeSpinors from u) : SpinorFiber) +
      fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x c)) ((show negativeSpinors from u) : SpinorFiber)
  simp [fiberSymbol, cliffordSymbol, metricCovectorSharp, map_add]

/-- Real homogeneity preserves the genuine metric and Clifford convention. -/
theorem bundleSymbolMinus_covector_smul (x : M) (r : ℝ)
    (b : TangentSpace I x →L[ℝ] ℝ) (u : C.negativeCore.Fiber x) :
    bundleSymbolMinus g q x (r • b) u = r • bundleSymbolMinus g q x b u := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (r • b))) ((show negativeSpinors from u) : SpinorFiber) =
      r • fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x b)) ((show negativeSpinors from u) : SpinorFiber)
  simp [fiberSymbol, cliffordSymbol, metricCovectorSharp, map_smul]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An explicit coefficient bound is retained through the original L2 extension. -/
theorem norm_positiveVariationL2_le (β : SmoothRealOneForm (I := I) (M := M))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x, covectorSizeSq g β x ≤ K) :
    ‖positiveVariationL2 g q hm hq β‖ ≤ Real.sqrt K / 2 := by
  apply LinearMap.opNorm_extendOfNorm_le (denseRange_positiveSmoothEmbedding C g)
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  intro s
  simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using
    norm_positiveVariationSmooth_le g q hm hq β K hK hbound s

set_option backward.isDefEq.respectTransparency false in
theorem positiveVariationSmooth_add
    (β γ : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveVariationSmooth g q hm hq (β + γ) s =
      positiveVariationSmooth g q hm hq β s + positiveVariationSmooth g q hm hq γ s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (positiveVariationSmooth g q hm hq (β + γ) s) x =
      toSection I (riemannianVolumeMeasure I M g) (positiveVariationSmooth g q hm hq β s) x +
      toSection I (riemannianVolumeMeasure I M g) (positiveVariationSmooth g q hm hq γ s) x
  rw [positiveVariationSmooth_apply, positiveVariationSmooth_apply, positiveVariationSmooth_apply]
  change (Complex.I / 2 : ℂ) • bundleSymbolPlus g q x (β x + γ x) _ = _
  rw [bundleSymbolPlus_covector_add, smul_add]

set_option backward.isDefEq.respectTransparency false in
theorem positiveVariationSmooth_smul
    (r : ℝ) (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveVariationSmooth g q hm hq (r • β) s =
      (r : ℂ) • positiveVariationSmooth g q hm hq β s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (positiveVariationSmooth g q hm hq (r • β) s) x =
      (r : ℂ) • toSection I (riemannianVolumeMeasure I M g)
        (positiveVariationSmooth g q hm hq β s) x
  rw [positiveVariationSmooth_apply, positiveVariationSmooth_apply]
  change (Complex.I / 2 : ℂ) • bundleSymbolPlus g q x (r • β x) _ = _
  rw [bundleSymbolPlus_covector_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]
  rfl

/-- The genuine completed operator varies additively with its actual coefficient. -/
theorem positiveVariationL2_add (β γ : SmoothRealOneForm (I := I) (M := M)) :
    positiveVariationL2 g q hm hq (β + γ) =
      positiveVariationL2 g q hm hq β + positiveVariationL2 g q hm hq γ := by
  symm
  apply positiveVariationL2_unique
  intro s
  simp only [add_apply, positiveVariationL2_smooth,
    positiveVariationSmooth_add, map_add]

/-- Real coefficient scaling keeps the actual factor i/2 in the chiral operator. -/
theorem positiveVariationL2_smul (r : ℝ) (β : SmoothRealOneForm (I := I) (M := M)) :
    positiveVariationL2 g q hm hq (r • β) = r • positiveVariationL2 g q hm hq β := by
  symm
  apply positiveVariationL2_unique
  intro s
  simp only [smul_apply, positiveVariationL2_smooth,
    positiveVariationSmooth_smul, map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

/-- Real-linear actual determinant variation, with no replacement section carrier. -/
def positiveVariationRealLinear :
    SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
      (PositiveL2Space C g →L[ℂ] NegativeL2Space C g) where
  toFun β := positiveVariationL2 g q hm hq β
  map_add' β γ := positiveVariationL2_add g q hm hq β γ
  map_smul' r β := positiveVariationL2_smul g q hm hq r β

/-- Uniform Lipschitz estimate from an actual pointwise metric coefficient difference. -/
theorem norm_positiveVariationL2_sub_le
    (β γ : SmoothRealOneForm (I := I) (M := M))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x, covectorSizeSq g (β - γ) x ≤ K) :
    ‖positiveVariationL2 g q hm hq β - positiveVariationL2 g q hm hq γ‖ ≤ Real.sqrt K / 2 := by
  have heq := (positiveVariationRealLinear g q hm hq).map_sub β γ
  change positiveVariationL2 g q hm hq (β - γ) =
    positiveVariationL2 g q hm hq β - positiveVariationL2 g q hm hq γ at heq
  rw [← heq]
  exact norm_positiveVariationL2_le g q hm hq (β - γ) K hK hbound

/-- An explicit coefficient bound is retained through the original L2 extension. -/
theorem norm_negativeVariationL2_le (β : SmoothRealOneForm (I := I) (M := M))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x, covectorSizeSq g β x ≤ K) :
    ‖negativeVariationL2 g q hm hq β‖ ≤ Real.sqrt K / 2 := by
  apply LinearMap.opNorm_extendOfNorm_le (denseRange_negativeSmoothEmbedding C g)
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  intro s
  simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using
    norm_negativeVariationSmooth_le g q hm hq β K hK hbound s

set_option backward.isDefEq.respectTransparency false in
theorem negativeVariationSmooth_add
    (β γ : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeVariationSmooth g q hm hq (β + γ) s =
      negativeVariationSmooth g q hm hq β s + negativeVariationSmooth g q hm hq γ s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (negativeVariationSmooth g q hm hq (β + γ) s) x =
      toSection I (riemannianVolumeMeasure I M g) (negativeVariationSmooth g q hm hq β s) x +
      toSection I (riemannianVolumeMeasure I M g) (negativeVariationSmooth g q hm hq γ s) x
  rw [negativeVariationSmooth_apply, negativeVariationSmooth_apply, negativeVariationSmooth_apply]
  change (Complex.I / 2 : ℂ) • bundleSymbolMinus g q x (β x + γ x) _ = _
  rw [bundleSymbolMinus_covector_add, smul_add]

set_option backward.isDefEq.respectTransparency false in
theorem negativeVariationSmooth_smul
    (r : ℝ) (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeVariationSmooth g q hm hq (r • β) s =
      (r : ℂ) • negativeVariationSmooth g q hm hq β s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (negativeVariationSmooth g q hm hq (r • β) s) x =
      (r : ℂ) • toSection I (riemannianVolumeMeasure I M g)
        (negativeVariationSmooth g q hm hq β s) x
  rw [negativeVariationSmooth_apply, negativeVariationSmooth_apply]
  change (Complex.I / 2 : ℂ) • bundleSymbolMinus g q x (r • β x) _ = _
  rw [bundleSymbolMinus_covector_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]
  rfl

/-- The genuine completed operator varies additively with its actual coefficient. -/
theorem negativeVariationL2_add (β γ : SmoothRealOneForm (I := I) (M := M)) :
    negativeVariationL2 g q hm hq (β + γ) =
      negativeVariationL2 g q hm hq β + negativeVariationL2 g q hm hq γ := by
  symm
  apply negativeVariationL2_unique
  intro s
  simp only [add_apply, negativeVariationL2_smooth,
    negativeVariationSmooth_add, map_add]

/-- Real coefficient scaling keeps the actual factor i/2 in the chiral operator. -/
theorem negativeVariationL2_smul (r : ℝ) (β : SmoothRealOneForm (I := I) (M := M)) :
    negativeVariationL2 g q hm hq (r • β) = r • negativeVariationL2 g q hm hq β := by
  symm
  apply negativeVariationL2_unique
  intro s
  simp only [smul_apply, negativeVariationL2_smooth,
    negativeVariationSmooth_smul, map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

/-- Real-linear actual determinant variation, with no replacement section carrier. -/
def negativeVariationRealLinear :
    SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
      (NegativeL2Space C g →L[ℂ] PositiveL2Space C g) where
  toFun β := negativeVariationL2 g q hm hq β
  map_add' β γ := negativeVariationL2_add g q hm hq β γ
  map_smul' r β := negativeVariationL2_smul g q hm hq r β

/-- Uniform Lipschitz estimate from an actual pointwise metric coefficient difference. -/
theorem norm_negativeVariationL2_sub_le
    (β γ : SmoothRealOneForm (I := I) (M := M))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x, covectorSizeSq g (β - γ) x ≤ K) :
    ‖negativeVariationL2 g q hm hq β - negativeVariationL2 g q hm hq γ‖ ≤ Real.sqrt K / 2 := by
  have heq := (negativeVariationRealLinear g q hm hq).map_sub β γ
  change negativeVariationL2 g q hm hq (β - γ) =
    negativeVariationL2 g q hm hq β - negativeVariationL2 g q hm hq γ at heq
  rw [← heq]
  exact norm_negativeVariationL2_le g q hm hq (β - γ) K hK hbound

end IndexTheory.Index.Spin4.VariationUniform4
