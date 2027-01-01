import IndexTheory.Index.FiniteLpPointwiseClosure
import IndexTheory.Index.SpinorH2Dirac4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.CompletedH1Chart4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open WeakDirac4 WeakLocalization4 H1Dirac4 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4 DiracCoordinateDifference4
open scoped Manifold ContDiff Topology
/-- An actual finite first-order coefficient sum on the dense carrier keeps
its original value, derivative and cutoff-correction L2 maps after completion.
There is no classical derivative of a chosen rough representative here. -/
private theorem finite_first_order_from_dense
    {A S X V W ι : Type*} [MeasurableSpace A] [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
    {μ : Measure A} (e : S → X) (he : DenseRange e)
    (U : X → Lp V 2 μ) (G : ι → X → Lp V 2 μ)
    (Y Z : X → Lp W 2 μ)
    (hU : Continuous U) (hG : ∀ j, Continuous (G j))
    (hY : Continuous Y) (hZ : Continuous Z)
    (a : ι → A → V →L[ℝ] W) (b : A → V →L[ℝ] W)
    (hs : ∀ s, (Y (e s) : A → W) =ᵐ[μ]
      fun x => (∑ j, a j x (G j (e s) x)) + b x (U (e s) x) - Z (e s) x)
    (u : X) : (Y u : A → W) =ᵐ[μ]
      fun x => (∑ j, a j x (G j u x)) + b x (U u x) - Z u x := by
  let P : Option ι → X → Lp V 2 μ := fun j => j.elim U G
  let φ : A → (Option ι → V) → W :=
    fun x p => (∑ j, a j x (p (some j))) + b x (p none)
  have hP : ∀ j, Continuous (P j) := by
    intro j
    cases j with
    | none => exact hU
    | some j => exact hG j
  have hφ : ∀ x, Continuous (φ x) := by
    intro x
    exact (continuous_finsetSum _ (fun j _ =>
      (a j x).continuous.comp (continuous_apply (some j)))).add
        ((b x).continuous.comp (continuous_apply none))
  have heq : ∀ s, (Y (e s) + Z (e s) : Lp W 2 μ) =ᵐ[μ]
      fun x => φ x (fun j => P j (e s) x) := by
    intro s
    filter_upwards [hs s, Lp.coeFn_add (Y (e s)) (Z (e s))] with x hx ha
    rw [ha, Pi.add_apply, hx]
    exact sub_add_cancel _ _
  have h := FiniteLpPointwiseClosure.ae_eq_of_dense e he P (fun w => Y w + Z w)
    hP (hY.add hZ) φ hφ heq u
  filter_upwards [h, Lp.coeFn_add (Y u) (Z u)] with x hx ha
  exact eq_sub_iff_add_eq.mpr (ha.symm.trans hx)

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual reference H1 Dirac output has its finite first-order chart
expression in the named weak first derivatives, including the genuine minus
Clifford cutoff correction. This asserts no higher regularity. -/
theorem positive_cutoff_output_ae
    (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (chartL2 I g c d χ.contMDiff hc hd
      (positiveH1Dirac C A g q hm R ρ a b ha hb u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedPositiveCoefficient A g q c d hK hKΩ (some j) y
      (positiveDerivative A g q R ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u y)) +
      extendedPositiveCoefficient A g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (positiveCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u)) y := by
  apply finite_first_order_from_dense
    (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (fun w => chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb w))
    (fun j w => positiveDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single j 1) w)
    (fun w => chartL2 I g c d χ.contMDiff hc hd
      (positiveH1Dirac C A g q hm R ρ a b ha hb w))
    (fun w => chartL2 I g c d η.contMDiff hηc hηd
      (positiveCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb w)))
    ((chartL2 I g c d χ.contMDiff hc hd).continuous.comp
      (inclusion I g ρ a b ha hb).continuous)
    (fun j => (positiveDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single j 1)).continuous)
    ((chartL2 I g c d χ.contMDiff hc hd).continuous.comp
      (positiveH1Dirac C A g q hm R ρ a b ha hb).continuous)
    ((chartL2 I g c d η.contMDiff hηc hηd).continuous.comp
      ((positiveCutoffSymbolL2 g q hm hq χ.contMDiff).continuous.comp
        (inclusion I g ρ a b ha hb).continuous))
    (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (extendedPositiveCoefficient A g q c d hK hKΩ none) _ u
  intro s
  have hcut : positiveCutoffSymbolL2 g q hm hq χ.contMDiff
      (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)
        (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
    positiveCutoffSymbolL2_smooth g q hm hq χ.contMDiff s
  simp only [positiveH1Dirac_smooth, inclusion_smoothEmbedding, positiveDerivative_smooth]
  rw [hcut]
  simp only [negativeSmoothEmbedding, chartL2_smoothEmbedding, smoothChartL2,
    derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards
    [(chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (positiveTestOperator A g q hm R s))).coeFn_toLp,
     (chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) s)).coeFn_toLp,
     ae_all_iff.mpr (fun j => (chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) s) (EuclideanSpace.single j 1)).coeFn_toLp),
     (chartCoordinates_memLp I c d η.contMDiff hηc hηd
      (toSection I (riemannianVolumeMeasure I M g)
        (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s))).coeFn_toLp]
    with y hY hU hG hZ
  rw [hY, hU, hZ]
  simp_rw [hG]
  exact congrFun (positive_cutoff_output_coordinates g q hm hq A R c d χ hc hd
    hK hKΩ hχK η he s) y
/-- The actual reference H1 Dirac output has its finite first-order chart
expression in the named weak first derivatives, including the genuine minus
Clifford cutoff correction. This asserts no higher regularity. -/
theorem negative_cutoff_output_ae
    (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (chartL2 I g c d χ.contMDiff hc hd
      (negativeH1Dirac C A g q hm R ρ a b ha hb u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedNegativeCoefficient A g q c d hK hKΩ (some j) y
      (negativeDerivative A g q R ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u y)) +
      extendedNegativeCoefficient A g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (negativeCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u)) y := by
  apply finite_first_order_from_dense
    (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (fun w => chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb w))
    (fun j w => negativeDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single j 1) w)
    (fun w => chartL2 I g c d χ.contMDiff hc hd
      (negativeH1Dirac C A g q hm R ρ a b ha hb w))
    (fun w => chartL2 I g c d η.contMDiff hηc hηd
      (negativeCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb w)))
    ((chartL2 I g c d χ.contMDiff hc hd).continuous.comp
      (inclusion I g ρ a b ha hb).continuous)
    (fun j => (negativeDerivative A g q R ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single j 1)).continuous)
    ((chartL2 I g c d χ.contMDiff hc hd).continuous.comp
      (negativeH1Dirac C A g q hm R ρ a b ha hb).continuous)
    ((chartL2 I g c d η.contMDiff hηc hηd).continuous.comp
      ((negativeCutoffSymbolL2 g q hm hq χ.contMDiff).continuous.comp
        (inclusion I g ρ a b ha hb).continuous))
    (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (extendedNegativeCoefficient A g q c d hK hKΩ none) _ u
  intro s
  have hcut : negativeCutoffSymbolL2 g q hm hq χ.contMDiff
      (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)
        (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
    negativeCutoffSymbolL2_smooth g q hm hq χ.contMDiff s
  simp only [negativeH1Dirac_smooth, inclusion_smoothEmbedding, negativeDerivative_smooth]
  rw [hcut]
  simp only [positiveSmoothEmbedding, chartL2_smoothEmbedding, smoothChartL2,
    derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards
    [(chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) (negativeTestOperator A g q hm R s))).coeFn_toLp,
     (chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) s)).coeFn_toLp,
     ae_all_iff.mpr (fun j => (chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M g) s) (EuclideanSpace.single j 1)).coeFn_toLp),
     (chartCoordinates_memLp I c d η.contMDiff hηc hηd
      (toSection I (riemannianVolumeMeasure I M g)
        (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s))).coeFn_toLp]
    with y hY hU hG hZ
  rw [hY, hU, hZ]
  simp_rw [hG]
  exact congrFun (negative_cutoff_output_coordinates g q hm hq A R c d χ hc hd
    hK hKΩ hχK η he s) y
end IndexTheory.Index.Spin4.CompletedH1Chart4
#lint- only unusedArguments simpNF synTaut
