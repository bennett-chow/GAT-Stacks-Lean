import IndexTheory.Index.FiniteWordEmbeddings
import IndexTheory.Index.SpinorSupportedH3Reconstruction4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.SpinorWordReconstruction4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionH1 HermitianSectionH2
open HermitianSectionL2 HermitianSectionH3 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4 SmoothH3Peetre4 H3Dirac4
open scoped Manifold ContDiff Topology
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
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open FiniteWordEmbeddings OrderedWordNorm


open HermitianScalarMultiplier SupportedH1Reconstruction4 SupportedH2Reconstruction4 SupportedH3Reconstruction4

include q hm hq hc hd in
/-- Reconstruction in the literal original H2 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_positive_H2_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 2 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_positive_H2_cutoff_le_twoJets (C := C)
    g q hm ρ a b ha hb c d χ hc hd hq
  obtain ⟨B,hB,hrec⟩ := h
  let n : ℝ := Module.finrank ℝ E4
  refine ⟨B*(1+n+n*n),mul_nonneg hB (by dsimp [n]; positivity),?_⟩
  intro s N hN hw
  have h0 : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd  s‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) ).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 1 (by omega) ![i]
  have h2 i j : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (toSection I _ s)‖ ≤ N := by
    change ‖(secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 2 (by omega) ![i,j]
  have hs1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  have hs2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h2 j i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs1 hs2
  have he : ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
      (∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖) +
      (∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (toSection I _ s)‖) ≤
      (1+n+n*n)*N := by dsimp only [n]; nlinarith only [h0,hs1,hs2]
  exact (hrec s).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_assoc _ _ _).symm)

include q hm hq hc hd in
/-- Reconstruction in the literal original H2 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_negative_H2_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 2 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_negative_H2_cutoff_le_twoJets (C := C)
    g q hm ρ a b ha hb c d χ hc hd hq
  obtain ⟨B,hB,hrec⟩ := h
  let n : ℝ := Module.finrank ℝ E4
  refine ⟨B*(1+n+n*n),mul_nonneg hB (by dsimp [n]; positivity),?_⟩
  intro s N hN hw
  have h0 : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd  s‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) ).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 1 (by omega) ![i]
  have h2 i j : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (toSection I _ s)‖ ≤ N := by
    change ‖(secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 2 (by omega) ![i,j]
  have hs1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  have hs2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h2 j i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs1 hs2
  have he : ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ +
      (∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖) +
      (∑ i, ∑ j, ‖secondDerivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (toSection I _ s)‖) ≤
      (1+n+n*n)*N := by dsimp only [n]; nlinarith only [h0,hs1,hs2]
  exact (hrec s).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_assoc _ _ _).symm)

include q hm hq hc hd in
/-- Reconstruction in the literal original H3 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_positive_H3_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 3 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_positive_H3_cutoff_le_threeJets (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hrec⟩ := h
  refine ⟨B,hB,?_⟩
  intro s N hN hw
  have h0 : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd  s‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) ).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 1 (by omega) ![i]
  have h2 i j : ‖secondDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (toSection I _ s)‖ ≤ N := by
    change ‖(secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 2 (by omega) ![i,j]
  have h3 i j k : ‖thirdDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (toSection I _ s)‖ ≤ N := by
    change ‖(thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 3 (by omega) ![i,j,k]
  exact hrec s N hN h0 h1 h2 h3

include q hm hq hc hd in
/-- Reconstruction in the literal original H3 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_negative_H3_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 3 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_negative_H3_cutoff_le_threeJets (C := C)
    g q hm hq ρ a b ha hb c d χ hc hd
  obtain ⟨B,hB,hrec⟩ := h
  refine ⟨B,hB,?_⟩
  intro s N hN hw
  have h0 : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd  s‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) ).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (toSection I _ s)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 1 (by omega) ![i]
  have h2 i j : ‖secondDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (toSection I _ s)‖ ≤ N := by
    change ‖(secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 2 (by omega) ![i,j]
  have h3 i j k : ‖thirdDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (toSection I _ s)‖ ≤ N := by
    change ‖(thirdDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 3 (by omega) ![i,j,k]
  exact hrec s N hN h0 h1 h2 h3


include q hm hq hc hd in
/-- The first-word counterpart uses a genuinely constructed outer cutoff and
the original supported H1 reconstruction. -/
theorem exists_positive_H1_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 1 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  obtain ⟨η,hη,hηc,hηd,hone,_⟩ := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) c d χ hc hd
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have hr := exists_positive_oldH1_le_chart_of_support (C := C) A g q R ρ a b ha hb c d
    ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) hone
  obtain ⟨B,hB,hrec⟩ := hr
  let n : ℝ := Module.finrank ℝ E4
  refine ⟨B*(1+n),mul_nonneg hB (by dsimp [n]; positivity),?_⟩
  intro s N hN hw
  let t := smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s
  have hcEq := ChartCutoffCompatibility.chartCoordinates_smoothMultiplier
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hone s
  have hwt : WordL2Bound 1 (chartCoordinatesLinear I c d η (toSection I _ t)) N := by
    rw [hcEq]
    exact hw
  have h0 : ‖smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd t‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d hη hηc hηd (toSection I _ t)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hwt 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single i 1) (toSection I _ t)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d hη hηc hηd (toSection I _ t) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hwt 1 (by omega) ![i]
  have hs := DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I _ s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : ‖smoothChartL2 I g c d hη hηc hηd t‖ +
      (∑ i, ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single i 1) (toSection I _ t)‖) ≤
      (1+n)*N := by dsimp only [n]; nlinarith only [h0,hsum]
  exact (hrec t hs).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_assoc _ _ _).symm)

include q hm hq hc hd in
/-- The first-word counterpart uses a genuinely constructed outer cutoff and
the original supported H1 reconstruction. -/
theorem exists_negative_H1_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 1 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  obtain ⟨η,hη,hηc,hηd,hone,_⟩ := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) c d χ hc hd
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have hr := exists_negative_oldH1_le_chart_of_support (C := C) A g q R ρ a b ha hb c d
    ⟨η,hη⟩ hηc hηd (tsupport (χ : M → ℝ)) hone
  obtain ⟨B,hB,hrec⟩ := hr
  let n : ℝ := Module.finrank ℝ E4
  refine ⟨B*(1+n),mul_nonneg hB (by dsimp [n]; positivity),?_⟩
  intro s N hN hw
  let t := smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s
  have hcEq := ChartCutoffCompatibility.chartCoordinates_smoothMultiplier
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hone s
  have hwt : WordL2Bound 1 (chartCoordinatesLinear I c d η (toSection I _ t)) N := by
    rw [hcEq]
    exact hw
  have h0 : ‖smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd t‖ ≤ N := by
    change ‖(chartCoordinates_memLp I c d hη hηc hηd (toSection I _ t)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hwt 0 (by omega) ![]
  have h1 i : ‖derivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d hη hηc hηd
      (EuclideanSpace.single i 1) (toSection I _ t)‖ ≤ N := by
    change ‖(chartCoordinates_fderiv_memLp I c d hη hηc hηd (toSection I _ t) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hwt 1 (by omega) ![i]
  have hs := DiracChartEstimate4.tsupport_norm_cutoff_section χ (toSection I _ s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : ‖smoothChartL2 I g c d hη hηc hηd t‖ +
      (∑ i, ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single i 1) (toSection I _ t)‖) ≤
      (1+n)*N := by dsimp only [n]; nlinarith only [h0,hsum]
  exact (hrec t hs).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_assoc _ _ _).symm)
end IndexTheory.Index.Spin4.SpinorWordReconstruction4
