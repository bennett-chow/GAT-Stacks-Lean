import IndexTheory.Index.SpinorFiniteWordBounds4
import IndexTheory.Index.SpinorH4ChartDerivatives4
import IndexTheory.Index.SpinorSupportedH4Reconstruction4
import IndexTheory.Index.SpinorH3ChartDerivatives4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.SpinorFourthWordBounds4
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

private theorem paired_finite_word_bound {d m : ℕ} {F G S T : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : S → EuclideanSpace ℝ (Fin d) → F) (n : T → EuclideanSpace ℝ (Fin d) → G)
    (np : S → ℝ) (nn : T → ℝ) (hp : ∀ s, 0 ≤ np s) (hn : ∀ s, 0 ≤ nn s)
    (hb : ∀ k, k ≤ m → ∀ α : Fin k → Fin d, ∃ K : ℝ, 0 ≤ K ∧
      (∀ s, (eLpNorm (orderedPartial k α (p s)) 2 volume).toReal ≤ K*np s) ∧
      (∀ s, (eLpNorm (orderedPartial k α (n s)) 2 volume).toReal ≤ K*nn s)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s, WordL2Bound m (p s) (K*np s)) ∧
      (∀ s, WordL2Bound m (n s) (K*nn s)) := by
  classical
  let W := Σ k : Fin (m+1), Fin k.val → Fin d
  have h (w : W) := hb w.1.val (by omega) w.2
  choose K hK hP hN using h
  refine ⟨∑ w : W, K w, Finset.sum_nonneg fun w _ => hK w, ?_, ?_⟩
  · intro s k hk α
    let w : W := ⟨⟨k,by omega⟩,α⟩
    exact (hP w s).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ => hK z) (Finset.mem_univ w)) (hp s))
  · intro s k hk α
    let w : W := ⟨⟨k,by omega⟩,α⟩
    exact (hN w s).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ => hK z) (Finset.mem_univ w)) (hn s))


open HermitianSectionH4 SpinorFiniteWordBounds4 SupportedH4Reconstruction4 HermitianScalarMultiplier
include q hm hq hc hd in
/-- All actual cutoff words through 4 are controlled by the unchanged H4
carrier, with one common constant before both chiral families. -/
theorem exists_arbitrary_cutoff_words_le_H4 :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g, WordL2Bound 4
        (chartCoordinatesLinear I c d χ (toSection I _ s))
        (K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)) ∧
      (∀ s : NegativeSmoothL2 C g, WordL2Bound 4
        (chartCoordinatesLinear I c d χ (toSection I _ s))
        (K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)) := by
  have hprev := exists_arbitrary_cutoff_words_le_H3 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  let L := hprev.choose
  have hL := hprev.choose_spec.1
  have hp := hprev.choose_spec.2.1
  have hn := hprev.choose_spec.2.2
  apply paired_finite_word_bound _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  intro k hk α
  by_cases hlo : k ≤ 3
  · refine ⟨L,hL,?_,?_⟩
    · intro s
      exact (hp s k hlo α).trans (mul_le_mul_of_nonneg_left
        (WithLp.norm_fst_le _ (HermitianSectionH4.graphMap (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)) hL)
    · intro s
      exact (hn s k hlo α).trans (mul_le_mul_of_nonneg_left
        (WithLp.norm_fst_le _ (HermitianSectionH4.graphMap (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)) hL)
  · have he : k = 4 := by omega
    subst k
    have htop := H4ChartDerivatives4.exists_arbitrary_cutoff_fourthDerivative_le_H4
      (C := C) g q hm hq ρ a b ha hb c d χ hc hd (EuclideanSpace.single (α 0) 1) (EuclideanSpace.single (α 1) 1) (EuclideanSpace.single (α 2) 1) (EuclideanSpace.single (α 3) 1)
    let K := htop.choose
    have hK := htop.choose_spec.1
    have hpK := htop.choose_spec.2.1
    have hnK := htop.choose_spec.2.2
    refine ⟨K,hK,?_,?_⟩
    · intro s
      have h := hpK s
      have he := Lp.norm_toLp _ (fourthDerivativeCoordinates_memLp (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single (α 0) 1) (EuclideanSpace.single (α 1) 1) (EuclideanSpace.single (α 2) 1) (EuclideanSpace.single (α 3) 1))
      exact he.symm.trans_le h
    · intro s
      have h := hnK s
      have he := Lp.norm_toLp _ (fourthDerivativeCoordinates_memLp (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single (α 0) 1) (EuclideanSpace.single (α 1) 1) (EuclideanSpace.single (α 2) 1) (EuclideanSpace.single (α 3) 1))
      exact he.symm.trans_le h
include q hm hq hc hd in
/-- Reconstruction in the literal original H4 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_positive_H4_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : PositiveSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 4 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_positive_H4_cutoff_le_fourJets (C := C)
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
  have h4 i j k l : ‖fourthDerivativeL2Linear (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (toSection I _ s)‖ ≤ N := by
    change ‖(fourthDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 4 (by omega) ![i,j,k,l]
  exact hrec s N hN h0 h1 h2 h3 h4

include q hm hq hc hd in
/-- Reconstruction in the literal original H4 from all actual cutoff words,
with a constant before the section and its common word bound. -/
theorem exists_negative_H4_cutoff_le_words :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : NegativeSmoothL2 C g) (N : ℝ), 0 ≤ N →
      WordL2Bound 4 (chartCoordinatesLinear I c d χ (toSection I _ s)) N →
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)‖ ≤ B*N := by
  have h := exists_negative_H4_cutoff_le_fourJets (C := C)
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
  have h4 i j k l : ‖fourthDerivativeL2Linear (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ.contMDiff hc hd (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (toSection I _ s)‖ ≤ N := by
    change ‖(fourthDerivativeCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw 4 (by omega) ![i,j,k,l]
  exact hrec s N hN h0 h1 h2 h3 h4

end IndexTheory.Index.Spin4.SpinorFourthWordBounds4
