import IndexTheory.Index.FixedGeometryWordProducts
import IndexTheory.Index.MetricCotangentFiniteWordBounds
import IndexTheory.Index.SpinorFiniteWordBounds4
import IndexTheory.Index.SpinorWordReconstruction4
import IndexTheory.Index.SpinorFiniteMixedFrameFields4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.VariationFiniteProduct4
open Set MeasureTheory FiniteWordEmbeddings FiniteMixedProducts FixedGeometryWordProducts
open OrderedWordNorm
open scoped ContDiff
private theorem joint_local_bound {d m : ℕ} {W F G S T : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (hd : d = 4) (hm : m ≤ 3)
    (Z : EuclideanSpace ℝ (Fin d) → W →L[ℝ] (F →L[ℝ] G))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (v : S → EuclideanSpace ℝ (Fin d) → W) (u : T → EuclideanSpace ℝ (Fin d) → F)
    (w : S → T → EuclideanSpace ℝ (Fin d) → G)
    (np : S → ℝ) (ns : T → ℝ) (no : S → T → ℝ)
    (hnp : ∀ s, 0 ≤ np s) (hns : ∀ s, 0 ≤ ns s)
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hvc : ∀ s, HasCompactSupport (v s))
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hw : ∀ s t, w s t = fun x => Z x (v s x) (u t x))
    (hc : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, WordL2Bound 4 (v s) (A*np s))
    (hi : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, WordL2Bound m (u t) (B*ns t))
    (hr : ∃ D : ℝ, 0 ≤ D ∧ ∀ s t N, 0 ≤ N → WordL2Bound m (w s t) N → no s t ≤ D*N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, no s t ≤ K*np s*ns t := by
  obtain ⟨A,hA,hc⟩ := hc
  obtain ⟨B,hB,hi⟩ := hi
  obtain ⟨D,hD,hr⟩ := hr
  obtain ⟨C,hC,hjoint⟩ := exists_uniform_geometric_joint_bound hd Z hZ hZc
  refine ⟨D*C*A*B,by positivity,?_⟩
  intro s t
  have hwords : WordL2Bound m (w s t) (C*(A*np s)*(B*ns t)) := by
    rw [hw s t]
    intro r hr α
    exact (hjoint (v s) (u t) (hv s) (hu t) (hvc s) (huc t) m hm
      (A*np s) (B*ns t) (mul_nonneg hA (hnp s)) (mul_nonneg hB (hns t))
      (hc s) (hi t) r hr α).2
  exact (hr s t _ (mul_nonneg (mul_nonneg hC (mul_nonneg hA (hnp s))) (mul_nonneg hB (hns t))) hwords).trans_eq (by ring)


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


open MetricComplexCotangent MetricCotangentFiniteWordBounds
open VariationCompact4 VariationWeitzenbock4 HermitianScalarMultiplier
open SpinorFiniteWordBounds4 SpinorWordReconstruction4


variable {κ : Type*} (Q : MetricCoframeCover g κ)
  {JQ : Type*} [Fintype JQ] (σ : SmoothPartitionOfUnity JQ I M Set.univ) (aQ bQ : JQ → M)
  (hQa : ∀ j, tsupport (σ j) ⊆ (chartAt H (aQ j)).source)
  (hQb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (bQ j)).baseSet)
  (dQ : M) (η : M → ℝ) (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber dQ).baseSet)

include hc hd hη hηc hηQ in
private theorem positive_local_H1_bound
    (Z : EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H1 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_negative_H1_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 1 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.1⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (positiveVariationSmooth g q hm hq β s)⟩

include hc hd hη hηc hηQ in
private theorem negative_local_H1_bound
    (Z : EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H1 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_positive_H1_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 1 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.2⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (negativeVariationSmooth g q hm hq β s)⟩

include hc hd hη hηc hηQ in
private theorem positive_local_H2_bound
    (Z : EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H2 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_negative_H2_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 2 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.1⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (positiveVariationSmooth g q hm hq β s)⟩

include hc hd hη hηc hηQ in
private theorem negative_local_H2_bound
    (Z : EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H2 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_positive_H2_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 2 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.2⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (negativeVariationSmooth g q hm hq β s)⟩

include hc hd hη hηc hηQ in
private theorem positive_local_H3_bound
    (Z : EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H3 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_negative_H3_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 3 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (positiveVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.1⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (positiveVariationSmooth g q hm hq β s)⟩

include hc hd hη hηc hηQ in
private theorem negative_local_H3_bound
    (Z : EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors))
    (hZ : ContDiff ℝ ∞ Z) (hZc : HasCompactSupport Z)
    (hcoord : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
        fun y => Z y (chartCoordinatesLinear I c dQ η (Q.fromRealForm β) y)
          (chartCoordinatesLinear I c d χ (toSection I _ s) y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g),
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖ ≤
      K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  have hcoef := exists_actual_word_bound Q σ aQ bQ hQa hQb c dQ hη hηc hηQ
  have hspin := exists_arbitrary_cutoff_words_le_H3 (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  have hrec := exists_positive_H3_cutoff_le_words (C := C) g q hm hq ρ a b ha hb c d χ hc hd
  exact joint_local_bound (by simp : Module.finrank ℝ E4 = 4) (by omega : 3 ≤ 3)
    Z hZ hZc
    (fun β => chartCoordinatesLinear I c dQ η (Q.fromRealForm β))
    (fun s => chartCoordinatesLinear I c d χ (toSection I _ s))
    (fun β s => chartCoordinatesLinear I c d χ (toSection I _ (negativeVariationSmooth g q hm hq β s)))
    (fun β => originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
    (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
    (fun β s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeVariationSmooth g q hm hq β s))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun β => chartCoordinates_contDiff I c dQ hη hηc hηQ (Q.fromRealForm β))
    (fun β => chartCoordinates_hasCompactSupport I c dQ hηc (Q.fromRealForm β))
    (fun s => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (fun s => chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)) hcoord
    ⟨hcoef.choose,hcoef.choose_spec.1,fun β => hcoef.choose_spec.2 (Q.fromRealForm β)⟩
    ⟨hspin.choose,hspin.choose_spec.1,hspin.choose_spec.2.2⟩
    ⟨hrec.choose,hrec.choose_spec.1,fun β s => hrec.choose_spec.2 (negativeVariationSmooth g q hm hq β s)⟩


private theorem finite_norm_bound {L X : Type*} [Fintype L] [SeminormedAddCommGroup X]
    (x : X) (ys : L → X) (he : x = ∑ j, ys j) (K : L → ℝ) (M N : ℝ)
    (hb : ∀ j, ‖ys j‖ ≤ K j*M*N) : ‖x‖ ≤ (∑ j, K j)*M*N := by
  have h := (norm_sum_le Finset.univ ys).trans (Finset.sum_le_sum fun j _ => hb j)
  exact (congrArg norm he).trans_le (h.trans_eq (by simp only [Finset.sum_mul]))


/-- A genuine uniform coefficient-spinor product bound on BOTH original H1
carriers. The coefficient has the unchanged original real H4 norm. All finite
charts and constants are produced before either variable input. -/
theorem exists_uniform_variation_H1_joint_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (positiveVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (negativeVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  classical
  let np : SmoothRealOneForm (I := I) (M := M) → ℝ := fun β =>
    originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β)
  let sp : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let sn : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ β,
    (∀ s, sn (positiveVariationSmooth g q hm hq β s) ≤ K*np β*sp s) ∧
    (∀ s, sp (negativeVariationSmooth g q hm hq β s) ≤ K*np β*sn s)
  obtain ⟨L,hL,χ,c,η,Zp,Zm,hc,hC,_hQ,hη,_hηK,hηc,_hηC,hηQ,_hone,_hrange,hZp,hZpc,hZm,hZmc,hlaws⟩ :=
    FiniteMixedFrameFields4.exists_finite_mixed_fields (C := C) g Q q hm hq
  have hp (j : L) := positive_local_H1_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zp j) (hZp j) (hZpc j) (fun β => (hlaws j β).1)
  have hn (j : L) := negative_local_H1_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zm j) (hZm j) (hZmc j) (fun β => (hlaws j β).2)
  let P : L → ℝ := fun j => (hp j).choose
  let N : L → ℝ := fun j => (hn j).choose
  have hP : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ => (hp j).choose_spec.1
  have hN : 0 ≤ ∑ j, N j := Finset.sum_nonneg fun j _ => (hn j).choose_spec.1
  refine ⟨(∑ j, P j)+(∑ j, N j),add_nonneg hP hN,?_⟩
  intro β
  constructor
  · intro s
    let out := positiveVariationSmooth g q hm hq β s
    let parts : L → NegativeSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee P
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hp j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _)) (norm_nonneg _))
  · intro s
    let out := negativeVariationSmooth g q hm hq β s
    let parts : L → PositiveSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee N
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hn j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP) (norm_nonneg _)) (norm_nonneg _))

/-- A genuine uniform coefficient-spinor product bound on BOTH original H2
carriers. The coefficient has the unchanged original real H4 norm. All finite
charts and constants are produced before either variable input. -/
theorem exists_uniform_variation_H2_joint_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (positiveVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (negativeVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  classical
  let np : SmoothRealOneForm (I := I) (M := M) → ℝ := fun β =>
    originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β)
  let sp : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let sn : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ β,
    (∀ s, sn (positiveVariationSmooth g q hm hq β s) ≤ K*np β*sp s) ∧
    (∀ s, sp (negativeVariationSmooth g q hm hq β s) ≤ K*np β*sn s)
  obtain ⟨L,hL,χ,c,η,Zp,Zm,hc,hC,_hQ,hη,_hηK,hηc,_hηC,hηQ,_hone,_hrange,hZp,hZpc,hZm,hZmc,hlaws⟩ :=
    FiniteMixedFrameFields4.exists_finite_mixed_fields (C := C) g Q q hm hq
  have hp (j : L) := positive_local_H2_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zp j) (hZp j) (hZpc j) (fun β => (hlaws j β).1)
  have hn (j : L) := negative_local_H2_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zm j) (hZm j) (hZmc j) (fun β => (hlaws j β).2)
  let P : L → ℝ := fun j => (hp j).choose
  let N : L → ℝ := fun j => (hn j).choose
  have hP : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ => (hp j).choose_spec.1
  have hN : 0 ≤ ∑ j, N j := Finset.sum_nonneg fun j _ => (hn j).choose_spec.1
  refine ⟨(∑ j, P j)+(∑ j, N j),add_nonneg hP hN,?_⟩
  intro β
  constructor
  · intro s
    let out := positiveVariationSmooth g q hm hq β s
    let parts : L → NegativeSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee P
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hp j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _)) (norm_nonneg _))
  · intro s
    let out := negativeVariationSmooth g q hm hq β s
    let parts : L → PositiveSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee N
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hn j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP) (norm_nonneg _)) (norm_nonneg _))

/-- A genuine uniform coefficient-spinor product bound on BOTH original H3
carriers. The coefficient has the unchanged original real H4 norm. All finite
charts and constants are produced before either variable input. -/
theorem exists_uniform_variation_H3_joint_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (positiveVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (negativeVariationSmooth g q hm hq β s)‖ ≤
        K * originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β) *
          ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  classical
  let np : SmoothRealOneForm (I := I) (M := M) → ℝ := fun β =>
    originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β)
  let sp : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let sn : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ β,
    (∀ s, sn (positiveVariationSmooth g q hm hq β s) ≤ K*np β*sp s) ∧
    (∀ s, sp (negativeVariationSmooth g q hm hq β s) ≤ K*np β*sn s)
  obtain ⟨L,hL,χ,c,η,Zp,Zm,hc,hC,_hQ,hη,_hηK,hηc,_hηC,hηQ,_hone,_hrange,hZp,hZpc,hZm,hZmc,hlaws⟩ :=
    FiniteMixedFrameFields4.exists_finite_mixed_fields (C := C) g Q q hm hq
  have hp (j : L) := positive_local_H3_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zp j) (hZp j) (hZpc j) (fun β => (hlaws j β).1)
  have hn (j : L) := negative_local_H3_bound (C := C) g q hm hq ρ a b ha hb
    (c j) (c j) (χ j) (hc j) (hC j) Q σ aQ bQ hQa hQb (c j) (η j) (hη j) (hηc j) (hηQ j)
    (Zm j) (hZm j) (hZmc j) (fun β => (hlaws j β).2)
  let P : L → ℝ := fun j => (hp j).choose
  let N : L → ℝ := fun j => (hn j).choose
  have hP : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ => (hp j).choose_spec.1
  have hN : 0 ≤ ∑ j, N j := Finset.sum_nonneg fun j _ => (hn j).choose_spec.1
  refine ⟨(∑ j, P j)+(∑ j, N j),add_nonneg hP hN,?_⟩
  intro β
  constructor
  · intro s
    let out := positiveVariationSmooth g q hm hq β s
    let parts : L → NegativeSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee P
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hp j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _)) (norm_nonneg _))
  · intro s
    let out := negativeVariationSmooth g q hm hq β s
    let parts : L → PositiveSmoothL2 C g :=
      fun j => smoothMultiplier I (riemannianVolumeMeasure I M g) (χ j).contMDiff out
    let e := HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    have he : (∑ j, parts j) = out := by
      change (∑ j, χ j • toSection I (riemannianVolumeMeasure I M g) out :
        ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) = toSection I _ out
      exact DiracChartEstimate4.sum_partition_smul χ (toSection I _ out)
    have hee : e out = ∑ j, e (parts j) :=
      (congrArg e he).symm.trans (map_sum e parts Finset.univ)
    have hbnd := finite_norm_bound (e out) (fun j => e (parts j)) hee N
      (originalSmoothH4Size Q σ aQ bQ hQa hQb (Q.fromRealForm β))
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
      (fun j => (hn j).choose_spec.2 β s)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP) (norm_nonneg _)) (norm_nonneg _))

end IndexTheory.Index.Spin4.VariationFiniteProduct4
