import IndexTheory.Index.OrderedThirdMorrey
import IndexTheory.Index.SpinorH3ChartDerivatives4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.H3SupBound4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2 HermitianSectionH3 OrderedThirdMorrey
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  [I.Boundaryless] [CompactSpace M]
  (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (ha : tsupport χ ⊆ (chartAt H a).source)
  (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))

include hχ ha hb in
/-- The genuine ordered third L2 coordinates of an actual positive cutoff
control its pointwise norm with one constant before all smooth sections. -/
theorem positive_actual_ordered_third_sup_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber),
      ∀ x, ‖chartCoordinatesLinear I a b χ s x‖ ≤
        A * ∑ i : Fin (Module.finrank ℝ E4), ∑ j : Fin (Module.finrank ℝ E4),
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  have hk : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk ha).1
    simpa only [K, Set.image_image] using hh.image toEuclidean.continuous
  obtain ⟨A,hA,hAll⟩ := exists_uniform_sup_le_ordered_third_L2
    (by simp : Module.finrank ℝ E4 = 4) K hK positiveSpinors
  refine ⟨A,hA,fun s => ?_⟩
  exact hAll (chartCoordinatesLinear I a b χ s)
    (chartCoordinates_contDiff I a b hχ ha hb s)
    (pushed_tsupport_subset I a hk ha (cutoffCoordinates_tsupport I b χ s))
    (fun i j k => thirdDerivativeCoordinates_memLp I a b hχ ha hb s (dirs k) (dirs i) (dirs j))

include hχ ha hb in
/-- The genuine ordered third L2 coordinates of an actual negative cutoff
control its pointwise norm with one constant before all smooth sections. -/
theorem negative_actual_ordered_third_sup_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber),
      ∀ x, ‖chartCoordinatesLinear I a b χ s x‖ ≤
        A * ∑ i : Fin (Module.finrank ℝ E4), ∑ j : Fin (Module.finrank ℝ E4),
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  have hk : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk ha).1
    simpa only [K, Set.image_image] using hh.image toEuclidean.continuous
  obtain ⟨A,hA,hAll⟩ := exists_uniform_sup_le_ordered_third_L2
    (by simp : Module.finrank ℝ E4 = 4) K hK negativeSpinors
  refine ⟨A,hA,fun s => ?_⟩
  exact hAll (chartCoordinatesLinear I a b χ s)
    (chartCoordinates_contDiff I a b hχ ha hb s)
    (pushed_tsupport_subset I a hk ha (cutoffCoordinates_tsupport I b χ s))
    (fun i j k => thirdDerivativeCoordinates_memLp I a b hχ ha hb s (dirs k) (dirs i) (dirs j))


set_option backward.isDefEq.respectTransparency true
open HermitianSectionL2 WeakDirac4 H3ChartDerivatives4
variable (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b₀ j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem triple_sum_control {D : Type*} [Fintype D]
    (w B : D → D → D → ℝ) (n : ℝ) (h : ∀ i j k, w i j k ≤ B i j k * n) :
    (∑ i, ∑ j, ∑ k, w i j k) ≤ (∑ i, ∑ j, ∑ k, B i j k) * n := by
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h i j k
  simpa only [← Finset.sum_mul] using hh

private theorem combine_control (x w n A C T : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hn : 0 ≤ n) (hx : x ≤ A * w) (hw : w ≤ T * n) :
    x ≤ (A+C)*T*n := by
  have h := hx.trans (mul_le_mul_of_nonneg_left hw hA)
  calc
    x ≤ A*(T*n) := h
    _ = A*T*n := (mul_assoc _ _ _).symm
    _ ≤ (A+C)*T*n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hT) hn

private theorem paired_finite_bound {D S T X : Type*} [Fintype D]
    (p : S → X → ℝ) (n : T → X → ℝ) (np : S → ℝ) (nn : T → ℝ)
    (dp : D → D → D → S → ℝ) (dn : D → D → D → T → ℝ)
    (hp0 : ∀ s, 0 ≤ np s) (hn0 : ∀ s, 0 ≤ nn s)
    (P N : ℝ) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hp : ∀ s x, p s x ≤ P * ∑ i, ∑ j, ∑ k, dp i j k s)
    (hn : ∀ s x, n s x ≤ N * ∑ i, ∑ j, ∑ k, dn i j k s)
    (hb : ∀ i j k, ∃ B : ℝ, 0 ≤ B ∧
      (∀ s, dp i j k s ≤ B * np s) ∧ (∀ s, dn i j k s ≤ B * nn s)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s x, p s x ≤ K * np s) ∧
      (∀ s x, n s x ≤ K * nn s) := by
  classical
  choose B hB hBp hBn using hb
  let L := ∑ i, ∑ j, ∑ k, B i j k
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hB i j k
  refine ⟨(P+N)*L,mul_nonneg (add_nonneg hP hN) hL,?_,?_⟩
  · intro s x
    exact combine_control _ _ _ P N L hP hN hL (hp0 s) (hp s x)
      (triple_sum_control _ _ _ (fun i j k => hBp i j k s))
  · intro s x
    have h := combine_control _ _ _ N P L hN hP hL (hn0 s) (hn s x)
      (triple_sum_control _ _ _ (fun i j k => hBn i j k s))
    have he (v : ℝ) : (N+P)*L*v = (P+N)*L*v := by rw [add_comm N P]
    exact h.trans_eq (he _)

private theorem paired_finite_bound_of_exists {D S T X : Type*} [Fintype D]
    (p : S → X → ℝ) (n : T → X → ℝ) (np : S → ℝ) (nn : T → ℝ)
    (dp : D → D → D → S → ℝ) (dn : D → D → D → T → ℝ)
    (hp0 : ∀ s, 0 ≤ np s) (hn0 : ∀ s, 0 ≤ nn s)
    (hp : ∃ P : ℝ, 0 ≤ P ∧ ∀ s x, p s x ≤ P * ∑ i, ∑ j, ∑ k, dp i j k s)
    (hn : ∃ N : ℝ, 0 ≤ N ∧ ∀ s x, n s x ≤ N * ∑ i, ∑ j, ∑ k, dn i j k s)
    (hb : ∀ i j k, ∃ B : ℝ, 0 ≤ B ∧
      (∀ s, dp i j k s ≤ B * np s) ∧ (∀ s, dn i j k s ≤ B * nn s)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s x, p s x ≤ K * np s) ∧
      (∀ s x, n s x ≤ K * nn s) := by
  obtain ⟨P,hP,hp⟩ := hp
  obtain ⟨N,hN,hn⟩ := hn
  exact paired_finite_bound p n np nn dp dn hp0 hn0 P N hP hN hp hn hb

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
include hχ ha hb q hm hq in
/-- One constant before both actual smooth chiral families controls arbitrary
cutoff pointwise values by the SAME original H3 norm. The finite ordered
third-coordinate bounds are already proved for spinors; this theorem does
not transplant those bounds to the cotangent coefficient bundle. -/
theorem exists_actual_cutoff_sup_le_H3 :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g, ∀ x,
        ‖chartCoordinatesLinear I a b χ (toSection (F := positiveSpinors) (V := C.positiveCore.Fiber) I _ s) x‖ ≤
          K * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ s‖) ∧
      (∀ s : NegativeSmoothL2 C g, ∀ x,
        ‖chartCoordinatesLinear I a b χ (toSection (F := negativeSpinors) (V := C.negativeCore.Fiber) I _ s) x‖ ≤
          K * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ s‖) := by
  exact paired_finite_bound_of_exists
    (fun s : PositiveSmoothL2 C g => fun x => ‖chartCoordinatesLinear I a b χ (toSection I _ s) x‖)
    (fun s : NegativeSmoothL2 C g => fun x => ‖chartCoordinatesLinear I a b χ (toSection I _ s) x‖)
    (fun s : PositiveSmoothL2 C g => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a₀ b₀ ha₀ hb₀ s‖)
    (fun s : NegativeSmoothL2 C g => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a₀ b₀ ha₀ hb₀ s‖)
    (fun i j k (s : PositiveSmoothL2 C g) => ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) (toSection I _ s)‖)
    (fun i j k (s : NegativeSmoothL2 C g) => ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) (toSection I _ s)‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (positive_actual_ordered_third_sup_bound C a b hχ ha hb)
    (negative_actual_ordered_third_sup_bound C a b hχ ha hb)
    (fun i j k => exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C) g q hm hq
      ρ a₀ b₀ ha₀ hb₀ a b (⟨χ,hχ⟩ : C^∞⟮I, M; ℝ⟯) ha hb (dirs k) (dirs i) (dirs j))

end IndexTheory.Index.Spin4.H3SupBound4
