/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCover

/-! # Disjoint measurable graph pieces with bounded multiplicity -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A disjoint Borel partition on the same compact neighborhood. The
parameter sets lie in one compact set with bounded pointwise multiplicity. -/
def nativeDiscMarkingPartition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  ∃ (j N : ℕ) (K t : Set E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    ∃ (O V : t → Set E) (W B : t → Set D) (G : t → D → E) (P : t → E → D) (C : Set D),
      IsCompact C ∧ (⋃ a, V a) = K ∩ S ∧ Pairwise (fun a b => Disjoint (V a) (V b)) ∧
      (∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        Measurable (G a) ∧ Measurable (P a) ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (P a) z) ∧
        (∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ ‖fderiv ℂ (G a) b‖ ≤ 3 ∧ P a (G a b) = b) ∧
        MeasurableSet (V a) ∧ V a ⊆ O a ∧ MeasurableSet (B a) ∧
        B a = W a ∩ G a ⁻¹' V a ∧ B a ⊆ C) ∧
      ∀ b : D, {a | b ∈ B a}.Finite ∧ {a | b ∈ B a}.ncard ≤ N

/-- Assign each point to exactly one of the overlapping graphs. -/
def nativeDiscMarkingPartitionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingSheetCover S U x → nativeDiscMarkingPartition S U x

private lemma first_sheet {F ι : Type*} [MeasurableSpace F] [Countable ι] (R : Set F)
    (O : ι → Set F) (hcov : R ⊆ ⋃ a, O a) (hm : ∀ a, MeasurableSet (R ∩ O a)) :
    ∃ V : ι → Set F, (⋃ a, V a) = R ∧ Pairwise (fun a b => Disjoint (V a) (V b)) ∧
      ∀ a, MeasurableSet (V a) ∧ V a ⊆ O a := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat ι
  let V (a : ι) := (R ∩ O a) \ (⋃ b : ι, ⋃ _h : n b < n a, R ∩ O b)
  have hmin {a z} (h : z ∈ V a) {b} (hb : z ∈ O b) : n a ≤ n b := by
    apply le_of_not_gt
    exact fun hlt => h.2 (mem_iUnion₂.mpr ⟨b, hlt, h.1.1, hb⟩)
  refine ⟨V, ?_, ?_, ?_⟩
  · apply Subset.antisymm (iUnion_subset fun a _ h => h.1.1)
    intro z hz
    obtain ⟨a, ha⟩ := exists_minimalFor_of_wellFoundedLT (fun a => z ∈ O a) n
      (mem_iUnion.mp (hcov hz))
    refine mem_iUnion.mpr ⟨a, ⟨hz, ha.1⟩, ?_⟩
    intro h
    obtain ⟨b, hb, _, ho⟩ := mem_iUnion₂.mp h
    exact hb.not_ge (ha.le ho)
  · intro a b hab
    exact disjoint_left.mpr fun _ h k =>
      hab (hn (le_antisymm (hmin h k.1.2) (hmin k h.1.2)))
  · intro a
    exact ⟨(hm a).diff (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hm b),
      fun _ h => h.1.2⟩

private lemma count_active {F D ι : Type*} {m N : ℕ} (i : ι → Fin m) (W : ι → Set D)
    (G : ι → D → F) (V : ι → Set F) (hd : Pairwise (fun a b => Disjoint (V a) (V b)))
    (hcnt : ∀ l (b : D) (B : Set F),
      (∀ z ∈ B, ∃ a, i a = l ∧ b ∈ W a ∧ G a b = z) → B.Finite ∧ B.ncard ≤ N)
    (b : D) (A : Set ι) (h : ∀ a ∈ A, b ∈ W a ∧ G a b ∈ V a) :
    A.Finite ∧ A.ncard ≤ m * N := by
  let R := fun l => {z | ∃ a, i a = l ∧ b ∈ W a ∧ G a b = z}
  have hs (l) := hcnt l b (R l) (fun _ hz => hz)
  have hf := finite_iUnion fun l => (hs l).1
  have hm : MapsTo (fun a => G a b) A (⋃ l, R l) :=
    fun a ha => mem_iUnion.mpr ⟨i a, a, rfl, (h a ha).1, rfl⟩
  have hi : InjOn (fun a => G a b) A := by
    intro a ha c hc he
    change G a b = G c b at he
    by_contra hne
    exact disjoint_left.mp (hd hne) (h a ha).2 (he.symm ▸ (h c hc).2)
  refine ⟨hf.of_injOn hm hi, (ncard_le_ncard_of_injOn _ hm hi hf).trans ?_⟩
  apply (ncard_iUnion_le_of_fintype R).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun l _ => (hs l).2

private lemma extend_chart {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [MeasurableSpace F] [BorelSpace F] (W : Set D) (G : D → F)
    (ho : IsOpen W) (hg : ∀ b ∈ W, ContDiffAt ℂ 2 G b) :
    ∃ H : D → F, Measurable H ∧ ∀ b ∈ W, H b = G b ∧ ContDiffAt ℂ 2 H b ∧
      fderiv ℂ H b = fderiv ℂ G b := by
  classical
  have hc : ContinuousOn G W := fun b hb => (hg b hb).continuousAt.continuousWithinAt
  let H := W.piecewise G (fun _ => 0)
  refine ⟨H, hc.measurable_piecewise continuousOn_const ho.measurableSet, ?_⟩
  intro b hb
  have he : H =ᶠ[𝓝 b] G := by
    filter_upwards [ho.mem_nhds hb] with w hw
    simp [H, hw]
  exact ⟨he.eq_of_nhds, (hg b hb).congr_of_eventuallyEq he, he.fderiv_eq⟩

/-- Disjointize in the ambient chart before counting parameter
domains. The open charts themselves are retained for changes of variables. -/
theorem native_disc_marking_partition : nativeDiscMarkingPartitionContract := by
  classical
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨j, m, N, p, K, hj, hk, hu, hx, hp, t, i, O, W, G, ht, hc, hs, hn⟩ := h
  let D := EuclideanSpace ℂ (Fin j)
  let : Countable t := ht.to_subtype
  have hW (a) := (hs a).2.1
  have hG (a) := (hs a).2.2.2.2
  have hGO (a) {b} (hb : b ∈ W a) : G a b ∈ O a := by
    have hh : G a b ∈ S ∩ O a := by
      rw [← (hs a).2.2.1]
      exact ⟨b, hb, rfl⟩
    exact hh.2
  have hms (a) : MeasurableSet ((K ∩ S) ∩ O a) := by
    rw [inter_assoc, ← (hs a).2.2.1]
    apply hk.measurableSet.inter
    apply (hW a).measurableSet.image_of_continuousOn_injOn
    · exact fun b hb => (hG a b hb).1.continuousAt.continuousWithinAt
    intro b hb c hc' he
    exact (hG a b hb).2.2.symm.trans ((congrArg (p (i a)) he).trans (hG a c hc').2.2)
  obtain ⟨V, hv, hd, hm⟩ := first_sheet _ _ hc hms
  choose H hH he using fun a => extend_chart (W a) (G a) (hW a) fun b hb => (hG a b hb).1
  choose P hP he' using fun a =>
    extend_chart (O a) (p (i a)) (hs a).1 (hs a).2.2.2.1
  let B := fun a => W a ∩ H a ⁻¹' V a
  let C := ⋃ l, p l '' K
  have hC : IsCompact C := isCompact_iUnion fun l => hk.image_of_continuousOn
    fun z hz => (hp l z hz).continuousAt.continuousWithinAt
  refine ⟨j, m * N, K, t, hj, hk, hu, hx, ht, O, V, W, B, H, P, C, hC, hv, hd, ?_, ?_⟩
  · intro a
    refine ⟨(hs a).1, hW a, ?_, hH a, hP a, fun z hz => (he' a z hz).2.1, ?_,
      (hm a).1, (hm a).2, (hW a).measurableSet.inter ((hm a).1.preimage (hH a)), rfl, ?_⟩
    · exact (image_congr fun b hb => (he a b hb).1).trans (hs a).2.2.1
    · intro b hb
      refine ⟨(he a b hb).2.1, ?_, ?_⟩
      · rw [(he a b hb).2.2]
        exact (hG a b hb).2.1
      · rw [(he a b hb).1, (he' a _ (hGO a hb)).1]
        exact (hG a b hb).2.2
    · intro b hb
      have hz : H a b ∈ K ∩ S := hv ▸ mem_iUnion.mpr ⟨a, hb.2⟩
      refine mem_iUnion.mpr ⟨i a, H a b, hz.1, ?_⟩
      rw [(he a b hb.1).1]
      exact (hG a b hb.1).2.2
  intro b
  apply count_active i W G V hd hn b
  intro a ha
  exact ⟨ha.1, (he a b ha.1).1 ▸ (show H a b ∈ V a from ha.2)⟩

end DifferentialGeometry.PDE.RicciFlow
end
