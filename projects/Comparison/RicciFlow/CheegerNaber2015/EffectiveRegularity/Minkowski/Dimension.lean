import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Upper Minkowski dimension through uniform finite covers by metric balls. -/
noncomputable section
open Set
open scoped ENNReal NNReal
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- Uniform external covering estimate at exponent d. The test uses closed balls
of radius r with centers in the ambient space, over all radii 0<r≤1. -/
def HasMinkowskiCoverBound (S : Set X) (d : ℝ) : Prop :=
  ∃ C > 0, ∀ r : ℝ≥0, 0 < r → r ≤ 1 → ∃ F : Finset X, IsCover r S (F : Set X) ∧
    (F.card : ℝ) * (r : ℝ) ^ d ≤ C

/-- Upper Minkowski (upper box-counting) dimension, the infimum of all exponents
admitting a uniform polynomial bound on the number of balls in a cover. -/
def upperMinkowskiDimension (S : Set X) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : HasMinkowskiCoverBound S d), (d : ℝ≥0∞)

/-- The local dimension is the supremum of the dimensions on compact sets. -/
def localUpperMinkowskiDimension (S : Set X) : ℝ≥0∞ :=
  ⨆ (K : Set X) (_ : IsCompact K), upperMinkowskiDimension (S ∩ K)

theorem HasMinkowskiCoverBound.mono {S T : Set X} {d : ℝ}
    (h : HasMinkowskiCoverBound T d) (hST : S ⊆ T) : HasMinkowskiCoverBound S d := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun r hr h1 => ?_⟩
  obtain ⟨F, hf, hc⟩ := H r hr h1
  exact ⟨F, fun _ hx => hf (hST hx), hc⟩

theorem HasMinkowskiCoverBound.union {S T : Set X} {d : ℝ}
    (hS : HasMinkowskiCoverBound S d) (hT : HasMinkowskiCoverBound T d) :
    HasMinkowskiCoverBound (S ∪ T) d := by
  classical
  obtain ⟨A, hA, H⟩ := hS
  obtain ⟨B, hB, G⟩ := hT
  refine ⟨A + B, add_pos hA hB, fun r hr h1 => ?_⟩
  obtain ⟨F, hF, hf⟩ := H r hr h1
  obtain ⟨L, hL, hl⟩ := G r hr h1
  refine ⟨F ∪ L, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, hxa⟩ := hF hx
      exact ⟨a, Finset.mem_union_left _ ha, hxa⟩
    · obtain ⟨a, ha, hxa⟩ := hL hx
      exact ⟨a, Finset.mem_union_right _ ha, hxa⟩
  · have hcard : ((F ∪ L).card : ℝ) ≤ F.card + L.card := by exact_mod_cast Finset.card_union_le F L
    exact (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg r.property _)).trans
      (by rw [add_mul]; exact add_le_add hf hl)

theorem upperMinkowskiDimension_le_of_cover_bounds {S : Set X} {k : ℕ}
    (h : ∀ d : ℝ≥0, (k : ℝ) < d → HasMinkowskiCoverBound S d) :
    upperMinkowskiDimension S ≤ k := by
  by_contra! hn
  obtain ⟨d, hkd, hbad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
  have H := h d (by exact_mod_cast hkd)
  exact hbad.not_ge (iInf_le_of_le d (iInf_le (fun _ : HasMinkowskiCoverBound S d => (d : ℝ≥0∞)) H))

/-- Local polynomial covers on a fixed neighborhood of every point give the same
dimension bound on every compact part of the set. -/
theorem localUpperMinkowskiDimension_le_of_halfBall_covers {S : Set X} {k : ℕ}
    (h : ∀ x : X, ∀ d : ℝ≥0, (k : ℝ) < d →
      HasMinkowskiCoverBound (S ∩ closedBall x (1 / 2 : ℝ)) d) :
    localUpperMinkowskiDimension S ≤ k := by
  classical
  apply iSup_le
  intro K
  apply iSup_le
  intro hK
  apply upperMinkowskiDimension_le_of_cover_bounds
  intro d hdk
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : X => ball x (1 / 2 : ℝ))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩)
  let T (x : X) := S ∩ closedBall x (1 / 2 : ℝ)
  have H (G : Finset X) : HasMinkowskiCoverBound (⋃ x ∈ G, T x) d := by
    induction G using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨1, zero_lt_one, fun _ _ _ => ⟨∅, IsCover.empty, by simp⟩⟩
    | insert x G _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h x d hdk).union ih
  apply (H F).mono
  intro y hy
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hF hy.2)
  obtain ⟨hxF, hyx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxF, hy.1, ball_subset_closedBall hyx⟩⟩

end Metric
