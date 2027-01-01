/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.NestedProjection
import HarmonicMaps.Analysis.Calculus.PositiveScale
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# One chosen covering family for Reifenberg scales and projections

The data record retains the actual covering centers and scalar cutoffs.
It contains no projection estimates or image/manifold conclusions. Existence
uses finite smooth covers of the geometric sublevel sets of the stopping
function. The same cutoffs supply both the scale and the projection.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual finite covers and nested cutoffs of the stopping sublevel sets,
with uniform first and second aggregate derivative budgets. -/
structure CutoffData (c : E → ℝ) (M₁ M₂ : ℝ≥0) where
  centers : ℕ → Finset E
  weight : ℕ → E → E → ℝ
  cutoff : ℕ → E → ℝ
  center_mem : ∀ β, ∀ a ∈ centers β,
    a ∈ ball (0 : E) 1 ∧ c a ≤ 2 * (1 / 1000 : ℝ) ^ β
  cover : ∀ β, ∀ x ∈ ball (0 : E) 1, c x ≤ 2 * (1 / 1000 : ℝ) ^ β →
    ∃ a ∈ centers β, dist x a ≤ (2 * (1 / 1000 : ℝ) ^ β / 1000) / 5
  weight_smooth : ∀ β, ∀ a ∈ centers β, ContDiff ℝ ∞ (weight β a)
  weight_support : ∀ β, ∀ a ∈ centers β, tsupport (weight β a) ⊆
    closedBall a (4 * (2 * (1 / 1000 : ℝ) ^ β / 1000))
  weight_nonneg : ∀ β, ∀ a ∈ centers β, ∀ x, 0 ≤ weight β a x
  sum_weight : ∀ β x, (∑ a ∈ centers β, weight β a x) = cutoff β x
  cutoff_smooth : ∀ β, ContDiff ℝ ∞ (cutoff β)
  cutoff_range : ∀ β x, cutoff β x ∈ Icc (0 : ℝ) 1
  cutoff_support : ∀ β, tsupport (cutoff β) ⊆
    ⋃ a ∈ ball (0 : E) 1 ∩ {a | c a ≤ 2 * (1 / 1000 : ℝ) ^ β},
      closedBall a (4 * (2 * (1 / 1000 : ℝ) ^ β / 1000))
  cutoff_core : ∀ β, ∀ x ∈ ball (0 : E) 1, c x ≤ 2 * (1 / 1000 : ℝ) ^ β →
    cutoff β =ᶠ[nhds x] (fun _ => 1)
  cutoff_full : ∀ β x, (∃ a ∈ centers β,
    dist x a < 3 * (2 * (1 / 1000 : ℝ) ^ β / 1000)) → cutoff β x = 1
  nesting : ∀ β x, x ∈ tsupport (cutoff (β + 1)) → cutoff β =ᶠ[nhds x] (fun _ => 1)
  gradient_bound : ∀ β x, (2 * (1 / 1000 : ℝ) ^ β / 1000) *
    ‖fderiv ℝ (cutoff β) x‖ ≤ (M₁ : ℝ)
  weight_budget : ∀ β x,
    (2 * (1 / 1000 : ℝ) ^ β / 1000) *
      (∑ a ∈ centers β, ‖fderiv ℝ (weight β a) x‖) ≤ (M₁ : ℝ) ∧
    (2 * (1 / 1000 : ℝ) ^ β / 1000) ^ 2 *
      (∑ a ∈ centers β, ‖fderiv ℝ (fderiv ℝ (weight β a)) x‖) ≤ (M₂ : ℝ)

/-- The constants depend only on the ambient finite-dimensional space, and
the same chosen data serve every finite stage. -/
theorem exists_cutoffData [FiniteDimensional ℝ E] : ∃ M₁ M₂ : ℝ≥0, ∀ c : E → ℝ,
    Nonempty (CutoffData c M₁ M₂) := by
  classical
  obtain ⟨_N, M₁, M₂, h⟩ := exists_nested_smooth_cutoff_covers (E := E)
  refine ⟨M₁, M₂, ?_⟩
  intro c
  let A : ℕ → Set E := fun β => ball (0 : E) 1 ∩ {a | c a ≤ 2 * (1 / 1000 : ℝ) ^ β}
  let r : ℕ → ℝ := fun β => 2 * (1 / 1000 : ℝ) ^ β / 1000
  have hA (β : ℕ) : TotallyBounded (A β) :=
    (isCompact_closedBall (0 : E) 1).totallyBounded.subset
      (fun _ hx => ball_subset_closedBall hx.1)
  have hmono (β : ℕ) : A (β + 1) ⊆ A β := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change c x ≤ 2 * (1 / 1000 : ℝ) ^ β
    have hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ (β + 1) := hx.2
    apply hcx.trans
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) β]
  obtain ⟨S, hS⟩ := h A hA hmono r (fun _ => by dsimp [r]; positivity)
    (fun β => by dsimp [r]; rw [pow_succ]; linarith)
  choose s φ hs hc _hsep _hover hφ _hsub hfull hbudget heq using fun β => (hS β).2
  refine ⟨{
    centers := s
    weight := φ
    cutoff := S
    center_mem := hs
    cover := fun β x hx hcx => hc β x ⟨hx, hcx⟩
    weight_smooth := fun β a ha => (hφ β a ha).1
    weight_support := fun β a ha => (hφ β a ha).2.1
    weight_nonneg := fun β a ha => (hφ β a ha).2.2
    sum_weight := fun β x => by rw [heq]
    cutoff_smooth := fun β => (hS β).1.1
    cutoff_range := fun β => (hS β).1.2.2.1
    cutoff_support := fun β => (hS β).1.2.2.2.1
    cutoff_core := fun β x hx hcx => (hS β).1.2.2.2.2.1 x ⟨hx, hcx⟩
    cutoff_full := fun β x hx => by rw [heq]; exact hfull β x hx
    nesting := fun β => (hS β).1.2.2.2.2.2.1
    gradient_bound := fun β x => ((hS β).1.2.2.2.2.2.2 x).1
    weight_budget := hbudget
  }⟩

namespace CutoffData
variable {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)

theorem center_core (β : ℕ) {a : E} (ha : a ∈ d.centers β) : d.cutoff β a = 1 :=
  (d.cutoff_core β a (d.center_mem β a ha).1 (d.center_mem β a ha).2).eq_of_nhds

/-- Every actual cutoff has closed support in a fixed bounded ambient ball. -/
theorem cutoff_tsupport_subset_ball (n : ℕ) : tsupport (d.cutoff n) ⊆ ball (0 : E) 2 := by
  intro z hz
  have h := d.cutoff_support n hz
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at h
  obtain ⟨a, ⟨ha, _hca⟩, hza⟩ := h
  have hpow : (1 / 1000 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : dist z a ≤ 4 * (2 * (1 / 1000 : ℝ) ^ n / 1000) := hza
  have ha0 : dist a 0 < 1 := ha
  have ht := dist_triangle z a 0
  change dist z 0 < 2
  linarith

/-- Full coverage at the terminal level makes the scale exactly its floor. -/
theorem scale_eq_of_cutoff_eq_one (n : ℕ) {x : E} (hx : d.cutoff n x = 1) :
    partitionScale d.cutoff n x = 2 * (1 / 1000 : ℝ) ^ n := by
  have hone (i : ℕ) (hi : i ≤ n) : d.cutoff i x = 1 := by
    apply le_antisymm (d.cutoff_range i x).2
    rw [← hx]
    exact antitone_of_nested_cutoffs d.cutoff_range d.nesting x hi
  unfold partitionScale
  rw [nestedCutoffScale_eq_of_cutoffs_eq _ _ _ _ 1 hone]
  simp only [sub_self, mul_zero, zero_add, mul_one]
  rw [pow_succ]
  ring

/-- The next active closed support has a uniform halo inside the current
full-coverage region. This quantitative margin is stronger than germ nesting. -/
theorem cutoff_eq_one_on_ball_of_mem_next_tsupport (n : ℕ) {z : E}
    (hz : z ∈ tsupport (d.cutoff (n + 1))) :
    EqOn (d.cutoff n) (fun _ => 1) (ball z (2 * (2 * (1 / 1000 : ℝ) ^ n / 1000))) := by
  have h := d.cutoff_support (n + 1) hz
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at h
  obtain ⟨b, ⟨hb, hcb⟩, hzb⟩ := h
  have hp : 0 < (1 / 1000 : ℝ) ^ n := by positivity
  have hcbn : c b ≤ 2 * (1 / 1000 : ℝ) ^ n := by
    rw [pow_succ] at hcb
    linarith
  obtain ⟨a, ha, hba⟩ := d.cover n b hb hcbn
  intro w hw
  apply d.cutoff_full n w
  refine ⟨a, ha, ?_⟩
  have hzbd : dist z b ≤ 4 * (2 * (1 / 1000 : ℝ) ^ (n + 1) / 1000) := hzb
  have hwzd : dist w z < 2 * (2 * (1 / 1000 : ℝ) ^ n / 1000) := hw
  have ht₁ := dist_triangle w z b
  have ht₂ := dist_triangle w b a
  rw [pow_succ] at hzbd
  linarith

/-- The chosen scale retains its positive floor, uniform gradient bound,
original admissible centers, and stage monotonicity. -/
theorem scale_properties (hL : LipschitzOnWith 10 c (ball (0 : E) 1))
    (hc : ∀ x ∈ ball (0 : E) 1, c x < 2) (n : ℕ) :
    ContDiff ℝ ∞ (partitionScale d.cutoff n) ∧
    (∀ x, partitionScale d.cutoff n x ∈ Icc (2 * (1 / 1000 : ℝ) ^ n) 2000) ∧
    (∀ x, ‖fderiv ℝ (partitionScale d.cutoff n) x‖ ≤ 1000000 * (M₁ : ℝ)) ∧
    (∀ x, partitionScale d.cutoff n x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ partitionScale d.cutoff n x ∧ dist x y ≤ partitionScale d.cutoff n x / 250) ∧
    (∀ x, partitionScale d.cutoff (n + 1) x ≤ partitionScale d.cutoff n x) := by
  have h := nestedCutoffScale_properties_on_sublevels (ball (0 : E) 1) c 10 hL 2
    (by norm_num) hc d.cutoff M₁ d.cutoff_smooth d.cutoff_range d.cutoff_support
    (fun β x hx hcx => (d.cutoff_core β x hx hcx).eq_of_nhds) d.nesting d.gradient_bound
  have heq : (fun β : ℕ => 1000 * (2 * (1 / 1000 : ℝ) ^ β)) =
      (fun β => 2000 * (1 / 1000 : ℝ) ^ β) := by funext β; ring
  dsimp only at h
  rw [heq] at h
  have hn := h n
  norm_num only [show (1000 : ℝ) * 2 = 2000 by norm_num] at hn
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2⟩

variable {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}

theorem original_center (hF : IsReifenbergSubspaceFamily k δ c L) (n : ℕ) (x : E)
    (hx : partitionScale d.cutoff n x < 2000) :
    ∃ y ∈ ball (0 : E) 1, c y ≤ partitionScale d.cutoff n x ∧
      dist x y ≤ partitionScale d.cutoff n x / 250 :=
  (d.scale_properties hF.cutoff_lipschitz (fun y hy => (hF.cutoff_bounds y hy).2) n).2.2.2.1 x hx

/-- The actual global finite projection, with all plane nonemptiness proved
from the original family and the same chosen covering cutoffs. -/
def projection [FiniteDimensional ℝ E]
    (hF : IsReifenbergSubspaceFamily k δ c L) (n : ℕ) : E → E :=
  letI : ∀ i : Option (Σ β : Fin (n + 1), ↥(d.centers β)),
      Nonempty (extendedPlane c L (partitionScale d.cutoff n)
        (partitionQuery d.centers n i).1 (partitionQuery d.centers n i).2) :=
    fun i => hF.extendedPlane_nonempty (d.original_center hF n)
      (partitionQuery_admissible d.cutoff_range
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting) (fun β _ ha => d.center_core β ha)
        n i).1
      (partitionQuery_admissible d.cutoff_range
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting) (fun β _ ha => d.center_core β ha)
        n i).2
  partitionProjection c L d.cutoff d.centers d.weight n

theorem projection_contDiff [FiniteDimensional ℝ E]
    (hF : IsReifenbergSubspaceFamily k δ c L) (n : ℕ) :
    ContDiff ℝ ∞ (d.projection hF n) := by
  let Q (i : Option (Σ β : Fin (n + 1), ↥(d.centers β))) :=
    extendedPlane c L (partitionScale d.cutoff n)
      (partitionQuery d.centers n i).1 (partitionQuery d.centers n i).2
  let : ∀ i, Nonempty (Q i) := fun i => hF.extendedPlane_nonempty (d.original_center hF n)
    (partitionQuery_admissible d.cutoff_range (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
      (fun β a ha => d.center_core β (a := a) ha) n i).1
    (partitionQuery_admissible d.cutoff_range (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
      (fun β a ha => d.center_core β (a := a) ha) n i).2
  unfold projection partitionProjection
  apply ContDiff.sum
  intro i _hi
  exact (contDiff_nestedCutoffPartition d.weight_smooth d.cutoff_smooth n i).smul
    ((Q i).subtypeA.comp (orthogonalProjection (Q i))).contDiff

/-- Applying the interpolation theorem to the cutoffs actually constructed
from the stopping sublevels leaves no independent scale or query premises. -/
theorem projection_bounds [FiniteDimensional ℝ E] (hF : IsReifenbergSubspaceFamily k δ c L)
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    let R := partitionScale d.cutoff n x
    letI : Nonempty (extendedPlane c L (partitionScale d.cutoff n) x R) :=
      hF.extendedPlane_nonempty (d.original_center hF n)
        ((by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
          (partitionScale_mem_Icc (fun i => d.cutoff_range i x)
            (antitone_of_nested_cutoffs d.cutoff_range d.nesting x) n).1) le_rfl
    let P := extendedPlane c L (partitionScale d.cutoff n) x R
    let e := (coherenceError (ball 0 1) c L x (2 * R) (10 ^ 7)).toReal
    let B₁ := 2002000000 * (M₁ : ℝ)
    let B₂ := 2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2)
    ContDiff ℝ 2 (d.projection hF n) ∧
      ‖d.projection hF n x - (orthogonalProjection P x : E)‖ ≤ 32 * e * R ∧
      ‖fderiv ℝ (d.projection hF n) x - P.direction.starProjection‖ ≤ (1 + B₁) * (32 * e) ∧
      R * ‖fderiv ℝ (fderiv ℝ (d.projection hF n)) x‖ ≤ (2 * B₁ + B₂) * (32 * e) := by
  have h := hF.partitionProjection_bounds hδ
    (fun β a ha => (d.weight_smooth β a ha).of_le (by norm_num)) d.weight_nonneg
    d.sum_weight d.cutoff_range d.nesting d.weight_support (fun β a ha => d.center_core β ha)
    d.weight_budget n (d.original_center hF n) hx
    (d.cutoff_core 0 x hx (by simpa using (hF.cutoff_bounds x hx).2.le))
  dsimp only at h ⊢
  unfold projection
  exact h

end CutoffData
end Reifenberg
