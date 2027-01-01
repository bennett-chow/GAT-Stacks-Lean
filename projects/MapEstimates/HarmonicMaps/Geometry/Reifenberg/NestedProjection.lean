/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffFamily
import HarmonicMaps.Analysis.Calculus.NestedCutoffGeometry
import HarmonicMaps.Geometry.Reifenberg.WeightedProjectionSupport

/-!
# The actual projection associated to a finite Reifenberg partition

The terminal cutoff is numbered `n`; the book's stage `α` uses `n = α + 1`.
The background is the seed projection, represented by the admissible extended
query at center zero and radius 2000.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg
variable {E : Type*}

/-- The weighted scale built from the same cutoffs as the finite partition. -/
def partitionScale (S : ℕ → E → ℝ) (n : ℕ) : E → ℝ :=
  nestedCutoffScale (fun i => 2000 * (1 / 1000 : ℝ) ^ i) S n

/-- The actual center/radius pair attached to each partition weight. -/
def partitionQuery [Zero E] (s : ℕ → Finset E) (n : ℕ) :
    (Option (Σ β : Fin (n + 1), ↥(s β))) → E × ℝ
  | none => (0, 2000)
  | some i => (i.2, 2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ))

theorem partitionScale_mem_Icc {S : ℕ → E → ℝ} {x : E}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1) (hm : Antitone (fun i => S i x)) (n : ℕ) :
    partitionScale S n x ∈ Icc (2 * (1 / 1000 : ℝ) ^ n) 2000 := by
  let c : ℕ → ℝ := fun i => 2000 * (1 / 1000 : ℝ) ^ i
  have hc : Antitone c := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [c]
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) i]
  have hn : c (n + 1) = 2 * (1 / 1000 : ℝ) ^ n := by dsimp [c]; rw [pow_succ]; ring
  apply nestedCutoffScale_mem_Icc hS hm c n
  intro i hi
  constructor
  · rw [← hn]
    exact hc hi
  · simpa only [c, pow_zero, mul_one] using hc (Nat.zero_le i)

/-- All center queries are admissible, including weights inactive at the
evaluation point. The background radius is the global scale upper bound. -/
theorem partitionQuery_admissible [Zero E]
    {s : ℕ → Finset E} {S : ℕ → E → ℝ}
    (hS : ∀ i x, S i x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x, Antitone (fun i => S i x))
    (hcore : ∀ β, ∀ a ∈ s β, S β a = 1) (n : ℕ)
    (i : Option (Σ β : Fin (n + 1), ↥(s β))) :
    0 < (partitionQuery s n i).2 ∧
      partitionScale S n (partitionQuery s n i).1 ≤ (partitionQuery s n i).2 := by
  cases i with
  | none =>
    exact ⟨by norm_num [partitionQuery],
      (partitionScale_mem_Icc (fun i => hS i 0) (hm 0) n).2⟩
  | some i =>
    let c : ℕ → ℝ := fun j => 2000 * (1 / 1000 : ℝ) ^ j
    have hc : Antitone c := by
      apply antitone_nat_of_succ_le
      intro j
      dsimp [c]
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) j]
    have h := nestedCutoffScale_le_of_cutoff_eq_one hc (fun j => hS j i.2)
      (hm i.2) (n := n) (by omega : (i.1 : ℕ) ≤ n) (hcore i.1 i.2 i.2.property)
    have heq : c ((i.1 : ℕ) + 1) = 2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ) := by
      dsimp [c]
      rw [pow_succ]
      ring
    rw [heq] at h
    exact ⟨by change 0 < 2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ); positivity, h⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual finite weighted projection with its background seed term.
Nonemptiness instances are supplied by the original family and cutoff cores. -/
def partitionProjection (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (S : ℕ → E → ℝ) (s : ℕ → Finset E) (φ : ℕ → E → E → ℝ) (n : ℕ)
    [∀ i : Option (Σ β : Fin (n + 1), ↥(s β)),
      Nonempty (extendedPlane c L (partitionScale S n)
        (partitionQuery s n i).1 (partitionQuery s n i).2)] : E → E :=
  fun w => ∑ i, nestedCutoffPartition s φ S n i w •
    (orthogonalProjection (extendedPlane c L (partitionScale S n)
      (partitionQuery s n i).1 (partitionQuery s n i).2) w : E)

end Reifenberg

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ} {δ : ℝ≥0} {c : E → ℝ}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The book's actual finite projection has scale-uniform value, derivative,
and Hessian estimates. Every query and derivative budget is derived from the
chosen covering cutoffs; only the original-center property of their scale is
passed from the sublevel construction. -/
theorem partitionProjection_bounds
    (hδ : (δ : ℝ) ≤ 1 / 16)
    {s : ℕ → Finset E} {φ : ℕ → E → E → ℝ} {S : ℕ → E → ℝ}
    (hφ : ∀ β, ∀ a ∈ s β, ContDiff ℝ 2 (φ β a))
    (hφn : ∀ β, ∀ a ∈ s β, ∀ x, 0 ≤ φ β a x)
    (hsum : ∀ β x, (∑ a ∈ s β, φ β a x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[nhds x] (fun _ => 1))
    (hsupport : ∀ β, ∀ a ∈ s β, tsupport (φ β a) ⊆
      closedBall a (4 * (2 * (1 / 1000 : ℝ) ^ β / 1000)))
    (hcore : ∀ β, ∀ a ∈ s β, S β a = 1)
    {M₁ M₂ : ℝ≥0}
    (hbudget : ∀ β x,
      (2 * (1 / 1000 : ℝ) ^ β / 1000) * (∑ a ∈ s β, ‖fderiv ℝ (φ β a) x‖) ≤
        (M₁ : ℝ) ∧
      (2 * (1 / 1000 : ℝ) ^ β / 1000) ^ 2 *
        (∑ a ∈ s β, ‖fderiv ℝ (fderiv ℝ (φ β a)) x‖) ≤ (M₂ : ℝ))
    (n : ℕ)
    (hcenter : ∀ x, Reifenberg.partitionScale S n x < 2000 →
      ∃ y ∈ ball (0 : E) 1, c y ≤ Reifenberg.partitionScale S n x ∧
        dist x y ≤ Reifenberg.partitionScale S n x / 250)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hbase : S 0 =ᶠ[nhds x] (fun _ => 1)) :
    let R := Reifenberg.partitionScale S n x
    letI : Nonempty (Reifenberg.extendedPlane c L (Reifenberg.partitionScale S n) x R) :=
      hF.extendedPlane_nonempty hcenter
        ((by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
          (Reifenberg.partitionScale_mem_Icc (fun i => hS i x)
            (antitone_of_nested_cutoffs hS hnest x) n).1) le_rfl
    letI : ∀ i : Option (Σ β : Fin (n + 1), ↥(s β)),
        Nonempty (Reifenberg.extendedPlane c L (Reifenberg.partitionScale S n)
          (Reifenberg.partitionQuery s n i).1 (Reifenberg.partitionQuery s n i).2) :=
      fun i => hF.extendedPlane_nonempty hcenter
        (Reifenberg.partitionQuery_admissible hS (antitone_of_nested_cutoffs hS hnest)
          hcore n i).1
        (Reifenberg.partitionQuery_admissible hS (antitone_of_nested_cutoffs hS hnest)
          hcore n i).2
    let π := Reifenberg.partitionProjection c L S s φ n
    let P := Reifenberg.extendedPlane c L (Reifenberg.partitionScale S n) x R
    let e := (Reifenberg.coherenceError (ball 0 1) c L x (2 * R) (10 ^ 7)).toReal
    let B₁ := 2002000000 * (M₁ : ℝ)
    let B₂ := 2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2)
    ContDiff ℝ 2 π ∧ ‖π x - (orthogonalProjection P x : E)‖ ≤ 32 * e * R ∧
      ‖fderiv ℝ π x - P.direction.starProjection‖ ≤ (1 + B₁) * (32 * e) ∧
      R * ‖fderiv ℝ (fderiv ℝ π) x‖ ≤ (2 * B₁ + B₂) * (32 * e) := by
  classical
  have hSs (β : ℕ) : ContDiff ℝ 2 (S β) := by
    have heq : S β = fun z => ∑ a ∈ s β, φ β a z := funext fun z => (hsum β z).symm
    rw [heq]
    exact ContDiff.sum fun a ha => hφ β a ha
  have hp (β : ℕ) (z : E) (hz : 0 < S (β + 1) z) : S β z = 1 :=
    (hnest β z (subset_tsupport _ hz.ne')).eq_of_nhds
  have hm := antitone_of_nested_cutoffs hS hnest
  have hr : 0 < Reifenberg.partitionScale S n x :=
    (by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
      (Reifenberg.partitionScale_mem_Icc (fun i => hS i x) (hm x) n).1
  have hq := Reifenberg.partitionQuery_admissible hS hm hcore n
  have hquery (i : Option (Σ β : Fin (n + 1), ↥(s β)))
      (hi : x ∈ tsupport (nestedCutoffPartition s φ S n i)) :
      (Reifenberg.partitionQuery s n i).1 ∈ ball x (10000 * Reifenberg.partitionScale S n x) ∧
        Reifenberg.partitionScale S n x / 10000 < (Reifenberg.partitionQuery s n i).2 ∧
        (Reifenberg.partitionQuery s n i).2 < 10000 * Reifenberg.partitionScale S n x := by
    cases i with
    | none =>
      have hz : (fun z => 1 - S 0 z) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [hbase] with z hz
        simp only [hz, sub_self]
      exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr hz) hi)
    | some i =>
      have h := nestedCutoffPiece_query_bounds hφn hsum hS (fun β => (hSs β).continuous)
        hnest (by norm_num : (0 : ℝ) < 2) hsupport hcore n i.1 i.2.property hi
      have heq : (fun j : ℕ => 1000 * (2 * (1 / 1000 : ℝ) ^ j)) =
          (fun j => 2000 * (1 / 1000 : ℝ) ^ j) := by funext j; ring
      dsimp only at h
      rw [heq] at h
      refine ⟨?_, h.2.2.2⟩
      change dist (i.2 : E) x < 10000 * Reifenberg.partitionScale S n x
      rw [dist_comm]
      change dist x (i.2 : E) < 10000 * nestedCutoffScale
        (fun j => 2000 * (1 / 1000 : ℝ) ^ j) S n x
      linarith [h.2.2.1]
  have hsumall (z : E) := sum_nestedCutoffPartition_eq_one hsum hS hp n z
  have habs : (∑ i, |nestedCutoffPartition s φ S n i x|) ≤ 1 := by
    simp_rw [abs_of_nonneg (nestedCutoffPartition_nonneg hφn (fun β z => (hS β z).2) n _ x)]
    exact (hsumall x).le
  have hb := sum_norm_fderiv_nestedCutoffPartition_at_scale_full hφ hφn hsum hS hnest
    (r := fun β => 2 * (1 / 1000 : ℝ) ^ β / 1000) (fun _ => by positivity)
    (q := 1 / 1000) (κ := 1000) (by norm_num) (by norm_num) (by norm_num)
    (fun β => by rw [pow_succ]; ring) hbudget n x
  dsimp only at hb
  have heq : (fun β : ℕ => 1000 / (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ β / 1000)) =
      (fun β => 2000 * (1 / 1000 : ℝ) ^ β) := by funext β; ring
  rw [heq] at hb
  norm_num only at hb
  have h := hF.sum_smul_extendedProjection_bounds_of_tsupport hδ hcenter hx hr le_rfl
    (A := 10000) (by norm_num) (by norm_num)
    (fun i => (Reifenberg.partitionQuery s n i).1)
    (fun i => (Reifenberg.partitionQuery s n i).2) (fun i => (hq i).1) (fun i => (hq i).2)
    (nestedCutoffPartition s φ S n) (contDiff_nestedCutoffPartition hφ hSs n)
    hquery (mem_ball_self hr) (Filter.Eventually.of_forall hsumall) habs hb.1 hb.2
  dsimp only at h ⊢
  unfold Reifenberg.partitionProjection
  simpa only [show (1000 : ℝ) * 10000 = 10 ^ 7 by norm_num] using h

end IsReifenbergSubspaceFamily
