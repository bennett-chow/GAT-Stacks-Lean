/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap

/-!
# Compatible finite truncations of the actual covering data

Retain levels zero through N of the same data, with a constant floor t_N and
empty later levels. Exact source-choice predicates and the common seed give
ambient finiteMap(min n (N+1)) and limit image equal to finiteImage(N+1).
The constant coarse fallback supplies seed equality. No extra smallness is
needed, and no independently rebuilt carrier or uniform mass is identified.
Source: working2026-10-26-v82, Chapter6,
`l:reifenberg:compatible_finite_truncations`.

The canonical-prefix center-transfer lemmas correspond to working v88,
Chapter9, `l:annular_decomp:canonical_prefix_harmonic`.
-/

open Set Metric
noncomputable section
namespace Reifenberg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equal cutoff sublevels at an admissible query preserve its chosen source
center and extended plane, provided the background seed planes agree. This
compares the actual choice functions, not merely two admissible witnesses. -/
theorem extendedPlane_eq_of_cutoff_sublevel_eq
    {c c' σ σ' : E → ℝ} (L : E → ℝ → AffineSubspace ℝ E)
    {x : E} {r : ℝ} (hσ : σ x ≤ r) (hσ' : σ' x ≤ r)
    (hsub : ∀ y, c y ≤ r ↔ c' y ≤ r)
    (hseed : L 0 ((c 0 + 2) / 2) = L 0 ((c' 0 + 2) / 2)) :
    extendedPlane c L σ x r = extendedPlane c' L σ' x r := by
  classical
  by_cases hr : r < 1 / 1000
  · simp only [extendedPlane, hr, hσ, hσ', and_self, ite_true]
    apply congrArg (fun y : E => L y (1000 * r))
    let P : E → Prop := fun y => y ∈ ball (0 : E) 1 ∧ c y ≤ r ∧ dist x y ≤ r / 250
    let Q : E → Prop := fun y => y ∈ ball (0 : E) 1 ∧ c' y ≤ r ∧ dist x y ≤ r / 250
    have hPQ : P = Q := by
      funext y
      exact propext (and_congr Iff.rfl (and_congr (hsub y) Iff.rfl))
    change (if h : ∃ y, P y then h.choose else 0) =
      (if h : ∃ y, Q y then h.choose else 0)
    rw [hPQ]
  · simpa only [extendedPlane, hr, false_and, ite_false] using hseed

end Reifenberg
end

open Set Metric Filter EuclideanGeometry
open scoped NNReal ContDiff Topology
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : Reifenberg.CutoffData c M₁ M₂)

/-- Keep precisely the first N+1 covering levels and discard all later ones.
The floored stopping function has the same sublevels through N and empty
sublevels thereafter. All derivative budgets are unchanged. -/
def truncate (N : ℕ) :
    Reifenberg.CutoffData (fun x => max (c x) (2 * (1 / 1000 : ℝ) ^ N)) M₁ M₂ := by
  classical
  let t : ℕ → ℝ := fun n => 2 * (1 / 1000 : ℝ) ^ n
  have hmono {i j : ℕ} (hij : i ≤ j) : t j ≤ t i :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) ≤ 1) hij) (by norm_num)
  have hstrict {i j : ℕ} (hij : i < j) : t j < t i :=
    mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1) hij) (by norm_num)
  let centers := fun n => if n ≤ N then d.centers n else ∅
  let weight := fun n => if n ≤ N then d.weight n else fun _ _ => 0
  let cutoff := fun n => if n ≤ N then d.cutoff n else fun _ => 0
  refine {
    centers := centers
    weight := weight
    cutoff := cutoff
    center_mem := ?_
    cover := ?_
    weight_smooth := ?_
    weight_support := ?_
    weight_nonneg := ?_
    sum_weight := ?_
    cutoff_smooth := ?_
    cutoff_range := ?_
    cutoff_support := ?_
    cutoff_core := ?_
    cutoff_full := ?_
    nesting := ?_
    gradient_bound := ?_
    weight_budget := ?_
  }
  · intro n a ha
    by_cases hn : n ≤ N
    · have ha' : a ∈ d.centers n := by simpa only [centers, ite_eq_left hn] using ha
      exact ⟨(d.center_mem n a ha').1,
        max_le (d.center_mem n a ha').2 (hmono hn)⟩
    · simp only [centers, ite_eq_right hn, Finset.notMem_empty] at ha
  · intro n x hx hcx
    by_cases hn : n ≤ N
    · obtain ⟨a, ha, hdist⟩ := d.cover n x hx ((le_max_left _ _).trans hcx)
      exact ⟨a, by simpa only [centers, ite_eq_left hn] using ha, hdist⟩
    · exact False.elim ((not_le_of_gt (hstrict (Nat.lt_of_not_ge hn)))
        ((le_max_right _ _).trans hcx))
  · intro n a ha
    by_cases hn : n ≤ N
    · simpa only [weight, ite_eq_left hn] using
        d.weight_smooth n a (by simpa only [centers, ite_eq_left hn] using ha)
    · simp only [centers, ite_eq_right hn, Finset.notMem_empty] at ha
  · intro n a ha
    by_cases hn : n ≤ N
    · simpa only [weight, ite_eq_left hn] using
        d.weight_support n a (by simpa only [centers, ite_eq_left hn] using ha)
    · simp only [centers, ite_eq_right hn, Finset.notMem_empty] at ha
  · intro n a ha x
    by_cases hn : n ≤ N
    · simpa only [weight, ite_eq_left hn] using
        d.weight_nonneg n a (by simpa only [centers, ite_eq_left hn] using ha) x
    · simp only [centers, ite_eq_right hn, Finset.notMem_empty] at ha
  · intro n x
    by_cases hn : n ≤ N
    · simpa only [centers, weight, cutoff, ite_eq_left hn] using d.sum_weight n x
    · simp only [centers, cutoff, ite_eq_right hn, Finset.sum_empty]
  · intro n
    by_cases hn : n ≤ N
    · simpa only [cutoff, ite_eq_left hn] using d.cutoff_smooth n
    · simpa only [cutoff, ite_eq_right hn] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0 : ℝ)))
  · intro n x
    by_cases hn : n ≤ N
    · simpa only [cutoff, ite_eq_left hn] using d.cutoff_range n x
    · simp only [cutoff, ite_eq_right hn, mem_Icc, le_refl, zero_le_one, and_self]
  · intro n x hx
    by_cases hn : n ≤ N
    · have hx' : x ∈ tsupport (d.cutoff n) := by
        simpa only [cutoff, ite_eq_left hn] using hx
      have hs := d.cutoff_support n hx'
      simp only [mem_iUnion] at hs ⊢
      obtain ⟨a, ha, hxa⟩ := hs
      exact ⟨a, ⟨ha.1, max_le ha.2 (hmono hn)⟩, hxa⟩
    · simp [cutoff, hn] at hx
  · intro n x hx hcx
    by_cases hn : n ≤ N
    · simpa only [cutoff, ite_eq_left hn] using
        d.cutoff_core n x hx ((le_max_left _ _).trans hcx)
    · exact False.elim ((not_le_of_gt (hstrict (Nat.lt_of_not_ge hn)))
        ((le_max_right _ _).trans hcx))
  · intro n x hx
    by_cases hn : n ≤ N
    · simpa only [cutoff, ite_eq_left hn] using d.cutoff_full n x
        (by simpa only [centers, ite_eq_left hn] using hx)
    · simp only [centers, ite_eq_right hn, Finset.notMem_empty, false_and,
        exists_false] at hx
  · intro n x hx
    by_cases hn : n + 1 ≤ N
    · have hn' : n ≤ N := by omega
      have hx' : x ∈ tsupport (d.cutoff (n + 1)) := by
        simpa only [cutoff, ite_eq_left hn] using hx
      simpa only [cutoff, ite_eq_left hn'] using d.nesting n x hx'
    · simp [cutoff, hn] at hx
  · intro n x
    by_cases hn : n ≤ N
    · simpa only [cutoff, ite_eq_left hn] using d.gradient_bound n x
    · simp [cutoff, hn, M₁.coe_nonneg]
  · intro n x
    by_cases hn : n ≤ N
    · simpa only [centers, weight, ite_eq_left hn] using d.weight_budget n x
    · simp [centers, hn, M₁.coe_nonneg, M₂.coe_nonneg]

@[simp] theorem truncate_centers (N n : ℕ) :
    (d.truncate N).centers n = if n ≤ N then d.centers n else ∅ := rfl

@[simp] theorem truncate_weight (N n : ℕ) :
    (d.truncate N).weight n = if n ≤ N then d.weight n else fun _ _ => 0 := rfl

@[simp] theorem truncate_cutoff (N n : ℕ) :
    (d.truncate N).cutoff n = if n ≤ N then d.cutoff n else fun _ => 0 := rfl

/-- The complete smoothed scale, not only its value at centers, is unchanged
at every retained stage. -/
theorem truncate_partitionScale_eq {N n : ℕ} (hn : n ≤ N) :
    Reifenberg.partitionScale (d.truncate N).cutoff n =
      Reifenberg.partitionScale d.cutoff n := by
  funext x
  simp only [Reifenberg.partitionScale, nestedCutoffScale_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
  rw [truncate_cutoff, ite_eq_left hiN]

end Reifenberg.CutoffData

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

include hF

/-- Raising the stopping function to a constant below two only removes query
conditions. The actual assigned planes and family error remain unchanged. -/
theorem max_cutoff {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ2 : ρ < 2) :
    IsReifenbergSubspaceFamily k δ (fun x => max (c x) ρ) L := by
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hm := (LipschitzWith.id.max_const ρ).dist_le_mul (c x) (c y)
    simp only [NNReal.coe_one, one_mul] at hm
    exact hm.trans (hF.cutoff_lipschitz.dist_le_mul x hx y hy)
  · intro x hx
    exact ⟨hρ.trans (le_max_right _ _), max_lt (hF.cutoff_bounds x hx).2 hρ2⟩
  · intro x hx r hr hcr hr2
    exact hF.dimension x hx r hr ((le_max_left _ _).trans hcr) hr2
  · intro x hx r hr hcr hr2
    exact hF.intersects x hx r hr ((le_max_left _ _).trans hcr) hr2
  · intro x hx r hr hcr y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    apply hF.coherent x hx r hr ((le_max_left _ _).trans hcr)
      y₁ hy₁ y₂ hy₂ s₁ s₂ _ hh₁ _ hh₂
    · exact (max_le_max_right _ (le_max_left _ _)).trans_lt hl₁
    · exact (max_le_max_right _ (le_max_left _ _)).trans_lt hl₂

end IsReifenbergSubspaceFamily
end

open Set Metric Filter EuclideanGeometry
open scoped NNReal ContDiff Topology
noncomputable section

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

include hF

/-- The exact stage floor is strictly below two at every positive stage. -/
theorem max_stage_cutoff (N : ℕ) (hN : 0 < N) :
    IsReifenbergSubspaceFamily k δ (fun x => max (c x) (2 * (1 / 1000 : ℝ) ^ N)) L := by
  apply hF.max_cutoff (by positivity)
  have hp : (1 / 1000 : ℝ) ^ N < 1 := by
    simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀
      (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1) hN
  linarith

/-- The actual annular fallback makes both admissible seed queries equal.
Only the center-zero coarse queries are needed for this seed identification. -/
theorem seed_eq_max_cutoff_of_constant_coarse
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ2 : ρ < 2) (P : AffineSubspace ℝ E)
    (hconstant : ∀ s, 1 ≤ s → s < 2 → L 0 s = P) :
    L 0 ((c 0 + 2) / 2) = L 0 ((max (c 0) ρ + 2) / 2) := by
  have hs := hF.seed_scale_properties
  have hs' := (hF.max_cutoff hρ hρ2).seed_scale_properties
  exact (hconstant _ hs.1 hs.2.2.1).trans
    (hconstant _ hs'.1 hs'.2.2.1).symm

end IsReifenbergSubspaceFamily

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

omit [FiniteDimensional ℝ E] in
private theorem truncate_extendedPlane_eq {N n : ℕ} (hn : n ≤ N)
    (hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2))
    (a : ↥(d.centers n)) :
    extendedPlane c L (partitionScale d.cutoff n) a (2 * (1 / 1000 : ℝ) ^ n) =
      extendedPlane (fun x => max (c x) (2 * (1 / 1000 : ℝ) ^ N)) L
        (partitionScale (d.truncate N).cutoff n) a (2 * (1 / 1000 : ℝ) ^ n) := by
  have hσ := (d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)).le
  have hσ' : partitionScale (d.truncate N).cutoff n a ≤ 2 * (1 / 1000 : ℝ) ^ n := by
    rw [d.truncate_partitionScale_eq hn]
    exact hσ
  apply extendedPlane_eq_of_cutoff_sublevel_eq L hσ hσ' _ hseed
  intro y
  have ht : 2 * (1 / 1000 : ℝ) ^ N ≤ 2 * (1 / 1000 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (1 / 1000 : ℝ) ≤ 1) hn)
      (by norm_num)
  exact ⟨fun hy => max_le hy ht, fun hy => (le_max_left _ _).trans hy⟩

private theorem truncate_squash_eq {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2)) :
    (d.truncate N).squash (hF.max_stage_cutoff N hN) n = d.squash hF n := by
  classical
  let Q (a : ↥(d.centers n)) :=
    extendedPlane c L (partitionScale d.cutoff n) a (2 * (1 / 1000 : ℝ) ^ n)
  let Q' (a : ↥(d.centers n)) :=
    extendedPlane (fun x => max (c x) (2 * (1 / 1000 : ℝ) ^ N)) L
      (partitionScale (d.truncate N).cutoff n) a (2 * (1 / 1000 : ℝ) ^ n)
  let : ∀ a, Nonempty (Q a) := fun a =>
    hF.extendedPlane_nonempty (d.original_center hF n) (by positivity)
      (d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)).le
  have hQ (a : ↥(d.centers n)) : Q a = Q' a := d.truncate_extendedPlane_eq hn hseed a
  let : ∀ a, Nonempty (Q' a) := fun a => by rw [← hQ a]; infer_instance
  have hcent : (d.truncate N).centers n = d.centers n := by
    simp only [truncate_centers, ite_eq_left hn]
  let e : ↥((d.truncate N).centers n) ≃ ↥(d.centers n) :=
    { toFun := fun a => ⟨a, hcent ▸ a.property⟩
      invFun := fun a => ⟨a, hcent.symm ▸ a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  funext z
  simp only [squash]
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  rw [truncate_weight, ite_eq_left hn]
  have hp := eq_orthogonalProjection_of_eq_subspace (hQ (e a)) z
  change (orthogonalProjection (Q (e a)) z : E) =
    (orthogonalProjection (Q' (e a)) z : E) at hp
  exact congrArg (fun v : E => d.weight n a z • (v - z)) hp.symm

/-- Retaining levels through N gives exactly the original ambient finite map
through N+1 and freezes it thereafter. The seed equality is automatic for the
annular constant-fallback family; for an arbitrary family it is essential. -/
theorem finiteMap_truncate_eq (N : ℕ) (hN : 0 < N)
    (hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2)) (n : ℕ) :
    (d.truncate N).finiteMap (hF.max_stage_cutoff N hN) n =
      d.finiteMap hF (min n (N + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    change (d.truncate N).squash (hF.max_stage_cutoff N hN) n
      ((d.truncate N).finiteMap (hF.max_stage_cutoff N hN) n x) = _
    rw [ih]
    by_cases hn : n ≤ N
    · rw [d.truncate_squash_eq hF hN hn hseed,
        min_eq_left (by omega : n ≤ N + 1),
        min_eq_left (by omega : n + 1 ≤ N + 1)]
      rfl
    · rw [min_eq_right (by omega : N + 1 ≤ n),
        min_eq_right (by omega : N + 1 ≤ n + 1)]
      apply (d.truncate N).squash_eq_self_of_cutoff_eq_zero
      simp only [truncate_cutoff, ite_eq_right hn]

/-- The canonical limit of the explicitly truncated data is the original
finite map at N+1. Eventual constancy proves this without a smallness premise. -/
theorem limitMap_truncate_eq (N : ℕ) (hN : 0 < N)
    (hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2))
    (x : L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2)) :
    (d.truncate N).limitMap (hF.max_stage_cutoff N hN) x =
      d.finiteMap hF (N + 1) x := by
  have heq : (fun n => (d.truncate N).finiteMap (hF.max_stage_cutoff N hN) n x)
      =ᶠ[atTop] (fun _ : ℕ => d.finiteMap hF (N + 1) x) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    rw [d.finiteMap_truncate_eq hF N hN hseed n, min_eq_right hn]
  have ht : Tendsto
      (fun n => (d.truncate N).finiteMap (hF.max_stage_cutoff N hN) n x) atTop
      (𝓝 (d.finiteMap hF (N + 1) x)) := tendsto_const_nhds.congr' heq.symm
  exact ht.limUnder_eq

/-- The floored construction made from the same finite prefix has exactly
that finite image as its actual limiting carrier. This does not compare an
independently chosen set of cutoff data for the floored function. -/
theorem range_limitMap_truncate_eq_finiteImage (N : ℕ) (hN : 0 < N)
    (hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2)) :
    range ((d.truncate N).limitMap (hF.max_stage_cutoff N hN)) =
      d.finiteImage hF (N + 1) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [d.limitMap_truncate_eq hF N hN hseed x]
    exact ⟨x, hseed.symm ▸ x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    let x' : L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2) :=
      ⟨x, hseed ▸ hx⟩
    exact ⟨x', d.limitMap_truncate_eq hF N hN hseed x'⟩

end Reifenberg.CutoffData
end

noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- An actual finite-prefix point and its limit point have a common seed.
The index is N+1 because the compatible truncation retains levels 0 through N. -/
theorem exists_common_seed_limit_of_mem_finiteImage_succ
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (N : ℕ)
    {y : E} (hy : y ∈ D.finiteImage hF (N + 1)) :
    ∃ a : L 0 ((c 0 + 2) / 2), D.finiteMap hF (N + 1) a = y ∧
      dist y (D.limitMap hF a) ≤
        (((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / 999) *
          (2 * (1 / 1000 : ℝ) ^ N) := by
  obtain ⟨a, ha, rfl⟩ := hy
  refine ⟨⟨a, ha⟩, rfl, ?_⟩
  have ht := D.dist_finiteMap_limitMap_le hF hsmall (N + 1) ⟨a, ha⟩
  calc
    _ ≤ 2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
        (1 / 1000 : ℝ) ^ (N + 1) / (1 - (1 / 1000 : ℝ)) := ht
    _ = _ := by rw [pow_succ]; ring

/-- The physical fourfold carrier retains the same seed witness and the
same relative tail coefficient. The physical floor is 4 t_N. -/
theorem exists_common_seed_limit_of_mem_fourfold_finiteImage_succ
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (N : ℕ) (o : E)
    {y : E} (hy : y ∈ (fun z : E => o + (4 : ℝ) • z) ''
      D.finiteImage hF (N + 1)) :
    ∃ a : L 0 ((c 0 + 2) / 2),
      o + (4 : ℝ) • D.finiteMap hF (N + 1) a = y ∧
      dist y (o + (4 : ℝ) • D.limitMap hF a) ≤
        (((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / 999) *
          (8 * (1 / 1000 : ℝ) ^ N) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨a, ha, hdist⟩ :=
    D.exists_common_seed_limit_of_mem_finiteImage_succ hF hsmall N hz
  refine ⟨a, congrArg (fun z : E => o + (4 : ℝ) • z) ha, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 4)
  have heq : dist (o + (4 : ℝ) • z) (o + (4 : ℝ) • D.limitMap hF a) =
      4 * dist z (D.limitMap hF a) := by
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [heq]
  exact hm.trans_eq (by ring)

end Reifenberg.CutoffData
end
