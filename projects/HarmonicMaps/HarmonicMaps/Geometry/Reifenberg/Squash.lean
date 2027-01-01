/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ProjectionStability
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Actual stopped transition maps

A per-level weighted projection is blended with the identity using the actual
covering weights. It is the identity when the level cutoff vanishes and agrees
with the full finite projection when that cutoff is one. Nesting supplies this
agreement on a neighborhood of the next active closed support.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual per-level transition, with an identity term outside full coverage.
All its affine planes are obtained from the original family and chosen cutoffs. -/
def squash (n : ℕ) : E → E :=
  letI : ∀ a : ↥(d.centers n),
      Nonempty (extendedPlane c L (partitionScale d.cutoff n) a (2 * (1 / 1000 : ℝ) ^ n)) :=
    fun a => hF.extendedPlane_nonempty (d.original_center hF n) (by positivity)
      (partitionQuery_admissible d.cutoff_range
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
        (fun β _ ha => d.center_core β ha) n (some ⟨Fin.last n, a⟩)).2
  fun z => z + ∑ a : ↥(d.centers n), d.weight n a z •
    ((orthogonalProjection
      (extendedPlane c L (partitionScale d.cutoff n) a (2 * (1 / 1000 : ℝ) ^ n)) z : E) - z)

theorem squash_contDiff (n : ℕ) : ContDiff ℝ ∞ (d.squash hF n) := by
  let Q (a : ↥(d.centers n)) :=
    extendedPlane c L (partitionScale d.cutoff n) a (2 * (1 / 1000 : ℝ) ^ n)
  let : ∀ a, Nonempty (Q a) := fun a => hF.extendedPlane_nonempty
    (d.original_center hF n) (by positivity)
    (partitionQuery_admissible d.cutoff_range
      (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
      (fun β _ ha => d.center_core β ha) n (some ⟨Fin.last n, a⟩)).2
  unfold squash
  apply contDiff_id.add (ContDiff.sum _)
  intro a _ha
  exact (d.weight_smooth n a a.property).smul
    (((Q a).subtypeA.comp (orthogonalProjection (Q a))).contDiff.sub contDiff_id)

/-- A vanishing total cutoff forces every nonnegative weight to vanish. -/
theorem squash_eq_self_of_cutoff_eq_zero (n : ℕ) {z : E}
    (hz : d.cutoff n z = 0) : d.squash hF n z = z := by
  classical
  have hw (a : ↥(d.centers n)) : d.weight n a z = 0 := by
    apply le_antisymm _ (d.weight_nonneg n a a.property z)
    have h := Finset.single_le_sum (fun b hb => d.weight_nonneg n b hb z) a.property
    rwa [d.sum_weight, hz] at h
  simp only [squash, hw, zero_smul, Finset.sum_const_zero, add_zero]

/-- On full coverage only the terminal level survives in the nested partition.
Consequently the stopped transition agrees with the actual finite projection. -/
theorem squash_eq_projection_of_cutoff_eq_one (n : ℕ) {z : E}
    (hz : d.cutoff n z = 1) : d.squash hF n z = d.projection hF n z := by
  classical
  have hone (i : ℕ) (hi : i ≤ n) : d.cutoff i z = 1 := by
    apply le_antisymm (d.cutoff_range i z).2
    rw [← hz]
    exact antitone_of_nested_cutoffs d.cutoff_range d.nesting z hi
  have hs : (∑ a : ↥(d.centers n), d.weight n a z) = 1 := by
    calc
      _ = ∑ a ∈ d.centers n, d.weight n a z :=
        Finset.sum_coe_sort (d.centers n) (fun a => d.weight n a z)
      _ = 1 := (d.sum_weight n z).trans hz
  unfold squash projection partitionProjection
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul,
    add_sub_cancel]
  rw [Fintype.sum_option, Fintype.sum_sigma, Fin.sum_univ_castSucc]
  simp only [nestedCutoffPartition, partitionQuery, hone 0 (Nat.zero_le n),
    sub_self, zero_smul, zero_add, Fin.val_castSucc, Fin.val_last]
  simp only [nestedCutoffPiece, lt_self_iff_false, ite_false]
  symm
  apply add_eq_right.mpr
  apply Finset.sum_eq_zero
  intro β _hβ
  apply Finset.sum_eq_zero
  intro a _ha
  simp only [β.isLt, ite_true, hone ((β : ℕ) + 1) (by omega),
    sub_self, zero_mul, zero_smul]

/-- Outside the closed cutoff support the transition is exactly the identity
on a neighborhood; this applies to every later level as well. -/
theorem squash_eventually_eq_id_of_notMem_tsupport (n : ℕ) {z : E}
    (hz : z ∉ tsupport (d.cutoff n)) : d.squash hF n =ᶠ[nhds z] id := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
  exact d.squash_eq_self_of_cutoff_eq_zero hF n hw

/-- On the next active closed support, full coverage makes the transition
and full finite projection agree locally, including their derivatives. -/
theorem squash_eventually_eq_projection_on_next_tsupport (n : ℕ) {z : E}
    (hz : z ∈ tsupport (d.cutoff (n + 1))) :
    d.squash hF n =ᶠ[nhds z] d.projection hF n := by
  filter_upwards [d.nesting n z hz] with w hw
  exact d.squash_eq_projection_of_cutoff_eq_one hF n hw

/-- The next active support has an explicit radius on which the stopped
transition agrees with the full finite projection. -/
theorem squash_eq_projection_on_ball (n : ℕ) {z : E}
    (hz : z ∈ tsupport (d.cutoff (n + 1))) :
    EqOn (d.squash hF n) (d.projection hF n)
      (ball z (2 * (2 * (1 / 1000 : ℝ) ^ n / 1000))) := by
  intro w hw
  exact d.squash_eq_projection_of_cutoff_eq_one hF n
    (d.cutoff_eq_one_on_ball_of_mem_next_tsupport n hz hw)

/-- The actual transition is proper because it is continuous and equals the
identity outside a fixed compact ball. Injectivity is a separate obligation. -/
theorem squash_isProperMap (n : ℕ) : IsProperMap (d.squash hF n) := by
  have heq : d.squash hF n =ᶠ[Filter.cocompact E] id := by
    filter_upwards [(isCompact_closedBall (0 : E) 2).compl_mem_cocompact] with z hz
    apply d.squash_eq_self_of_cutoff_eq_zero hF n
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hz (ball_subset_closedBall (d.cutoff_tsupport_subset_ball n hmem))
  exact isProperMap_iff_tendsto_cocompact.mpr
    ⟨(d.squash_contDiff hF n).continuous, Filter.tendsto_id.congr' heq.symm⟩

end Reifenberg.CutoffData
