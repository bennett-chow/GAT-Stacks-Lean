/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash

/-!
# Estimates for actual stopped transitions on full coverage

Same-level active centers lie within the fixed level-scale comparison window.
The evaluation point may lie outside the unit ball. No comparison of a nearby
variable scale is needed, and the cutoff budgets are those of a single level.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual squash map has projection jets on its full-coverage core.
The comparison center is an original sublevel point; the evaluation point
need not lie in the unit ball. -/
theorem squash_bounds_of_full_coverage (hδ : (δ : ℝ) ≤ 1 / 16)
    (n : ℕ) {x z : E} (hx : x ∈ ball (0 : E) 1)
    (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ n)
    (hz : z ∈ ball x (2 * (1 / 1000 : ℝ) ^ n))
    (hcover : d.cutoff n =ᶠ[nhds z] (fun _ => 1)) :
    let r := 2 * (1 / 1000 : ℝ) ^ n
    let A := extendedPlane c L (partitionScale d.cutoff n) x r
    letI : Nonempty A := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (by rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hcx).eq_of_nhds])
    let η := (coherenceError (ball 0 1) c L x (2 * r) 10000).toReal
    ‖d.squash hF n z - (orthogonalProjection A z : E)‖ ≤ 32 * η * r ∧
      ‖fderiv ℝ (d.squash hF n) z - A.direction.starProjection‖ ≤
        (1 + 1000 * (M₁ : ℝ)) * (32 * η) ∧
      r * ‖fderiv ℝ (fderiv ℝ (d.squash hF n)) z‖ ≤
        (2000 * (M₁ : ℝ) + 1000000 * (M₂ : ℝ)) * (32 * η) := by
  classical
  let r := 2 * (1 / 1000 : ℝ) ^ n
  have hr : 0 < r := by dsimp [r]; positivity
  have hσr : partitionScale d.cutoff n x ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hcx).eq_of_nhds]
  have hσa (a : ↥(d.centers n)) : partitionScale d.cutoff n a ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)]
  let Q (a : ↥(d.centers n)) := extendedPlane c L (partitionScale d.cutoff n) a r
  let : ∀ a, Nonempty (Q a) := fun a =>
    hF.extendedPlane_nonempty (d.original_center hF n) hr (hσa a)
  let p : E → E := fun w => ∑ a : ↥(d.centers n),
    d.weight n a w • (orthogonalProjection (Q a) w : E)
  have hsum (w : E) : (∑ a : ↥(d.centers n), d.weight n a w) = d.cutoff n w := by
    calc
      _ = ∑ a ∈ d.centers n, d.weight n a w :=
        Finset.sum_coe_sort (d.centers n) (fun a => d.weight n a w)
      _ = _ := d.sum_weight n w
  have hsp : d.squash hF n =ᶠ[nhds z] p := by
    filter_upwards [hcover] with w hw
    have hsw : (∑ a : ↥(d.centers n), d.weight n a w) = 1 := (hsum w).trans hw
    unfold squash
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsw,
      one_smul, add_sub_cancel]
    rfl
  have hquery (a : ↥(d.centers n)) (ha : z ∈ tsupport (d.weight n a)) :
      (a : E) ∈ ball x (10 * r) ∧ r / 10 < r ∧ r < 10 * r := by
    have haz : dist z a ≤ 4 * (r / 1000) := d.weight_support n a a.property ha
    have hzx : dist z x < r := hz
    have ht := dist_triangle (a : E) z x
    rw [dist_comm (a : E) z] at ht
    refine ⟨?_, ?_, ?_⟩
    · change dist (a : E) x < 10 * r
      linarith
    · linarith
    · linarith
  have hweight : (∑ a : ↥(d.centers n), |d.weight n a z|) ≤ 1 := by
    simp_rw [abs_of_nonneg (d.weight_nonneg n _ (Subtype.prop _) z)]
    rw [hsum]
    exact (d.cutoff_range n z).2
  have hb := d.weight_budget n z
  have hd : r * (∑ a : ↥(d.centers n), ‖fderiv ℝ (d.weight n a) z‖) ≤
      1000 * (M₁ : ℝ) := by
    have he := Finset.sum_coe_sort (d.centers n) (fun a => ‖fderiv ℝ (d.weight n a) z‖)
    rw [he]
    dsimp [r]
    linarith [hb.1]
  have hdd : r ^ 2 * (∑ a : ↥(d.centers n), ‖fderiv ℝ (fderiv ℝ (d.weight n a)) z‖) ≤
      1000000 * (M₂ : ℝ) := by
    have he := Finset.sum_coe_sort (d.centers n)
      (fun a => ‖fderiv ℝ (fderiv ℝ (d.weight n a)) z‖)
    rw [he]
    dsimp [r]
    nlinarith [hb.2]
  have h := hF.sum_smul_extendedProjection_bounds_of_tsupport hδ (d.original_center hF n)
    hx hr hσr (A := 10) (by norm_num) (by norm_num)
    (fun a : ↥(d.centers n) => (a : E)) (fun _ => r) (fun _ => hr) hσa
    (fun a => d.weight n a) (fun a => (d.weight_smooth n a a.property).of_le (by norm_num))
    hquery hz (hcover.mono fun w hw => (hsum w).trans hw) hweight hd hdd
  dsimp only at h ⊢
  change ‖d.squash hF n z - _‖ ≤ _ ∧ _
  rw [hsp.eq_of_nhds, hsp.fderiv_eq, hsp.fderiv.fderiv_eq]
  simpa only [show (1000 : ℝ) * 10 = 10000 by norm_num,
    show 2 * (1000 * (M₁ : ℝ)) = 2000 * (M₁ : ℝ) by ring] using h.2

end Reifenberg.CutoffData
