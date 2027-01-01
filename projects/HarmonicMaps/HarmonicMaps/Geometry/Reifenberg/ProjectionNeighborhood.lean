/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ProjectionStability

/-!
# Projection estimates on a ball at the base scale

Nearby scales are comparable by the uniform gradient bound. Actual cover
geometry keeps the background inactive and all active queries in one fixed
comparison window, including evaluation points outside the original ball.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

include hF in
theorem scale_le_two_on_ball (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    partitionScale d.cutoff n x ≤ 2 := by
  have hcore : d.cutoff 0 x = 1 :=
    (d.cutoff_core 0 x hx (by simpa using (hF.cutoff_bounds x hx).2.le)).eq_of_nhds
  have hm : Antitone (fun j => partitionScale d.cutoff j x) :=
    antitone_nat_of_succ_le fun j =>
      (d.scale_properties hF.cutoff_lipschitz (fun y hy => (hF.cutoff_bounds y hy).2) j).2.2.2.2 x
  have hzero : partitionScale d.cutoff 0 x = 2 := by
    norm_num [partitionScale, nestedCutoffScale, hcore]
  rw [← hzero]
  exact hm (Nat.zero_le n)

include hF in
/-- The cover's inner plateau extends beyond B1 by a fixed positive margin. -/
theorem initial_cutoff_eq_one_near {x z : E} (hx : x ∈ ball (0 : E) 1)
    (hz : dist z x < 1 / 250) : d.cutoff 0 =ᶠ[nhds z] (fun _ => 1) := by
  obtain ⟨a, ha, hxa⟩ := d.cover 0 x hx (by simpa using (hF.cutoff_bounds x hx).2.le)
  have hza : dist z a < 3 * (2 * (1 / 1000 : ℝ) ^ 0 / 1000) := by
    have ht := dist_triangle z x a
    norm_num only [pow_zero, mul_one] at hxa ⊢
    linarith
  filter_upwards [isOpen_ball.mem_nhds hza] with w hw
  exact d.cutoff_full 0 w ⟨a, ha, hw⟩

include hF in
/-- Scales vary by less than a factor two on the chosen comparison ball. -/
theorem scale_comparable_on_ball (n : ℕ) {x z : E}
    (hz : z ∈ ball x (partitionScale d.cutoff n x / (1000 * (1 + 1000000 * (M₁ : ℝ))))) :
    partitionScale d.cutoff n x / 2 < partitionScale d.cutoff n z ∧
      partitionScale d.cutoff n z < 2 * partitionScale d.cutoff n x := by
  have hdist : dist z x < partitionScale d.cutoff n x / (1000 * (1 + 1000000 * (M₁ : ℝ))) := hz
  have hden : 0 < 1000 * (1 + 1000000 * (M₁ : ℝ)) := by positivity
  have hmul := (lt_div_iff₀ hden).mp hdist
  have hLip := (d.scale_lipschitz hF n).dist_le_mul z x
  rw [Real.dist_eq] at hLip
  norm_num only [NNReal.coe_mul, NNReal.coe_ofNat] at hLip
  have hneg := neg_le_abs (partitionScale d.cutoff n z - partitionScale d.cutoff n x)
  have hpos := le_abs_self (partitionScale d.cutoff n z - partitionScale d.cutoff n x)
  constructor <;> nlinarith [dist_nonneg (x := z) (y := x), M₁.coe_nonneg]

/-- Every closed active covering piece has its query radius within a factor
1000 of the actual scale at the evaluation point. -/
theorem active_scale_bounds (n : ℕ) (β : Fin (n + 1)) {a z : E}
    (ha : a ∈ d.centers β) (hz : z ∈ tsupport (nestedCutoffPiece d.weight d.cutoff n β a)) :
    (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ (β : ℕ)) ≤ partitionScale d.cutoff n z ∧
      partitionScale d.cutoff n z ≤ 1000 * (2 * (1 / 1000 : ℝ) ^ (β : ℕ)) := by
  let t : ℕ → ℝ := fun i => 2000 * (1 / 1000 : ℝ) ^ i
  have ht : Antitone t := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [t]
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) i]
  have hstep (i : ℕ) : t (i + 1) = (1 / 1000 : ℝ) * t i := by
    dsimp [t]
    rw [pow_succ]
    ring
  have hp (i : ℕ) (w : E) (hw : 0 < d.cutoff (i + 1) w) : d.cutoff i w = 1 :=
    (d.nesting i w (subset_tsupport _ hw.ne')).eq_of_nhds
  have hlevel := tsupport_nestedCutoffPiece_subset d.weight_nonneg d.sum_weight
    d.cutoff_range hp n β ha hz
  have h := nestedCutoffScale_mem_Icc_on_tsupport (fun i => (d.cutoff_smooth i).continuous)
    d.cutoff_range d.nesting ht (q := 1 / 1000) (by norm_num) hstep n β.succ hlevel
  change (1 / 1000 : ℝ) * t ((β : ℕ) + 1) ≤ partitionScale d.cutoff n z ∧
    partitionScale d.cutoff n z ≤ t ((β : ℕ) + 1) / (1 / 1000 : ℝ) at h
  have heq : t ((β : ℕ) + 1) = 2 * (1 / 1000 : ℝ) ^ (β : ℕ) := by
    dsimp [t]
    rw [pow_succ]
    ring
  rw [heq] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- Uniform derivative budgets for the full actual partition, at its own
scale, in the constants used by the projection estimates. -/
theorem partition_derivative_bounds (n : ℕ) (z : E) :
    partitionScale d.cutoff n z *
      (∑ i, ‖fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i) z‖) ≤
        2002000000 * (M₁ : ℝ) ∧
    (partitionScale d.cutoff n z) ^ 2 *
      (∑ i, ‖fderiv ℝ (fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i)) z‖) ≤
        2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2) := by
  have h := sum_norm_fderiv_nestedCutoffPartition_at_scale_full
    (fun β a ha => (d.weight_smooth β a ha).of_le (by norm_num)) d.weight_nonneg
    d.sum_weight d.cutoff_range d.nesting
    (r := fun β => 2 * (1 / 1000 : ℝ) ^ β / 1000) (fun _ => by positivity)
    (q := 1 / 1000) (κ := 1000) (by norm_num) (by norm_num) (by norm_num)
    (fun β => by rw [pow_succ]; ring) d.weight_budget n z
  dsimp only at h
  have heq : (fun β : ℕ => 1000 / (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ β / 1000)) =
      (fun β => 2000 * (1 / 1000 : ℝ) ^ β) := by funext β; ring
  rw [heq] at h
  norm_num only at h
  exact h

/-- The actual projection estimates hold throughout an explicit ball at
the base scale. The coherence error stays at that fixed base and doubled
radius, even when the evaluation point lies outside B1. -/
theorem projection_bounds_on_ball [FiniteDimensional ℝ E]
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x z : E} (hx : x ∈ ball (0 : E) 1)
    (hz : z ∈ ball x (partitionScale d.cutoff n x / (1000 * (1 + 1000000 * (M₁ : ℝ))))) :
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
    ‖d.projection hF n z - (orthogonalProjection P z : E)‖ ≤ 32 * e * R ∧
      ‖fderiv ℝ (d.projection hF n) z - P.direction.starProjection‖ ≤ (1 + 2 * B₁) * (32 * e) ∧
      R * ‖fderiv ℝ (fderiv ℝ (d.projection hF n)) z‖ ≤ (4 * B₁ + 4 * B₂) * (32 * e) := by
  classical
  let R := partitionScale d.cutoff n x
  let Rz := partitionScale d.cutoff n z
  have hr : 0 < R :=
    (by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
      (partitionScale_mem_Icc (fun i => d.cutoff_range i x)
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting x) n).1
  have hs : R / 2 < Rz ∧ Rz < 2 * R := d.scale_comparable_on_ball hF n hz
  have hmul := (lt_div_iff₀ (by positivity :
    0 < 1000 * (1 + 1000000 * (M₁ : ℝ)))).mp (show
      dist z x < R / (1000 * (1 + 1000000 * (M₁ : ℝ))) from hz)
  have hnear : dist z x < R / 1000 := by
    nlinarith [mul_nonneg M₁.coe_nonneg (dist_nonneg (x := z) (y := x))]
  have hzR : z ∈ ball x R := by change dist z x < R; linarith
  have hbase := d.initial_cutoff_eq_one_near hF hx (by
    have hR : R ≤ 2 := d.scale_le_two_on_ball hF n hx
    linarith : dist z x < 1 / 250)
  have hp (β : ℕ) (w : E) (hw : 0 < d.cutoff (β + 1) w) : d.cutoff β w = 1 :=
    (d.nesting β w (subset_tsupport _ hw.ne')).eq_of_nhds
  have hq := partitionQuery_admissible d.cutoff_range
    (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
    (fun β a ha => d.center_core β (a := a) ha) n
  have hquery (i : Option (Σ β : Fin (n + 1), ↥(d.centers β)))
      (hi : z ∈ tsupport (nestedCutoffPartition d.centers d.weight d.cutoff n i)) :
      (partitionQuery d.centers n i).1 ∈ ball x (10000 * R) ∧
        R / 10000 < (partitionQuery d.centers n i).2 ∧
        (partitionQuery d.centers n i).2 < 10000 * R := by
    cases i with
    | none =>
      have hzero : (fun w => 1 - d.cutoff 0 w) =ᶠ[nhds z] (fun _ => 0) := by
        filter_upwards [hbase] with w hw
        simp only [hw, sub_self]
      exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr hzero) hi)
    | some i =>
      have hb := d.active_scale_bounds n i.1 i.2.property hi
      have hdist : dist z (i.2 : E) ≤ 4 * (2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ) / 1000) :=
        d.weight_support i.1 i.2 i.2.property
          (tsupport_nestedCutoffPiece_subset_original d.weight d.cutoff n i.1 i.2 hi)
      change (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ)) ≤ Rz ∧
        Rz ≤ 1000 * (2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ)) at hb
      change (i.2 : E) ∈ ball x (10000 * R) ∧
        R / 10000 < 2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ) ∧
        2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ) < 10000 * R
      refine ⟨?_, ?_, ?_⟩
      · change dist (i.2 : E) x < 10000 * R
        have ht := dist_triangle (i.2 : E) z x
        rw [dist_comm (i.2 : E) z] at ht
        linarith [hb.1, hs.2]
      · linarith [hb.2, hs.1]
      · linarith [hb.1, hs.2]
  have hsum (w : E) := sum_nestedCutoffPartition_eq_one d.sum_weight d.cutoff_range hp n w
  have habs : (∑ i, |nestedCutoffPartition d.centers d.weight d.cutoff n i z|) ≤ 1 := by
    simp_rw [abs_of_nonneg (nestedCutoffPartition_nonneg d.weight_nonneg
      (fun β w => (d.cutoff_range β w).2) n _ z)]
    exact (hsum z).le
  have hb := d.partition_derivative_bounds n z
  have hD0 : 0 ≤ ∑ i, ‖fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i) z‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH0 : 0 ≤ ∑ i,
      ‖fderiv ℝ (fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i)) z‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg
      (fderiv ℝ (fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i)) z)
  have hD : R * (∑ i, ‖fderiv ℝ
      (nestedCutoffPartition d.centers d.weight d.cutoff n i) z‖) ≤
        2 * (2002000000 * (M₁ : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (by linarith [hs.1] : R ≤ 2 * Rz) hD0
    have hh' := hb.1
    change Rz * _ ≤ _ at hh'
    nlinarith
  have hH : R ^ 2 * (∑ i, ‖fderiv ℝ
      (fderiv ℝ (nestedCutoffPartition d.centers d.weight d.cutoff n i)) z‖) ≤
        4 * (2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2)) := by
    have hh := mul_le_mul_of_nonneg_right (by nlinarith [hs.1] : R ^ 2 ≤ 4 * Rz ^ 2) hH0
    have hh' := hb.2
    change Rz ^ 2 * _ ≤ _ at hh'
    nlinarith
  have h := hF.sum_smul_extendedProjection_bounds_of_tsupport hδ (d.original_center hF n)
    hx hr le_rfl (A := 10000) (by norm_num) (by norm_num)
    (fun i => (partitionQuery d.centers n i).1) (fun i => (partitionQuery d.centers n i).2)
    (fun i => (hq i).1) (fun i => (hq i).2)
    (nestedCutoffPartition d.centers d.weight d.cutoff n)
    (contDiff_nestedCutoffPartition (fun β a ha => (d.weight_smooth β a ha).of_le (by norm_num))
      (fun β => (d.cutoff_smooth β).of_le (by norm_num)) n)
    hquery hzR (Filter.Eventually.of_forall hsum) habs hD hH
  dsimp only at h ⊢
  unfold projection partitionProjection
  have hfour (b : ℝ) : 2 * (2 * b) = 4 * b := by ring
  simpa only [show (1000 : ℝ) * 10000 = 10 ^ 7 by norm_num, hfour] using h.2

end Reifenberg.CutoffData
