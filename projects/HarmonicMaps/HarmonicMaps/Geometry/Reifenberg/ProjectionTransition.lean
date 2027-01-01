/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ProjectionNeighborhood

/-!
# The difference between successive actual projections

The new terminal level is compared with the old scale, which is exactly
at its minimum on that level's support. The same local coherence window
therefore controls both projection maps.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual scale can decrease by at most the fixed mesh ratio in one
refinement. This converts transition estimates to the new stage's scale. -/
theorem scale_le_mul_succ (n : ℕ) (x : E) :
    partitionScale d.cutoff n x ≤ 1000 * partitionScale d.cutoff (n + 1) x := by
  have hdiff := nestedCutoffScale_succ_sub
    (fun i => 2000 * (1 / 1000 : ℝ) ^ i) d.cutoff n x
  change partitionScale d.cutoff (n + 1) x - partitionScale d.cutoff n x = _ at hdiff
  have hlo := (partitionScale_mem_Icc (fun i => d.cutoff_range i x)
    (antitone_of_nested_cutoffs d.cutoff_range d.nesting x) (n + 1)).1
  have hcut := (d.cutoff_range (n + 1) x).2
  have hp : 0 ≤ (1 / 1000 : ℝ) ^ n := pow_nonneg (by norm_num) n
  simp only [pow_succ] at hdiff hlo
  nlinarith [mul_le_mul_of_nonneg_left hcut hp]

/-- Active pieces in the next partition remain comparable with the old
scale. On the new terminal support the old scale equals its exact floor. -/
theorem active_scale_bounds_succ (n : ℕ) (β : Fin (n + 2)) {a z : E}
    (ha : a ∈ d.centers β) (hz : z ∈ tsupport (nestedCutoffPiece d.weight d.cutoff (n + 1) β a)) :
    (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ (β : ℕ)) ≤ partitionScale d.cutoff n z ∧
      partitionScale d.cutoff n z ≤ 1000 * (2 * (1 / 1000 : ℝ) ^ (β : ℕ)) := by
  by_cases hβ : (β : ℕ) ≤ n
  · let j : Fin (n + 1) := ⟨β, by omega⟩
    have hj : (j : ℕ) = β := rfl
    have hsub : tsupport (nestedCutoffPiece d.weight d.cutoff (n + 1) β a) ⊆
        tsupport (nestedCutoffPiece d.weight d.cutoff n j a) := by
      by_cases hlt : (β : ℕ) < n
      · have heq : nestedCutoffPiece d.weight d.cutoff (n + 1) β a =
            nestedCutoffPiece d.weight d.cutoff n j a := by
          funext w
          simp only [nestedCutoffPiece, hj, hlt, Nat.lt_trans hlt (Nat.lt_succ_self n), ite_true]
        rw [heq]
      · have hval : (j : ℕ) = n := by omega
        have heq : nestedCutoffPiece d.weight d.cutoff n j a = d.weight β a := by
          funext w
          simp only [nestedCutoffPiece, hval, lt_self_iff_false, ite_false]
          exact congrArg (fun i : ℕ => d.weight i a w) (hval.symm.trans hj)
        rw [heq]
        exact tsupport_nestedCutoffPiece_subset_original d.weight d.cutoff (n + 1) β a
    exact d.active_scale_bounds n j ha (hsub hz)
  · have heq : β = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst β
    have hp (i : ℕ) (w : E) (hw : 0 < d.cutoff (i + 1) w) : d.cutoff i w = 1 :=
      (d.nesting i w (subset_tsupport _ hw.ne')).eq_of_nhds
    have hlevel := tsupport_nestedCutoffPiece_subset d.weight_nonneg d.sum_weight
      d.cutoff_range hp (n + 1) (Fin.last (n + 1)) ha hz
    have hcut : z ∈ tsupport (d.cutoff (n + 1)) := by
      have heq : nestedCutoffWeight d.cutoff (n + 1) (Fin.last (n + 1)).succ =
          d.cutoff (n + 1) := by
        funext w
        simpa only [Fin.succ_last] using nestedCutoffWeight_last d.cutoff (n + 1) w
      rwa [heq] at hlevel
    rw [d.scale_eq_on_next_tsupport n hcut]
    simp only [Fin.val_last, pow_succ]
    constructor <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n]

/-- Successive actual projection maps differ by the local coherence error
times the old working scale, throughout the same comparison ball. -/
theorem norm_projection_succ_sub_le [FiniteDimensional ℝ E]
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x z : E} (hx : x ∈ ball (0 : E) 1)
    (hz : z ∈ ball x (partitionScale d.cutoff n x / (1000 * (1 + 1000000 * (M₁ : ℝ))))) :
    let R := partitionScale d.cutoff n x
    let e := (coherenceError (ball 0 1) c L x (2 * R) (10 ^ 7)).toReal
    ‖d.projection hF (n + 1) z - d.projection hF n z‖ ≤ 64 * e * R := by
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
  have hmono : partitionScale d.cutoff (n + 1) x ≤ R :=
    (d.scale_properties hF.cutoff_lipschitz (fun y hy => (hF.cutoff_bounds y hy).2) n).2.2.2.2 x
  have hp (β : ℕ) (w : E) (hw : 0 < d.cutoff (β + 1) w) : d.cutoff β w = 1 :=
    (d.nesting β w (subset_tsupport _ hw.ne')).eq_of_nhds
  have hq := partitionQuery_admissible d.cutoff_range
    (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
    (fun β a ha => d.center_core β (a := a) ha) (n + 1)
  have hquery (i : Option (Σ β : Fin (n + 2), ↥(d.centers β)))
      (hi : z ∈ tsupport (nestedCutoffPartition d.centers d.weight d.cutoff (n + 1) i)) :
      (partitionQuery d.centers (n + 1) i).1 ∈ ball x (10000 * R) ∧
        R / 10000 < (partitionQuery d.centers (n + 1) i).2 ∧
        (partitionQuery d.centers (n + 1) i).2 < 10000 * R := by
    cases i with
    | none =>
      have hzero : (fun w => 1 - d.cutoff 0 w) =ᶠ[nhds z] (fun _ => 0) := by
        filter_upwards [hbase] with w hw
        simp only [hw, sub_self]
      exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr hzero) hi)
    | some i =>
      have hb := d.active_scale_bounds_succ n i.1 i.2.property hi
      have hdist : dist z (i.2 : E) ≤ 4 * (2 * (1 / 1000 : ℝ) ^ (i.1 : ℕ) / 1000) :=
        d.weight_support i.1 i.2 i.2.property
          (tsupport_nestedCutoffPiece_subset_original d.weight d.cutoff (n + 1) i.1 i.2 hi)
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
  have hsum (w : E) := sum_nestedCutoffPartition_eq_one d.sum_weight d.cutoff_range hp (n + 1) w
  have habs : (∑ i, |nestedCutoffPartition d.centers d.weight d.cutoff (n + 1) i z|) ≤ 1 := by
    simp_rw [abs_of_nonneg (nestedCutoffPartition_nonneg d.weight_nonneg
      (fun β w => (d.cutoff_range β w).2) (n + 1) _ z)]
    exact (hsum z).le
  have hnew := hF.sum_smul_extendedProjection_bounds_of_tsupport hδ
    (d.original_center hF (n + 1)) hx hr hmono (A := 10000) (by norm_num) (by norm_num)
    (fun i => (partitionQuery d.centers (n + 1) i).1)
    (fun i => (partitionQuery d.centers (n + 1) i).2) (fun i => (hq i).1) (fun i => (hq i).2)
    (nestedCutoffPartition d.centers d.weight d.cutoff (n + 1))
    (contDiff_nestedCutoffPartition (fun β a ha => (d.weight_smooth β a ha).of_le (by norm_num))
      (fun β => (d.cutoff_smooth β).of_le (by norm_num)) (n + 1))
    hquery hzR (Filter.Eventually.of_forall hsum) habs le_rfl le_rfl
  let P := extendedPlane c L (partitionScale d.cutoff n) x R
  let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) x R
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) hr le_rfl
  let : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1)) hr hmono
  let e := (coherenceError (ball 0 1) c L x (2 * R) (10 ^ 7)).toReal
  have hvalue : ‖d.projection hF (n + 1) z - (orthogonalProjection Q z : E)‖ ≤ 32 * e * R := by
    dsimp only at hnew
    unfold projection partitionProjection
    simpa only [show (1000 : ℝ) * 10000 = 10 ^ 7 by norm_num] using hnew.2.1
  have heq : Q = P := extendedPlane_eq_of_admissible c L hmono le_rfl
  have hproj : (orthogonalProjection Q z : E) = (orthogonalProjection P z : E) :=
    orthogonalProjection_congr heq rfl
  rw [hproj] at hvalue
  have hold := d.projection_bounds_on_ball hF hδ n hx hz
  dsimp only at hold ⊢
  have hold' : ‖d.projection hF n z - (orthogonalProjection P z : E)‖ ≤ 32 * e * R := hold.1
  have htri := norm_sub_le (d.projection hF (n + 1) z - (orthogonalProjection P z : E))
    (d.projection hF n z - (orthogonalProjection P z : E))
  have hid : (d.projection hF (n + 1) z - (orthogonalProjection P z : E)) -
      (d.projection hF n z - (orthogonalProjection P z : E)) =
        d.projection hF (n + 1) z - d.projection hF n z := by abel
  rw [hid] at htri
  change ‖d.projection hF (n + 1) z - d.projection hF n z‖ ≤ 64 * e * R
  linarith

/-- The successive-map error at the base point in units of the new scale. -/
theorem norm_projection_succ_sub_le_new_scale [FiniteDimensional ℝ E]
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    let R := partitionScale d.cutoff n x
    let e := (coherenceError (ball 0 1) c L x (2 * R) (10 ^ 7)).toReal
    ‖d.projection hF (n + 1) x - d.projection hF n x‖ ≤
      64000 * e * partitionScale d.cutoff (n + 1) x := by
  have hr : 0 < partitionScale d.cutoff n x :=
    (by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
      (partitionScale_mem_Icc (fun i => d.cutoff_range i x)
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting x) n).1
  have h := d.norm_projection_succ_sub_le hF hδ n hx (mem_ball_self (by positivity))
  dsimp only at h ⊢
  have hm := mul_le_mul_of_nonneg_left (d.scale_le_mul_succ n x)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (ENNReal.toReal_nonneg
      (a := coherenceError (ball 0 1) c L x (2 * partitionScale d.cutoff n x) (10 ^ 7))))
  nlinarith

end Reifenberg.CutoffData
