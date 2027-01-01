/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.PartitionData

/-!
# Exact stabilization of the constructed projection

The scalar weights stabilize away from the new cutoff. Consistent source
choices ensure that the corresponding affine projections stabilize too.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A new level whose cutoff vanishes contributes no new weight, and all
retained planes agree exactly because the source choices are fixed per query. -/
theorem projection_succ_eq_of_cutoff_eq_zero [FiniteDimensional ℝ E] (n : ℕ) {x : E}
    (hx : d.cutoff (n + 1) x = 0) : d.projection hF (n + 1) x = d.projection hF n x := by
  classical
  have hq := partitionQuery_admissible d.cutoff_range
    (antitone_of_nested_cutoffs d.cutoff_range d.nesting)
    (fun β a ha => d.center_core β (a := a) ha)
  have hzero (a : ↥(d.centers (n + 1))) : d.weight (n + 1) a x = 0 := by
    apply le_antisymm _ (d.weight_nonneg _ a a.property x)
    have h := Finset.single_le_sum (fun b hb => d.weight_nonneg (n + 1) b hb x) a.property
    rwa [d.sum_weight, hx] at h
  unfold projection partitionProjection
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_sigma,
    Fin.sum_univ_castSucc]
  dsimp only [nestedCutoffPartition, partitionQuery, Fin.val_castSucc, Fin.val_last]
  have hlast (F : ↥(d.centers (n + 1)) → E) : (∑ a : ↥(d.centers (n + 1)),
      nestedCutoffPiece d.weight d.cutoff (n + 1) (n + 1) a x • F a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _ha
    simp only [nestedCutoffPiece, lt_self_iff_false, ite_false, hzero, zero_smul]
  change _ + ((∑ β : Fin (n + 1), _) + _) = _
  rw [hlast, add_zero]
  congr 1
  · congr 1
    let : Nonempty (extendedPlane c L (partitionScale d.cutoff (n + 1)) 0 2000) :=
      hF.extendedPlane_nonempty (d.original_center hF (n + 1)) (by norm_num)
        (hq (n + 1) none).2
    apply orthogonalProjection_congr _ rfl
    exact extendedPlane_eq_of_admissible c L (hq (n + 1) none).2 (hq n none).2
  · apply Finset.sum_congr rfl
    intro β _hβ
    apply Finset.sum_congr rfl
    intro a _ha
    congr 1
    · unfold nestedCutoffPiece
      by_cases hβ : (β : ℕ) < n
      · simp only [hβ, Nat.lt_trans hβ (Nat.lt_succ_self n), ite_true]
      · have he : (β : ℕ) = n := by omega
        simp only [he, Nat.lt_succ_self, lt_self_iff_false, ite_true, ite_false, hx,
          sub_zero, one_mul]
    · let : Nonempty (extendedPlane c L (partitionScale d.cutoff (n + 1))
          a (2 * (1 / 1000 : ℝ) ^ (β : ℕ))) :=
        hF.extendedPlane_nonempty (d.original_center hF (n + 1)) (by positivity)
          (hq (n + 1) (some ⟨β.castSucc, a⟩)).2
      apply orthogonalProjection_congr _ rfl
      exact extendedPlane_eq_of_admissible c L
        (hq (n + 1) (some ⟨β.castSucc, a⟩)).2 (hq n (some ⟨β, a⟩)).2

/-- The next closed cutoff support lies entirely in the current scale's
minimum region. This supplies an open frozen region without a pointwise-only
support argument. -/
theorem scale_eq_on_next_tsupport (n : ℕ) {x : E}
    (hx : x ∈ tsupport (d.cutoff (n + 1))) :
    partitionScale d.cutoff n x = 2 * (1 / 1000 : ℝ) ^ n := by
  exact d.scale_eq_of_cutoff_eq_one n (d.nesting n x hx).eq_of_nhds

/-- All later stages have the same projection at a point where the first
new cutoff vanishes. No smallness assumption on the plane error is needed. -/
theorem projection_eq_of_le_of_cutoff_eq_zero [FiniteDimensional ℝ E] {n m : ℕ}
    (hnm : n ≤ m) {x : E} (hx : d.cutoff (n + 1) x = 0) :
    d.projection hF m x = d.projection hF n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hz : d.cutoff (m + 1) x = 0 := by
      apply le_antisymm _ (d.cutoff_range (m + 1) x).1
      have h := antitone_of_nested_cutoffs d.cutoff_range d.nesting x (Nat.succ_le_succ hnm)
      dsimp only at h
      rwa [hx] at h
    exact (d.projection_succ_eq_of_cutoff_eq_zero hF m hz).trans ih

/-- Above the current positive floor, all later projection maps agree on
one common neighborhood. Both the weights and the source planes stabilize. -/
theorem projection_eventually_stable [FiniteDimensional ℝ E] (n : ℕ) {x : E}
    (hx : 2 * (1 / 1000 : ℝ) ^ n < partitionScale d.cutoff n x) :
    ∀ᶠ y in nhds x, ∀ m, n ≤ m → d.projection hF m y = d.projection hF n y := by
  have hnot : x ∉ tsupport (d.cutoff (n + 1)) := by
    intro hmem
    rw [d.scale_eq_on_next_tsupport n hmem] at hx
    exact lt_irrefl _ hx
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
  exact fun m hnm => d.projection_eq_of_le_of_cutoff_eq_zero hF hnm hy

include hF in
/-- The previously proved scale-gradient bound gives a global Lipschitz
constant, uniform over the finite stages. -/
theorem scale_lipschitz (n : ℕ) :
    LipschitzWith (1000000 * M₁) (partitionScale d.cutoff n) := by
  have h := d.scale_properties hF.cutoff_lipschitz (fun x hx => (hF.cutoff_bounds x hx).2) n
  apply lipschitzWith_of_nnnorm_fderiv_le (h.1.differentiable (by simp))
  intro x
  exact_mod_cast h.2.2.1 x

/-- Exact stabilization holds on an explicit ball at the working scale,
simultaneously for all later stages. -/
theorem projection_stable_on_ball [FiniteDimensional ℝ E] (n : ℕ) {x : E}
    (hx : 2 * (2 * (1 / 1000 : ℝ) ^ n) < partitionScale d.cutoff n x) :
    ∀ z ∈ ball x (partitionScale d.cutoff n x / (2 * (1 + 1000000 * (M₁ : ℝ)))),
      ∀ m, n ≤ m → d.projection hF m z = d.projection hF n z := by
  intro z hz m hnm
  have hdist : dist z x < partitionScale d.cutoff n x / (2 * (1 + 1000000 * (M₁ : ℝ))) := hz
  have hden : 0 < 2 * (1 + 1000000 * (M₁ : ℝ)) := by positivity
  have hmul := (lt_div_iff₀ hden).mp hdist
  have hLip := (d.scale_lipschitz hF n).dist_le_mul z x
  rw [Real.dist_eq] at hLip
  norm_num only [NNReal.coe_mul, NNReal.coe_ofNat] at hLip
  have habs := neg_le_abs (partitionScale d.cutoff n z - partitionScale d.cutoff n x)
  have hscale : 2 * (1 / 1000 : ℝ) ^ n < partitionScale d.cutoff n z := by
    nlinarith [dist_nonneg (x := z) (y := x)]
  exact (d.projection_eventually_stable hF n hscale).self_of_nhds m hnm

end Reifenberg.CutoffData
