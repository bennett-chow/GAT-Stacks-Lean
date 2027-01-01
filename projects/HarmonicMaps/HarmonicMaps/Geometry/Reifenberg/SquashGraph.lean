/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash
import HarmonicMaps.Geometry.Reifenberg.ExtendedProjection
import HarmonicMaps.Analysis.InnerProductSpace.WeightedAffineGraphImage

/-!
# Actual stopped squash images of local graph patches

The active affine comparisons come from the original Reifenberg family and the
chosen cutoff data. One actual image graph has reset bounds on a full-coverage
core and rough bounds on the entire patch. The old graph, its comparison-ball
containment, and its full-coverage core remain explicit induction hypotheses.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual stopped transition sends a controlled local patch to its exact
image graph. The core reset and transition estimates concern the same witness;
all active-plane estimates are derived from the original family. -/
theorem exists_squash_image_graph
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ n) :
    let r := 2 * (1 / 1000 : ℝ) ^ n
    let A := extendedPlane c L (partitionScale d.cutoff n) x r
    letI : NormedSpace ℝ A.direction := A.direction.normedSpace
    letI : NormedSpace ℝ A.directionᗮ := A.directionᗮ.normedSpace
    let η := (coherenceError (ball 0 1) c L x (2 * r) 10000).toReal
    let ε : ℝ≥0 := ⟨32 * η, by positivity⟩
    let M : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
    let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
    κ < 1 → ∀ (a : A) (u : A.direction → A.directionᗮ) (U V : Set A.direction),
      IsOpen U → Convex ℝ U → V ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ y ∈ U, ‖fderiv ℝ u y‖ ≤ 1) →
      (∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 / r) →
      (∀ y ∈ U, (a : E) + (y : E) + (u y : E) ∈ ball x r) →
      (∀ y ∈ V, d.cutoff n =ᶠ[nhds ((a : E) + (y : E) + (u y : E))] (fun _ => 1)) →
      let R : A.direction → E := fun y => (a : E) + (y : E) + (u y : E)
      let H : A.direction → A.direction := fun y =>
        A.direction.orthogonalProjectionOnto (d.squash hF n (R y) - a)
      ∃ g : A.direction → A.directionᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
        (d.squash hF n ∘ R) '' U =
          (fun y : A.direction => (a : E) + (y : E) + (g y : E)) '' (H '' U) ∧
        (∀ y ∈ U, g (H y) = A.directionᗮ.orthogonalProjectionOnto (d.squash hF n (R y) - a)) ∧
        (∀ y ∈ V, ‖fderiv ℝ g (H y)‖ ≤ (κ : ℝ) / (1 - (κ : ℝ))) ∧
        (∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ g) (H y)‖ ≤
          2 * (κ : ℝ) / (r * (1 - (κ : ℝ)) ^ 3)) ∧
        (∀ y ∈ V, ‖g (H y)‖ ≤ 2 * (ε : ℝ) * r) ∧
        (∀ y ∈ U, ‖H y - y‖ ≤ 2 * (ε : ℝ) * r) ∧
        LipschitzOnWith κ (fun y => H y - y) U ∧
        (∀ y ∈ U, dist (d.squash hF n (R y)) (R y) ≤ (ε : ℝ) * r + ‖u y‖) ∧
        InjOn (d.squash hF n ∘ R) U ∧ IsOpen (H '' U) ∧
        (∀ (q : A.direction) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
          closedBall (H q) ((1 - (κ : ℝ)) * t) ⊆ H '' U) ∧
        (∀ y ∈ U, ‖g (H y)‖ ≤ 2 * ‖u y‖ + 2 * (ε : ℝ) * r) ∧
        ∀ y ∈ U,
          let B := ‖u y‖ / r
          let S := ‖fderiv ℝ u y‖
          let J := r * ‖fderiv ℝ (fderiv ℝ u) y‖
          let K := (1 - (κ : ℝ))⁻¹
          let V₁ := 2 * S + (M : ℝ) * B + κ
          let H₂ := (κ : ℝ) * (1 + J)
          let V₂ := 2 * J + 2 * (M : ℝ) * S + (M : ℝ) * (1 + J) * B + H₂
          ‖fderiv ℝ g (H y)‖ ≤ V₁ * K ∧
            r * ‖fderiv ℝ (fderiv ℝ g) (H y)‖ ≤ V₁ * H₂ * K ^ 3 + V₂ * K ^ 2 := by
  classical
  let r := 2 * (1 / 1000 : ℝ) ^ n
  let A := extendedPlane c L (partitionScale d.cutoff n) x r
  let : NormedSpace ℝ A.direction := A.direction.normedSpace
  let : NormedSpace ℝ A.directionᗮ := A.directionᗮ.normedSpace
  let η := (coherenceError (ball 0 1) c L x (2 * r) 10000).toReal
  let ε : ℝ≥0 := ⟨32 * η, by positivity⟩
  let M : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
  let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
  dsimp only
  intro hκ a u U V hU hUc hVU hu hu1 hu2 hball hcore
  let R : A.direction → E := fun y => (a : E) + (y : E) + (u y : E)
  let : Nonempty A := ⟨a⟩
  have hr : 0 < r := by dsimp [r]; positivity
  have hσr : partitionScale d.cutoff n x ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hcx).eq_of_nhds]
  have hσa (q : ↥(d.centers n)) : partitionScale d.cutoff n q ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.center_core n q.property)]
  let Q (q : ↥(d.centers n)) := extendedPlane c L (partitionScale d.cutoff n) q r
  let : ∀ q, Nonempty (Q q) := fun q =>
    hF.extendedPlane_nonempty (d.original_center hF n) hr (hσa q)
  let φ (q : ↥(d.centers n)) : E → ℝ := d.weight n q
  let T (q : ↥(d.centers n)) : E →L[ℝ] E := (Q q).direction.starProjection
  let b (q : ↥(d.centers n)) : E := (orthogonalProjection (Q q) 0 : E)
  have hsum (z : E) : (∑ q : ↥(d.centers n), φ q z) = d.cutoff n z := by
    calc
      _ = ∑ q ∈ d.centers n, d.weight n q z :=
        Finset.sum_coe_sort (d.centers n) (fun q => d.weight n q z)
      _ = _ := d.sum_weight n z
  have hcomp (y : A.direction) (hy : y ∈ U) (q : ↥(d.centers n))
      (hq : R y ∈ tsupport (φ q)) :
      ‖(orthogonalProjection (Q q) (R y) : E) - (orthogonalProjection A (R y) : E)‖ ≤
          (ε : ℝ) * r ∧ ‖T q - A.direction.starProjection‖ ≤ ε := by
    have hqz : dist (R y) q ≤ 4 * (r / 1000) := d.weight_support n q q.property hq
    have hzx : dist (R y) x < r := hball y hy
    have ht := dist_triangle (q : E) (R y) x
    rw [dist_comm (q : E) (R y)] at ht
    have hqball : (q : E) ∈ ball x (10 * r) := by
      change dist (q : E) x < 10 * r
      linarith
    have h := hF.extendedProjection_bounds hδ (d.original_center hF n) hx hr hσr
      (A := 10) (by norm_num) (by norm_num) hqball (hσa q)
      (by linarith : r / 10 < r) (by linarith : r < 10 * r) (hball y hy)
    dsimp only at h
    have hεval : (ε : ℝ) = 32 * η := rfl
    rw [hεval]
    simpa only [Q, T, R, A, η,
      show (1000 : ℝ) * 10 = 10000 by norm_num] using h
  have hproj (y : A.direction) : (orthogonalProjection A (R y) : E) = (a : E) + (y : E) := by
    have ha : A.direction.starProjection (a : E) + (orthogonalProjection A 0 : E) = a := by
      rw [← A.orthogonalProjection_eq_starProjection_add]
      exact orthogonalProjection_eq_self_iff.mpr a.property
    rw [A.orthogonalProjection_eq_starProjection_add]
    dsimp only [R]
    rw [map_add, map_add, A.direction.starProjection_mem_subspace_eq_self,
      A.direction.starProjection_apply_eq_zero_iff.mpr (u y).property, add_zero]
    calc
      _ = (A.direction.starProjection (a : E) + (orthogonalProjection A 0 : E)) + (y : E) := by
        abel
      _ = _ := by rw [ha]
  have hlinear (y : A.direction) (hy : y ∈ U) (q : ↥(d.centers n))
      (_ : q ∈ (Finset.univ : Finset ↥(d.centers n)))
      (hq : (a : E) + (y : E) + (u y : E) ∈ tsupport (φ q)) :
      ‖T q - A.direction.starProjection‖ ≤ ε := (hcomp y hy q hq).2
  have haffine (y : A.direction) (hy : y ∈ U) (q : ↥(d.centers n))
      (_ : q ∈ (Finset.univ : Finset ↥(d.centers n)))
      (hq : (a : E) + (y : E) + (u y : E) ∈ tsupport (φ q)) :
      ‖T q ((a : E) + (y : E) + (u y : E)) + b q - ((a : E) + (y : E))‖ ≤ (ε : ℝ) * r := by
    change ‖(Q q).direction.starProjection (R y) + (orthogonalProjection (Q q) 0 : E) -
      ((a : E) + (y : E))‖ ≤ _
    rw [← (Q q).orthogonalProjection_eq_starProjection_add, ← hproj y]
    exact (hcomp y hy q hq).1
  have hweight (y : A.direction) (_ : y ∈ U) : ∑ q, |φ q (R y)| ≤ 1 := by
    dsimp only [φ]
    simp_rw [abs_of_nonneg (d.weight_nonneg n _ (Subtype.prop _) (R y))]
    change (∑ q, φ q (R y)) ≤ 1
    rw [hsum]
    exact (d.cutoff_range n (R y)).2
  have hcut1 (y : A.direction) (_ : y ∈ U) :
      r * ∑ q, ‖fderiv ℝ (φ q) (R y)‖ ≤ (1000 * M₁ : ℝ≥0) := by
    have he := Finset.sum_coe_sort (d.centers n) (fun q => ‖fderiv ℝ (d.weight n q) (R y)‖)
    rw [he]
    have hb := (d.weight_budget n (R y)).1
    change r * _ ≤ 1000 * (M₁ : ℝ)
    dsimp [r]
    linarith
  have hcut2 (y : A.direction) (_ : y ∈ U) :
      r ^ 2 * ∑ q, ‖fderiv ℝ (fderiv ℝ (φ q)) (R y)‖ ≤ (1000000 * M₂ : ℝ≥0) := by
    have he := Finset.sum_coe_sort (d.centers n)
      (fun q => ‖fderiv ℝ (fderiv ℝ (d.weight n q)) (R y)‖)
    rw [he]
    have hb := (d.weight_budget n (R y)).2
    change r ^ 2 * _ ≤ 1000000 * (M₂ : ℝ)
    dsimp [r]
    nlinarith
  have hcover (y : A.direction) (hy : y ∈ V) :
      ∀ᶠ z in nhds ((a : E) + (y : E) + (u y : E)), ∑ q, φ q z = 1 :=
    (hcore y hy).mono fun z hz => (hsum z).trans hz
  have hM : 2 * (1000 * M₁) + 4 * (1000000 * M₂) = M := by dsimp [M]; ring
  have hbudget : (1 + 3 * (2 * (1000 * M₁) + 4 * (1000000 * M₂))) * (2 * ε) ≤ κ := by
    rw [hM]
  have hsquash : (fun z => z + ∑ q, φ q z • (T q z + b q - z)) = d.squash hF n := by
    funext z
    unfold squash
    congr 1
    apply Finset.sum_congr rfl
    intro q _hq
    rw [(Q q).orthogonalProjection_eq_starProjection_add]
  have hsquashpoint (z : E) : z + ∑ q, φ q z • (T q z + b q - z) = d.squash hF n z :=
    congrFun hsquash z
  have h := A.direction.exists_contDiffOn_graph_weighted_affine_image_at_scale
    (a : E) Finset.univ φ T b (ε := ε) (M₁ := 1000 * M₁) (M₂ := 1000000 * M₂) (c := κ)
    hr hU hUc hVU hu (fun q _ => (d.weight_smooth n q q.property).of_le (by norm_num))
    hκ hbudget hu1 hu2 hweight hcut1 hcut2 hlinear haffine hcover
  simpa only [hsquash, hsquashpoint, hM] using h

end Reifenberg.CutoffData
