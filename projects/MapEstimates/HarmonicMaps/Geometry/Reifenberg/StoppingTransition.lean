/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash
import HarmonicMaps.Geometry.Reifenberg.StoppingProjection
import HarmonicMaps.Analysis.InnerProductSpace.WeightedAffineGraphImage

/-!
# An actual partial transition over a fixed strict stopping reference

The original stopping-scale comparisons from Chapter6 (book v40,
`l:reifenberg:stopping_comparisons`) supply the active affine estimates.
The actual transition retains every affine projection offset. Applying the
weighted-affine graph engine with an empty reset core keeps its genuine
partial-coverage bounds on the entire input chart; it does not alter the cutoff.

One graph witness carries the exact image over the horizontal image, C²,
coverage, height and both rough jets. No restriction of the output graph is
identified with the image of the whole original input disk. The clipping and
finite two-transition assembly are separate consumers.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- One actual partial-coverage transition transports a chart over the fixed
strict stopping-reference plane. The chart origin is retained, and all active
plane comparisons and scale-normalized cutoff budgets are derived from the
original family and actual cutoff data. -/
theorem exists_stopping_transition_graph
    (hδ : (δ : ℝ) ≤ 1 / 16) (j : ℕ) {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x)
    (htlo : c x / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ j)
    (hthi : 2 * (1 / 1000 : ℝ) ^ j ≤ 1000 * c x) :
    let r := c x
    let Q := L x (min ((101 / 100 : ℝ) * r) ((r + 2) / 2))
    letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
    letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
    let η := (coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal
    let ε : ℝ≥0 := ⟨2 * η, by positivity⟩
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
    κ < 1 → ∀ (a : Q) (u : Q.direction → Q.directionᗮ) (U : Set Q.direction),
      IsOpen U → Convex ℝ U → ContDiffOn ℝ 2 u U →
      (∀ y ∈ U, ‖fderiv ℝ u y‖ ≤ 1) →
      (∀ y ∈ U, (a : E) + (y : E) + (u y : E) ∈ ball x r) →
      let R : Q.direction → E := fun y => (a : E) + (y : E) + (u y : E)
      let H : Q.direction → Q.direction := fun y =>
        Q.direction.orthogonalProjectionOnto (d.squash hF j (R y) - a)
      ∃ g : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
        (d.squash hF j ∘ R) '' U =
          (fun y : Q.direction => (a : E) + (y : E) + (g y : E)) '' (H '' U) ∧
        (∀ y ∈ U, g (H y) = Q.directionᗮ.orthogonalProjectionOnto
          (d.squash hF j (R y) - a)) ∧
        (∀ y ∈ U, ‖H y - y‖ ≤ 4 * η * r) ∧
        LipschitzOnWith κ (fun y => H y - y) U ∧
        (∀ y ∈ U, dist (d.squash hF j (R y)) (R y) ≤ 2 * η * r + ‖u y‖) ∧
        InjOn (d.squash hF j ∘ R) U ∧ IsOpen (H '' U) ∧
        (∀ (z : Q.direction) (s : ℝ), 0 ≤ s → closedBall z s ⊆ U →
          closedBall (H z) ((1 - (κ : ℝ)) * s) ⊆ H '' U) ∧
        (∀ y ∈ U, ‖g (H y)‖ ≤ 2 * ‖u y‖ + 4 * η * r) ∧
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
  let r := c x
  let t := 2 * (1 / 1000 : ℝ) ^ j
  let Q := L x (min ((101 / 100 : ℝ) * r) ((r + 2) / 2))
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  let η := (coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal
  let ε : ℝ≥0 := ⟨2 * η, by positivity⟩
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
  dsimp only
  intro hκ a u U hU hUc hu hu1 hball
  let R : Q.direction → E := fun y => (a : E) + (y : E) + (u y : E)
  let : Nonempty Q := ⟨a⟩
  have hr : 0 < r := hc
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have ht : 0 < t := by dsimp [t]; positivity
  have hσb (b : ↥(d.centers j)) : partitionScale d.cutoff j b ≤ t := by
    rw [d.scale_eq_of_cutoff_eq_one j (d.center_core j b.property)]
  let P (b : ↥(d.centers j)) := extendedPlane c L (partitionScale d.cutoff j) b t
  let : ∀ b, Nonempty (P b) := fun b =>
    hF.extendedPlane_nonempty (d.original_center hF j) ht (hσb b)
  let φ (b : ↥(d.centers j)) : E → ℝ := d.weight j b
  let T (b : ↥(d.centers j)) : E →L[ℝ] E := (P b).direction.starProjection
  let p (b : ↥(d.centers j)) : E := (orthogonalProjection (P b) 0 : E)
  have hsum (z : E) : (∑ b : ↥(d.centers j), φ b z) = d.cutoff j z := by
    calc
      _ = ∑ b ∈ d.centers j, d.weight j b z :=
        Finset.sum_coe_sort (d.centers j) (fun b => d.weight j b z)
      _ = _ := d.sum_weight j z
  have hcomp (y : Q.direction) (hy : y ∈ U) (b : ↥(d.centers j))
      (hb : R y ∈ tsupport (φ b)) :
      ‖(orthogonalProjection (P b) (R y) : E) - (orthogonalProjection Q (R y) : E)‖ ≤
          (ε : ℝ) * r ∧ ‖T b - Q.direction.starProjection‖ ≤ ε := by
    have hzb : dist (R y) b ≤ 4 * (t / 1000) := d.weight_support j b b.property hb
    have hzx : dist (R y) x < r := hball y hy
    have htri := dist_triangle (b : E) (R y) x
    rw [dist_comm (b : E) (R y)] at htri
    have hbx : dist (b : E) x ≤ 5 * c x := by
      change t ≤ 1000 * r at hthi
      change dist (b : E) x ≤ 5 * r
      linarith
    have h := d.extendedProjection_bounds_at_stopping_reference hF hδ j hx hc
      htlo hthi hbx (hσb b) (hball y hy)
    dsimp only at h
    constructor
    · exact h.1
    · exact h.2.trans (by change η ≤ 2 * η; linarith [hη])
  have hproj (y : Q.direction) : (orthogonalProjection Q (R y) : E) = (a : E) + (y : E) := by
    have ha : Q.direction.starProjection (a : E) + (orthogonalProjection Q 0 : E) = a := by
      rw [← Q.orthogonalProjection_eq_starProjection_add]
      exact orthogonalProjection_eq_self_iff.mpr a.property
    rw [Q.orthogonalProjection_eq_starProjection_add]
    dsimp only [R]
    rw [map_add, map_add, Q.direction.starProjection_mem_subspace_eq_self,
      Q.direction.starProjection_apply_eq_zero_iff.mpr (u y).property, add_zero]
    calc
      _ = (Q.direction.starProjection (a : E) + (orthogonalProjection Q 0 : E)) + (y : E) := by
        abel
      _ = _ := by rw [ha]
  have hlinear (y : Q.direction) (hy : y ∈ U) (b : ↥(d.centers j))
      (_ : b ∈ (Finset.univ : Finset ↥(d.centers j)))
      (hb : (a : E) + (y : E) + (u y : E) ∈ tsupport (φ b)) :
      ‖T b - Q.direction.starProjection‖ ≤ ε := (hcomp y hy b hb).2
  have haffine (y : Q.direction) (hy : y ∈ U) (b : ↥(d.centers j))
      (_ : b ∈ (Finset.univ : Finset ↥(d.centers j)))
      (hb : (a : E) + (y : E) + (u y : E) ∈ tsupport (φ b)) :
      ‖T b ((a : E) + (y : E) + (u y : E)) + p b - ((a : E) + (y : E))‖ ≤
        (ε : ℝ) * r := by
    change ‖(P b).direction.starProjection (R y) + (orthogonalProjection (P b) 0 : E) -
      ((a : E) + (y : E))‖ ≤ _
    rw [← (P b).orthogonalProjection_eq_starProjection_add, ← hproj y]
    exact (hcomp y hy b hb).1
  have hweight (y : Q.direction) (_ : y ∈ U) : ∑ b, |φ b (R y)| ≤ 1 := by
    dsimp only [φ]
    simp_rw [abs_of_nonneg (d.weight_nonneg j _ (Subtype.prop _) (R y))]
    change (∑ b, φ b (R y)) ≤ 1
    rw [hsum]
    exact (d.cutoff_range j (R y)).2
  have hrscale : r ≤ 1000000 * (t / 1000) := by
    change r / 1000 ≤ t at htlo
    linarith
  have hcut1 (y : Q.direction) (_ : y ∈ U) :
      r * ∑ b, ‖fderiv ℝ (φ b) (R y)‖ ≤ (1000000 * M₁ : ℝ≥0) := by
    have he := Finset.sum_coe_sort (d.centers j) (fun b => ‖fderiv ℝ (d.weight j b) (R y)‖)
    rw [he]
    have hb := (d.weight_budget j (R y)).1
    change (t / 1000) * _ ≤ (M₁ : ℝ) at hb
    change r * _ ≤ 1000000 * (M₁ : ℝ)
    calc
      _ ≤ (1000000 * (t / 1000)) *
          (∑ b ∈ d.centers j, ‖fderiv ℝ (d.weight j b) (R y)‖) :=
        mul_le_mul_of_nonneg_right hrscale (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ 1000000 * (M₁ : ℝ) := by nlinarith [hb]
  have hrscale2 : r ^ 2 ≤ 1000000000000 * (t / 1000) ^ 2 := by
    have h := (sq_le_sq₀ hr.le (by positivity : 0 ≤ 1000000 * (t / 1000))).mpr hrscale
    norm_num only [mul_pow] at h
    exact h
  have hcut2 (y : Q.direction) (_ : y ∈ U) :
      r ^ 2 * ∑ b, ‖fderiv ℝ (fderiv ℝ (φ b)) (R y)‖ ≤
        (1000000000000 * M₂ : ℝ≥0) := by
    have he := Finset.sum_coe_sort (d.centers j)
      (fun b => ‖fderiv ℝ (fderiv ℝ (d.weight j b)) (R y)‖)
    rw [he]
    have hb := (d.weight_budget j (R y)).2
    change (t / 1000) ^ 2 * _ ≤ (M₂ : ℝ) at hb
    change r ^ 2 * _ ≤ 1000000000000 * (M₂ : ℝ)
    calc
      _ ≤ (1000000000000 * (t / 1000) ^ 2) *
          (∑ b ∈ d.centers j, ‖fderiv ℝ (fderiv ℝ (d.weight j b)) (R y)‖) :=
        mul_le_mul_of_nonneg_right hrscale2
          (Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ 1000000000000 * (M₂ : ℝ) := by nlinarith [hb]
  have hM : 2 * (1000000 * M₁) + 4 * (1000000000000 * M₂) = M := by dsimp [M]; ring
  have hbudget : (1 + 3 * (2 * (1000000 * M₁) + 4 * (1000000000000 * M₂))) *
      (2 * ε) ≤ κ := by rw [hM]
  have hsquash : (fun z => z + ∑ b, φ b z • (T b z + p b - z)) = d.squash hF j := by
    funext z
    unfold squash
    congr 1
    apply Finset.sum_congr rfl
    intro b _hb
    rw [(P b).orthogonalProjection_eq_starProjection_add]
  have hsquashpoint (z : E) : z + ∑ b, φ b z • (T b z + p b - z) = d.squash hF j z :=
    congrFun hsquash z
  have h := Q.direction.exists_contDiffOn_graph_weighted_affine_image_at_scale
    (a : E) Finset.univ φ T p (A := ∅) (ε := ε)
    (M₁ := 1000000 * M₁) (M₂ := 1000000000000 * M₂) (c := κ)
    hr hU hUc (by simp) hu (fun b _ => (d.weight_smooth j b b.property).of_le (by norm_num))
    hκ hbudget hu1 (by simp) hweight hcut1 hcut2 hlinear haffine (by simp)
  have hεval : (ε : ℝ) = 2 * η := rfl
  have hηtwice : 2 * (2 * η) = 4 * η := by ring
  simpa only [hsquash, hsquashpoint, hM, hεval, hηtwice,
    mem_empty_iff_false, false_implies, forall_const, and_true, true_and] using h

end Reifenberg.CutoffData
