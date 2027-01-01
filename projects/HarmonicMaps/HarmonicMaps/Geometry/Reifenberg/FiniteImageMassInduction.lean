/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteTransitionMass
import HarmonicMaps.Geometry.Reifenberg.FiniteImages
import HarmonicMaps.MeasureTheory.LocalMass
import HarmonicMaps.Geometry.Reifenberg.TrajectoryDistortion
import HarmonicMaps.MeasureTheory.SharpSphericalImage
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Conditional interior mass induction for the actual finite images

Source: working revision2026-10-26-v95, Chapter6,
`p:reifenberg:interior_mass_induction`.
A same-stage improvement from a fixed rough coefficient to two is an explicit
hypothesis. The actual seed, finite images, preimages, collars and transport
produce its antecedent at every stage. No harmonic improvement or limiting
mass theorem is asserted by this conditional geometric induction.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section

private theorem affine_plane_spherical_ball_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : AffineSubspace ℝ E) {x : E} (hx : x ∈ P) {r : ℝ} (hr : 0 < r) :
    (Measure.sphericalHausdorffMeasure (finrank ℝ P.direction) : Measure E)
      ((P : Set E) ∩ ball x r) ≤ ENNReal.ofReal (r ^ finrank ℝ P.direction) := by
  let G : P.direction → E := fun v => x + (v : E)
  have hG : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [G, dist_add_left, Subtype.dist_eq, NNReal.coe_one, one_mul, le_refl]
  have hcover : (P : Set E) ∩ ball x r ⊆ G '' ball (0 : P.direction) r := by
    intro z hz
    let v : P.direction := ⟨z - x, P.vsub_mem_direction hz.1 hx⟩
    refine ⟨v, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      change ‖z - x‖ < r
      simpa only [mem_ball, dist_eq_norm] using hz.2
    · change x + (z - x) = z
      abel
  calc
    _ ≤ (Measure.sphericalHausdorffMeasure (finrank ℝ P.direction) : Measure E)
        (G '' ball (0 : P.direction) r) := measure_mono hcover
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ P.direction *
        (Measure.sphericalHausdorffMeasure (finrank ℝ P.direction) : Measure P.direction)
          (ball 0 r) := hG.lipschitzOnWith.sphericalHausdorffMeasure_image_le
    _ = _ := by
      rw [Measure.sphericalHausdorffMeasure_ball _ hr, ENNReal.ofReal_pow hr.le]
      simp only [ENNReal.coe_one, one_pow, one_mul]

private theorem interior_collar_radius_bounds
    {e : ℝ} (he : 0 ≤ e) (hemax : e ≤ 1 / 100000) (b : ℝ) (n : ℕ) :
    b - 1 / 32 ≤ b - e *
        ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j ∧
      b - e * ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j ≤ b := by
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j := by
    positivity
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 2) (n := n)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
  have hsum : (∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j) ≤ 1 / 100000 := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ 2 * ((1 / 1000 : ℝ) ^ 2 / (1 - 1 / 1000)) :=
        mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ ≤ _ := by norm_num
  have hprod : e * (∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j) ≤
      (1 / 100000 : ℝ) * (1 / 100000) :=
    mul_le_mul hemax hsum hsum0 (by norm_num)
  refine ⟨?_, sub_le_self _ (mul_nonneg he hsum0)⟩
  linarith only [hprod]

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem finiteImage_two_spherical_ball_le
    {x : E} (hx : x ∈ d.finiteImage hF 2) {r : ℝ} (hr : 0 < r) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (d.finiteImage hF 2 ∩ ball x r) ≤ ENNReal.ofReal (r ^ k) := by
  rw [d.finiteImage_two hF] at hx ⊢
  obtain ⟨hs1, hcs, hs2, _⟩ := hF.seed_scale_properties
  have hdim := (hF.dimension 0 (mem_ball_self (by norm_num)) _
    (by linarith only [hs1]) hcs.le hs2.le).2
  have hmass := affine_plane_spherical_ball_le (L 0 ((c 0 + 2) / 2)) hx hr
  simpa only [hdim] using hmass

private theorem finiteImage_ball_le_of_boundary_admissible_bound
    (n : ℕ) {q θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (C : ℝ≥0∞)
    (hgood : ∀ y ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r →
      r ≤ θ * (q - ‖y‖) →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF n ∩ ball y r) ≤ C * ENNReal.ofReal (r ^ k))
    (x : E) {t : ℝ} (ht : 0 < t) (hmargin : 4 * t ≤ q - ‖x‖) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (d.finiteImage hF n ∩ ball x t) ≤
        ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E) * C * ENNReal.ofReal (t ^ k) := by
  let μ := (Measure.sphericalHausdorffMeasure k : Measure E).restrict
    (d.finiteImage hF n)
  have hclosed := (d.finiteImage_isClosed hF n).measurableSet
  have hcarried : μ ((d.finiteImage hF n)ᶜ) = 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply hclosed.compl, compl_inter_self, measure_empty]
  have hball (z : E) (s : ℝ) : μ (ball z s) =
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF n ∩ ball z s) := by
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  have hh := MeasureTheory.measure_ball_le_of_boundary_admissible_bound
    μ (d.finiteImage hF n) hcarried k C hθ hθ1 x ht hmargin
    (fun y hy _hyq r hr hrad => by rw [hball]; exact hgood y hy r hr hrad)
  rw [hball] at hh
  exact hh

/-- The actual finite images have a stage-uniform interior bound if the
same-stage fixed rough bound admits a local improvement to coefficient two.
The seed bound and every improvement antecedent are derived by the proof. -/
theorem finiteImage_mass_bound_of_local_improvement_in_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    (b : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) :
    let e : ℝ := ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)
    let q : ℕ → ℝ := fun n => b - e *
      ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j
    let K : ℝ≥0∞ := ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E)
    (∀ n : ℕ, 3 ≤ n →
      (∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤
            (8 : ℝ≥0∞) ^ k * K * 2 * ENNReal.ofReal (r ^ k)) →
      ∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) →
    (∀ n : ℕ, 2 ≤ n →
      b - 1 / 32 ≤ q n ∧ q n ≤ b ∧
        ∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure E)
            (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) := by
  let e : ℝ := ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)
  let q : ℕ → ℝ := fun n => b - e *
    ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j
  let K : ℝ≥0∞ := ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E)
  dsimp only
  intro hrestore
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  have he : 0 ≤ e := (graphBound M₁ M₂ * δ).coe_nonneg
  have hemax : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hq (n : ℕ) : b - 1 / 32 ≤ q n ∧ q n ≤ b :=
    interior_collar_radius_bounds he hemax b n
  have hθ1 : θ ≤ 1 := hθ8.trans (by norm_num)
  have hcollar (n : ℕ) (hn : 2 ≤ n) :
      q (n + 1) + e * (2 * (1 / 1000 : ℝ) ^ n) = q n := by
    dsimp only [q]
    rw [Finset.sum_Ico_succ_top hn]
    ring
  have hall : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ d.finiteImage hF n,
      ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro x hx r hr _hrad
      exact (d.finiteImage_two_spherical_ball_le hF hx hr).trans
        (by
          have hh := mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            (le_refl (ENNReal.ofReal (r ^ k)))
          simpa only [one_mul] using hh)
    | succ n hn ih =>
      apply hrestore (n + 1) (by omega)
      intro y hy r hr hrad
      change r ≤ θ * (q (n + 1) - ‖y‖) at hrad
      have hmargin : 0 < q (n + 1) - ‖y‖ := by
        have hh : 0 < θ * (q (n + 1) - ‖y‖) := hr.trans_le hrad
        exact (mul_pos_iff_of_pos_left hθ).mp hh
      have hinside : 8 * r ≤ q (n + 1) - ‖y‖ := by
        have hh := mul_le_mul_of_nonneg_right hθ8 hmargin.le
        nlinarith only [hrad, hh]
      have hgrowth : ∀ x ∈ d.finiteImage hF n, ∀ t : ℝ, 0 < t →
          4 * t ≤ q n - ‖x‖ →
          (Measure.sphericalHausdorffMeasure k : Measure E)
            (d.finiteImage hF n ∩ ball x t) ≤ K * 2 * ENNReal.ofReal (t ^ k) := by
        intro x _hx t ht htmargin
        exact d.finiteImage_ball_le_of_boundary_admissible_bound hF n
          hθ hθ1 2 ih x ht htmargin
      have hnext := d.sphericalHausdorffMeasure_finiteImage_succ_inter_ball_le_of_interior_growth
        hF hreg n (b := q n) (b' := q (n + 1)) (K * 2)
        (hcollar n hn).le hgrowth hy hr hinside
      simpa only [mul_assoc] using hnext
  exact fun n hn => ⟨(hq n).1, (hq n).2, hall n hn⟩

/-- The original fixed-window induction follows from the shared initial-radius
engine, with the same coefficient and every original conclusion. -/
theorem finiteImage_mass_bound_of_local_improvement
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    {θ : ℝ} (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) :
    let e : ℝ := ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)
    let q : ℕ → ℝ := fun n => 9 / 16 - e *
      ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j
    let K : ℝ≥0∞ := ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E)
    (∀ n : ℕ, 3 ≤ n →
      (∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤
            (8 : ℝ≥0∞) ^ k * K * 2 * ENNReal.ofReal (r ^ k)) →
      ∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) →
    (∀ n : ℕ, 2 ≤ n →
      (17 / 32 : ℝ) ≤ q n ∧ q n ≤ 9 / 16 ∧
        ∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r → r ≤ θ * (q n - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure E)
            (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x ∈ d.finiteImage hF n, x ∈ ball (0 : E) (1 / 2) →
      ∀ r : ℝ, 0 < r → r ≤ θ / 32 →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) := by
  dsimp only
  intro hrestore
  have hall := d.finiteImage_mass_bound_of_local_improvement_in_ball hF hreg
    (9 / 16) hθ hθ8 hrestore
  have hfirst : ∀ n : ℕ, 2 ≤ n →
      (17 / 32 : ℝ) ≤ 9 / 16 -
          ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
            ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j ∧
        9 / 16 - ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
          ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j ≤ 9 / 16 ∧
        ∀ x ∈ d.finiteImage hF n, ∀ r : ℝ, 0 < r →
          r ≤ θ * (9 / 16 - ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
            ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure E)
            (d.finiteImage hF n ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k) := by
    simpa only [show (9 / 16 : ℝ) - 1 / 32 = 17 / 32 by norm_num] using hall
  refine ⟨hfirst, ?_⟩
  intro n hn x hx hxhalf r hr hrad
  have hxnorm : ‖x‖ < (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hxhalf
  have hmargin : (1 / 32 : ℝ) ≤
      9 / 16 - ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
        ∑ j ∈ Finset.Ico 2 n, 2 * (1 / 1000 : ℝ) ^ j - ‖x‖ := by
    linarith only [(hfirst n hn).1, hxnorm]
  apply (hfirst n hn).2.2 x hx r hr
  exact hrad.trans (by
    calc
      θ / 32 = θ * (1 / 32) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmargin hθ.le)

end Reifenberg.CutoffData
end
