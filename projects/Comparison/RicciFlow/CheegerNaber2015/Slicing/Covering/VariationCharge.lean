/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeMeasure

/-!
# The signed-Laplacian charge of a sixfold bad ball

At a positive singular scale, image content and three doublings reduce the
enlarged image to the wedge mass of the original ball. The failed scale
inequality then charges its image to the variation of the prefix Laplacians.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Iterating (1.37) bounds the measure of the sixfold ball by a dimensional
constant times the measure at the singular scale. -/
theorem measure_sixfold_ball_le_of_doubling (g : SmoothRiemannianMetric I M)
    (μ : Measure M) (x : M) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 32)
    (D : ℝ≥0∞) (hD : ∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 4 →
      μ (riemannianBallOf g x (2 * r)) ≤ D * μ (riemannianBallOf g x r)) :
    μ (riemannianBallOf g x (6 * s)) ≤ D ^ 3 * μ (riemannianBallOf g x s) := by
  let B := riemannianBallOf g x
  have h1 := hD s hs le_rfl (by linarith)
  have h2 := hD (2 * s) (by linarith) (by linarith) (by linarith)
  have h4 := hD (2 * (2 * s)) (by linarith) (by linarith) (by linarith)
  calc
    μ (B (6 * s)) ≤ μ (B (2 * (2 * (2 * s)))) :=
      measure_mono (riemannianBallOf_mono g x (by linarith))
    _ ≤ D * (D * (D * μ (B s))) :=
      h4.trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h1)))
    _ = _ := by ring

/-- Equation (1.40), with the total variation of the distributional
Laplacians in its numerator and the total reference wedge mass in its
denominator. The factor `P` is the top-to-prefix density bound. -/
theorem measure_image_sixfold_le_variation_charge {Y : Type*} [MeasurableSpace Y]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (p x : M)
    (f : M → Y) (ν : Measure Y) {s η : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 32)
    (hη : 0 < η) (C D P V : ℝ≥0∞)
    (hd : ∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 4 →
      slicingMeasure g u p (riemannianBallOf g x (2 * r)) ≤
        D * slicingMeasure g u p (riemannianBallOf g x r))
    (hi : ∀ r : ℝ, 0 < r → s ≤ r → r ≤ 1 / 2 →
      ENNReal.ofReal (r ^ 2) * ν (f '' riemannianBallOf g x r) ≤
        C * slicingMeasure g u p (riemannianBallOf g x r))
    (hv : ENNReal.ofReal η * differentialWedgeMeasure g u (riemannianBallOf g x s) ≤
      P * (ENNReal.ofReal (s ^ 2) * V)) :
    ν (f '' riemannianBallOf g x (6 * s)) ≤
      C * D ^ 3 * (differentialWedgeMeasure g u (riemannianBallOf g p (3 / 2)))⁻¹ *
        (ENNReal.ofReal η)⁻¹ * P * V := by
  let T := differentialWedgeMeasure g u (riemannianBallOf g p (3 / 2))
  let W := differentialWedgeMeasure g u (riemannianBallOf g x s)
  let L := ν (f '' riemannianBallOf g x (6 * s))
  let a := ENNReal.ofReal (s ^ 2)
  let e := ENNReal.ofReal η
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have hscale : a ≤ ENNReal.ofReal ((6 * s) ^ 2) :=
    ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hs.le (by positivity)).mpr (by linarith))
  have hmul : a * L ≤ C * (D ^ 3 * (T⁻¹ * W)) :=
    ((mul_le_mul' hscale le_rfl).trans (hi (6 * s) (by linarith) (by linarith) (by linarith))).trans
      (mul_le_mul' le_rfl (measure_sixfold_ball_le_of_doubling g (slicingMeasure g u p) x
        hs hsmall D hd))
  have hW : W ≤ e⁻¹ * (P * (a * V)) := by
    calc
      W = e⁻¹ * (e * W) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel he ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hv
  change L ≤ C * D ^ 3 * T⁻¹ * e⁻¹ * P * V
  calc
    L = a⁻¹ * (a * L) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, one_mul]
    _ ≤ a⁻¹ * (C * (D ^ 3 * (T⁻¹ * (e⁻¹ * (P * (a * V)))))) :=
      mul_le_mul' le_rfl (hmul.trans
        (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hW))))
    _ = (a⁻¹ * a) * (C * D ^ 3 * T⁻¹ * e⁻¹ * P * V) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, one_mul]

end DifferentialGeometry
