/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.LocalTransport
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.FixedDirection

/-! Uniform control of the missed source mass in any prescribed direction. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open HorizontalLift Integral.Measure Geometry.Riemannian

/-- Choose the coefficient before the manifold, map, splitting accuracy, or direction. -/
def fixedDirectionCost (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) : ℝ :=
  1 + deficitConstant k hθ * (k : ℝ) ^ 2 + transportConstant k hθ hθh * k

theorem fixedDirectionCost_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) :
    0 < fixedDirectionCost k hθ hθh := by
  unfold fixedDirectionCost
  positivity [deficitConstant_pos k hθ, transportConstant_pos k hθ hθh]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original splitting data pay for the whole missed volume in every
direction with room for its bounded lift. No curvature or noncollapse is needed here. -/
theorem IsComponentSplittingOnBall.hasFixedDirectionImageBound
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ)
    (hd : δ ≤ 1) (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) :
    HasFixedDirectionImageBound g p u θ δ (fixedDirectionCost k hθ hθh) := by
  intro τ hτ hτ1 v hv hr
  have hm := volume_missed_translate_le_reference_integrals hg hu hθ hθh hτ hτ1 v hr
  obtain ⟨hc, ht⟩ := reference_ball_transport_budgets hθ hθh hu hd
  apply (hm.trans (add_le_add hc (ht v hv))).trans
  rw [← add_mul]
  apply mul_le_mul' _ le_rfl
  let D := deficitConstant k hθ
  let T := transportConstant k hθ hθh
  have hD : 0 ≤ D := (deficitConstant_pos k hθ).le
  have hT : 0 ≤ T := (transportConstant_pos k hθ hθh).le
  have h := hu.tolerance_pos.le
  have hs : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) h]
  calc
    _ = ENNReal.ofReal (D * ((k : ℝ) ^ 2 * δ ^ 2) + T * (k * δ)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hT, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, D, T]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg (k : ℝ))) hD
      change D * ((k : ℝ) ^ 2 * δ ^ 2) + T * (k * δ) ≤ (1 + D * k ^ 2 + T * k) * δ
      linarith only [hc, h]

end DifferentialGeometry
