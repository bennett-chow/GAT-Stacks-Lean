/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CoordinateLift
import RicciFlow.Analysis.Elliptic.VerticalDual
import RicciFlow.Analysis.Elliptic.NormalVolume

/-! # The vertical differential and a constant coordinate vector field

The frame A may jump from point to point. Only the metric coefficients
and the lifted flat coordinate are differentiated.
-/

open Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace MeasureTheory

open RegularMassChart

variable {X H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}

/-- Normal coordinates at y, with coordinate vectors V expressed in
pointwise isometric frames. The last coordinate of V is the differential
of the holomorphic lift φ. Its smooth extension is needed only in disk tests. -/
structure IsNormalProductChart (A : X → H ≃L[ℂ] W × ℂ) (y : X)
    (χ : (Fin n → ℂ) → X) (V : (Fin n → ℂ) → Fin n → H)
    (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (F : (Fin n → ℂ) → ℝ) (φ : (Fin n → ℂ) → ℂ)
    : Prop where
  center : χ 0 = y
  normal : Matrix.IsNormalPotential G F realAxis imagAxis
  smooth : ContDiff ℝ ∞ φ
  holomorphic : AnalyticAt ℂ φ 0
  metric : ∀ᶠ z in 𝓝 0, ∀ i j, G z i j = ⟪V z j, V z i⟫_ℂ
  vertical : ∀ᶠ z in 𝓝 0, ∀ i, (A (χ z) (V z i)).2 = fderiv ℂ φ z (realAxis i)

namespace IsNormalProductChart

variable {A : X → H ≃L[ℂ] W × ℂ} {y : X}
  {χ : (Fin n → ℂ) → X} {V : (Fin n → ℂ) → Fin n → H}
  {G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {F : (Fin n → ℂ) → ℝ}
  {φ : (Fin n → ℂ) → ℂ}

/-- The diagonal metric coefficient measures the squared length of the
coordinate field throughout the chart. -/
theorem length_sq (chart : IsNormalProductChart A y χ V G F φ) (k : Fin n) :
    ∀ᶠ z in 𝓝 0, ‖V z k‖ ^ 2 = (G z k k).re := by
  filter_upwards [chart.metric] with z hz
  rw [hz k k, inner_self_eq_norm_sq_to_K]
  change _ = (((‖V z k‖ : ℝ) : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- In particular each coordinate field is a unit vector at the center. -/
theorem unit (chart : IsNormalProductChart A y χ V G F φ) (i : Fin n) :
    ‖V 0 i‖ ^ 2 = 1 := by
  rw [(chart.length_sq i).self_of_nhds, chart.normal.center]
  simp

/-- Restrict the rescaled kth coordinate field to the ith complex line.
Its pairing with the Riesz representative is holomorphic. -/
theorem analytic_pairing [CompleteSpace H] (chart : IsNormalProductChart A y χ V G F φ)
    (i k : Fin n) (r : ℝ) :
    AnalyticAt ℂ (fun z : ℂ =>
      ⟪(A (χ (z • realAxis i))).verticalDual, r • V (z • realAxis i) k⟫_ℂ) 0 := by
  have ha := analytic_coordinate_derivative chart.holomorphic i k
  have pull : Tendsto (fun z : ℂ => z • realAxis i) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z • realAxis i) by fun_prop).tendsto 0
  apply (analyticAt_const (v := (r : ℂ)) |>.mul ha).congr
  filter_upwards [pull.eventually chart.vertical] with z hz
  rw [ContinuousLinearEquiv.inner_verticalDual, ← Complex.coe_smul, map_smul, Prod.smul_snd,
    hz k, smul_eq_mul, Pi.mul_apply]

/-- After dilation by r, the speed of the flat coordinate is the vertical
component of the rescaled tangent vector. -/
theorem speed (chart : IsNormalProductChart A y χ V G F φ) (k : Fin n) (r : ℝ) :
    let ψ := fun z : ℂ => φ ((r • z) • realAxis k)
    (∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ ψ z Complex.I = Complex.I * fderiv ℝ ψ z 1) ∧
      fderiv ℝ ψ 0 1 = (A y (r • V 0 k)).2 := by
  obtain ⟨cr, eq⟩ := coordinate_lift_derivative chart.holomorphic k r
  refine ⟨cr, ?_⟩
  rw [eq, ← chart.vertical.self_of_nhds k, chart.center, ← Complex.coe_smul,
    ← Complex.coe_smul, map_smul, Prod.smul_snd]

end IsNormalProductChart
end MeasureTheory
