/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay

/-! # The bracket of an end rotation with the soliton drift

In the potential coordinate the drift is radial, and its commutator with a
transported round rotation measures exactly the rotation derivative of scalar curvature.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : E → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E, (TangentSpace I₄ : M → Type _)⟯

omit [T3Space M] in
/-- The gradient of the drift weight in the potential-normal coordinates. -/
theorem chartField_grad_neg {x : E} (hx : x ∈ C.chart.source) (hR : C.chartScalar x < 1) :
    C.chartField (gradG g (-f)) x = (C.chartScalar x - 1) • radialDirection x := by
  apply ((C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).isInvertible_mfderiv
    (by simp)).inverse_apply_eq.mpr
  change gradFun g (fun y => -f y) (C.chart x) = _
  rw [Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) _)]
  erw [(mfderiv I₄ I₄ C.chart x).map_smul]
  change _ = (C.chartScalar x - 1) • (mfderiv I₄ I₄ C.chart x (‖x‖⁻¹ • x))
  rw [C.normal x hx, smul_smul]
  change _ = ((C.chartScalar x - 1) * (1 - C.chartScalar x)⁻¹) • _
  rw [show (C.chartScalar x - 1) * (1 - C.chartScalar x)⁻¹ = -1 by
    field_simp [sub_ne_zero.mpr (ne_of_gt hR)]; ring, neg_one_smul]

/-- In the linear model the rotational and radial unit fields commute. A variable
radial coefficient contributes only its angular directional derivative. -/
theorem mlieBracket_linear_radial (A : E →L[ℝ] E) {x : E} (hx : 0 < ‖x‖)
    (hA : ⟪x, A x⟫_ℝ = 0) (b : E → ℝ) (hb : DifferentiableAt ℝ b x) :
    VectorField.mlieBracket I₄ (fun y => A y) (fun y => b y • radialDirection y) x =
      fderiv ℝ b x (A x) • radialDirection x := by
  erw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change (fderivWithin ℝ (fun y => b y • radialDirection y) univ x) (A x) -
    (fderivWithin ℝ (fun y => A y) univ x) (b x • radialDirection x) = _
  erw [fderivWithin_univ, fderivWithin_univ, A.fderiv]
  have hn : DifferentiableAt ℝ radialDirection x := differentiableAt_radialDirection hx
  erw [(hb.hasFDerivAt.smul hn.hasFDerivAt).fderiv]
  have hN := fderiv_radialDirection_apply hx (A x)
  change fderiv ℝ radialDirection x (A x) = ‖x‖⁻¹ •
    (A x - ⟪‖x‖⁻¹ • x, A x⟫_ℝ • radialDirection x) at hN
  simp only [real_inner_smul_left, hA, mul_zero, zero_smul, sub_zero] at hN
  change b x • (fderiv ℝ radialDirection x (A x)) +
    fderiv ℝ b x (A x) • radialDirection x - A (b x • radialDirection x) = _
  rw [hN]
  simp only [radialDirection, map_smul]
  abel

/-- The commutator in the forcing of a cutoff rotation measured on its uncut end. -/
theorem mlieBracket_rotation_grad_neg (A : E →L[ℝ] E) (U : Vec)
    (hU : ∀ y : E, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    {x : E} (hx : C.start + 2 < ‖x‖) (hR : C.chartScalar x < 1) (hA : ⟪x, A x⟫_ℝ = 0) :
    VectorField.mlieBracket I₄ U (gradG g (-f)) (C.chart x) =
      mfderiv I₄ I₄ C.chart x (fderiv ℝ C.chartScalar x (A x) • radialDirection x) := by
  have hxs : x ∈ C.chart.source := (C.source_iff x).mpr (by linarith)
  let _ : IsManifold I₄ (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hs := C.chartScalar_smoothAt ((C.source_iff x).mp hxs)
  have hd := hs.differentiableAt (by simp)
  have hu : C.chartField U =ᶠ[𝓝 x] (fun y => A y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hU y hy.le
  have hg : C.chartField (gradG g (-f)) =ᶠ[𝓝 x] (fun y => (C.chartScalar y - 1) •
      radialDirection y) := by
    filter_upwards [C.chart.open_source.mem_nhds hxs, hs.continuousAt.eventually
      (gt_mem_nhds hR)] with y hy hRy
    exact C.chartField_grad_neg hy hRy
  have hp := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄)
    (U.contMDiff.mdifferentiable (by simp) (C.chart x))
    ((gradG g (-f)).contMDiff.mdifferentiable (by simp) (C.chart x))
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hxs)) (by simp)
  have hb := mlieBracket_linear_radial A (C.start_pos.trans ((C.source_iff x).mp hxs))
    hA _ (hd.sub_const 1)
  rw [fderiv_sub_const] at hb
  exact ((C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hxs).isInvertible_mfderiv
    (by simp)).inverse_apply_eq.mp
      (hp.trans ((hu.mlieBracket_vectorField_eq (I := I₄) hg).trans hb))

/-- The intrinsic squared norm of the commutator involves a single angular derivative
of scalar curvature, including the exact normal-speed factor. -/
theorem mlieBracket_rotation_grad_neg_sq (A : E →L[ℝ] E) (U : Vec)
    (hU : ∀ y : E, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    {x : E} (hx : C.start + 2 < ‖x‖) (hR : C.chartScalar x < 1) (hA : ⟪x, A x⟫_ℝ = 0) :
    let Z := VectorField.mlieBracket I₄ U (gradG g (-f)) (C.chart x)
    g.inner (C.chart x) Z Z = (fderiv ℝ C.chartScalar x (A x)) ^ 2 / (1 - C.chartScalar x) := by
  dsimp only
  rw [C.mlieBracket_rotation_grad_neg A U hU hx hR hA]
  let d := fderiv ℝ C.chartScalar x (A x)
  change C.gram x (d • radialDirection x) (d • radialDirection x) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  change d * (d * C.radialGram x) = d ^ 2 / (1 - C.chartScalar x)
  rw [C.radialGram_eq ((C.source_iff x).mpr (by linarith))]
  change d * (d * (1 - C.chartScalar x)⁻¹) = _
  ring

end BryantBlueprint.NormalEndChart
