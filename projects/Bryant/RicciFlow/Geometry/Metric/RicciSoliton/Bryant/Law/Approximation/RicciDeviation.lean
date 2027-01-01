/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.LevelRate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz

/-! # The Brendle Ricci deviation in dimension four

Brendle, *Rotational symmetry of Ricci solitons in higher dimensions*, §2, introduces
the tensor measuring the tangential trace-free Ricci curvature. Zhao–Zhu, *Rigidity of
the Bryant Ricci soliton*, §2, improve its decay using its drift equation.
-/

noncomputable section
open Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

/-- The smooth covariant tensor `3 Ric − R (g − df ⊗ df)` of the outer potential. -/
def brendleDeviation (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) : Field 2 :=
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let df := metricDualOneForm g (gradG g f)
  (3 : ℝ) • metricRicci g -
    tensor0SFieldSmulByFun ∞ (R : M → ℝ) R.contMDiff
      (metricTensorField g - tensor0SFieldProduct ∞ df df)

theorem brendleDeviation_apply (x : M) (v w : TangentSpace I₄ x) :
    brendleDeviation g f x (vec2 (I := I₄) v w) =
      3 * ricciTensor g x v w - metricScalarAt g x *
        (g.inner x v w - g.inner x (gradFun g f x) v * g.inner x (gradFun g f x) w) := by
  let df := metricDualOneForm g (gradG g f)
  change 3 * metricRicci g x (vec2 (I := I₄) v w) - metricScalarAt g x *
    (metricTensorField g x (vec2 (I := I₄) v w) -
      tensor0SFieldProduct ∞ df df x (vec2 (I := I₄) v w)) = _
  rw [tensor0SField_product_apply, metricTensorField_apply]
  have hl : (vec2 (I := I₄) v w ∘ Fin.castAdd 1) = fun _ : Fin 1 => v := by
    funext i; fin_cases i; rfl
  have hr : (vec2 (I := I₄) v w ∘ Fin.natAdd 1) = fun _ : Fin 1 => w := by
    funext i; fin_cases i; rfl
  rw [hl, hr, show df x (fun _ => v) = _ from metricDualOneForm_apply g (gradG g f) x v,
    show df x (fun _ => w) = _ from metricDualOneForm_apply g (gradG g f) x w]
  rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rfl

/-- The trace of the deviation is exactly minus the square of scalar curvature. -/
theorem SteadySolitonEquations.trace_brendleDeviation (hs : SteadySolitonEquations g f) (x : M) :
    metricTracePair0SAt g (brendleDeviation g f x) = -(metricScalarAt g x)^2 := by
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  rw [metricTracePair0SAt_eq_sum_basis g e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let X := gradFun g f x
  let R := metricScalarAt g x
  have hRic := metricScalarAt_eq_orthonormal_trace g x e he
  have hsum := g_inner_eq_orthonormal_parseval_sum g x X X e he
  have hdim : Module.finrank ℝ (TangentSpace I₄ x) = 4 := finrank_euclideanSpace_fin
  have heval (i) : brendleDeviation g f x (vec2 (I := I₄) (e i) (e i)) =
      3 * ricciTensor g x (e i) (e i) - (R - R * (g.inner x X (e i) * g.inner x (e i) X)) := by
    rw [brendleDeviation_apply, show g.inner x (e i) (e i) = 1 by simp [he]]
    change 3 * _ - R * (1 - g.inner x X (e i) * g.inner x X (e i)) = _
    rw [g.symm x X (e i)]
    ring
  change (∑ i, brendleDeviation g f x (vec2 (I := I₄) (e i) (e i))) = -R^2
  simp_rw [heval]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hRic, Finset.sum_sub_distrib, ← Finset.mul_sum]
  erw [← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
  have hh : R + g.inner x X X = 1 := hs.hamilton x
  change 3 * R - (4 • R - R * g.inner x X X) = -R^2
  rw [show (4 : ℕ) • R = 4 * R by simp]
  nlinarith only [congrArg (R * ·) hh]

/-- The soliton Bianchi identity gives the drift-direction entry from `dR`. -/
theorem PositiveSolitonChart.brendleDeviation_gradient (hs : PositiveSolitonChart g f) (x : M)
    (w : TangentSpace I₄ x) :
    brendleDeviation g f x (vec2 (I := I₄) (gradFun g f x) w) =
      -(3/2) * mvfderiv I₄ (metricScalarAt g) x w -
        (metricScalarAt g x)^2 * g.inner x (gradFun g f x) w := by
  have hd := BryantComparison.Local.scalar_differential hs x w
  have hG : g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x := by
    linarith only [hs.hamilton x]
  rw [brendleDeviation_apply, hG]
  change mvfderiv I₄ (metricScalarAt g) x w = _ at hd
  rw [hd]
  ring

namespace NormalEndChart
variable (C : NormalEndChart g f)

/-- Exact conversion from the tangential Ricci deviation and scalar curvature to
the right-hand side of the normalized level-metric evolution. -/
theorem angularEvolutionDefect_eq_brendleDeviation {s : ℝ} (hs : C.start < s)
    {θ : E₄} (hθ : ‖θ‖ = 1) (v w : E₄) :
    let x := s • θ
    let T := brendleDeviation g f (C.chart x) (vec2 (I := I₄)
      (mfderiv I₄ I₄ C.chart x (angularPart θ v))
      (mfderiv I₄ I₄ C.chart x (angularPart θ w)))
    let R := metricScalarAt g (C.chart x)
    C.angularEvolutionDefect s θ v w =
      2 / 3 * (1 - R)⁻¹ * (s^2 * T) +
      (2 / 3 * (1 - R)⁻¹ * R - 1 / s) * C.angularForm s θ v w := by
  let x := s • θ
  have hx := C.ray_mem hs hθ
  have horth (z : E₄) : g.inner (C.chart x) (gradFun g f (C.chart x))
      (mfderiv I₄ I₄ C.chart x (angularPart θ z)) = 0 := by
    rw [C.gradient_chart hx]
    change ⟪radialDirection (s • θ), angularPart θ z⟫_ℝ = 0
    rw [radialDirection_ray (C.start_pos.trans hs) hθ, inner_angularPart θ z hθ]
  dsimp only
  rw [brendleDeviation_apply, horth, zero_mul, sub_zero]
  unfold angularEvolutionDefect angularRicciForm angularForm chartForm
  ring

end NormalEndChart
end BryantBlueprint
