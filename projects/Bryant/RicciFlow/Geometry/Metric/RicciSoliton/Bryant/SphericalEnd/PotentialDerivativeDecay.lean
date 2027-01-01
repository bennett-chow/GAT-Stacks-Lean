/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialCurvature

/-! # All-order derivatives of the outward steady potential on the spherical end -/
noncomputable section
open Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- In the outward-potential sign convention, the Hessian as a smooth
bundle section equals the Ricci tensor. This permits arbitrary further covariant
differentiation of the soliton equation. -/
theorem SteadySolitonEquations.potentialHessian_eq_ricci (hs : SteadySolitonEquations g f) :
    metricNabla0S g (metricDualOneForm g (gradG g f)) = metricRicci g := by
  apply DFunLike.ext _ _ fun y => tensor0SSpace_ext (I := I₄) 2 y ?_
  intro vs
  let a := vs 0
  let b := vs 1
  have h₁ : vs = Fin.cons a (fun _ : Fin 1 => b) := by funext i; fin_cases i <;> rfl
  have h₂ : vs = vec2 (I := I₄) a b := by funext i; fin_cases i <;> rfl
  exact (congrArg _ h₁).trans ((hs.metricNabla_potentialDual y a b).trans
    ((metricRicciAt_apply_eq_ricciTensor g y a b).symm.trans (congrArg _ h₂.symm)))

/-- For every order k+2, the squared metric norm of the covariant derivative
of the potential is O(s^(-k-2)), where s is its height in this end chart. -/
theorem NormalEndChart.ScaledCurvatureEstimates.potential_covariant_decay
    (C : NormalEndChart g f) (h : C.ScaledCurvatureEstimates) (hs : SteadySolitonEquations g f)
    (k : ℕ) : ∃ K ≥ 0, ∀ᶠ x in comap (norm : E₄ → ℝ) atTop, normSq0S g (C.chart x) (2+k)
      (iterCov g 2 (metricNabla0S g (metricDualOneForm g (gradG g f))) k (C.chart x)) ≤
        K / ‖x‖ ^ (2+k) := by
  rw [hs.potentialHessian_eq_ricci]
  exact h.ricci_covariant_decay C k

end BryantBlueprint
