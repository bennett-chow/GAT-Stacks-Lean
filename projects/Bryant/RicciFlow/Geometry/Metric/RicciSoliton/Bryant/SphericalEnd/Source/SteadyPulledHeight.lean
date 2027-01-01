/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyParallelHeight
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedPotential
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Pullback of the original steady potential into an arbitrary smooth window

The scaled energy and Hessian used to extract a parallel direction are
consequences of the steady equation and Hamilton identity in the physical
coordinates. The local parametrizations, convergence of their Gram
matrices, and convergence of the height values suffice.
-/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
local notation "E" => Euc 4
local notation "I" => 𝓘(ℝ,E)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The genuine centered physical height on arbitrary smooth pullback windows
gives a unit parallel differential. No sign of the Ricci tensor, scalar or
sectional curvature enters the local compactness conclusion. -/
theorem unit_parallel_physical_height_on_window (hs : SteadySolitonEquations g f)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hc₀ : Tendsto c atTop (𝓝 0)) (o : ℕ → M)
    (φ : ℕ → E → M) (hφ : ∀ i, IsLocalDiffeomorph I I ∞ (φ i))
    (g₀ : SmoothRiemannianMetric I E) {U : Set E} (hU : IsOpen U)
    (hg : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (localPullMetric (scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g)
        (φ n) (hφ n)) 0 i j) (chartGramOnE g₀ 0 i j))
    (u : E → ℝ) (hp : ∀ x ∈ U, Tendsto (fun n => c n * (f (φ n x) - f (o n))) atTop (𝓝 (u x))) :
    ContDiffOn ℝ ∞ u U ∧
      MapCInfConvergenceOnCompacts U (fun n x => c n * (f (φ n x) - f (o n))) u ∧
      ∀ x ∈ U, hessFun g₀ u x = 0 ∧ normGradSqFun g₀ u x = 1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp [Euc]⟩
  let G n := scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g
  let H n := localPullMetric (G n) (φ n) (hφ n)
  let v n := centeredPotential f (c n) (o n)
  let w n := (v n : M → ℝ) ∘ φ n
  have hsm (n : ℕ) : ContDiffOn ℝ ∞ (w n) U :=
    ((v n).contMDiff.comp (hφ n).contMDiff).contDiff.contDiffOn
  apply unit_parallel_height_of_steady_gram hU H g₀ hg c hc₀ w u hsm hp
  · intro n x _ a b
    have hh := hessFun_localPull (G n) (φ n) (hφ n) (v n) x a b
    have hr := ricciTensor_localPull (G n) (φ n) (hφ n) x a b
    exact hh.trans ((centeredPotential_hessian hs (hc n) (o n) (φ n x) _ _).trans
      (congrArg (fun z => c n * z) hr.symm))
  · intro n x _
    have hn := normGradSqFun_localPull (G n) (φ n) (hφ n) (v n) x
      ((v n).contMDiff.mdifferentiableAt (by simp))
    have hR := metricScalarAt_localPull (G n) (φ n) (hφ n) x
    exact hn.trans ((centeredPotential_energy hs (hc n) (o n) (φ n x)).trans
      (congrArg (fun z => 1 - c n ^ 2 * z) hR.symm))

end BryantBlueprint.SphericalEnd
