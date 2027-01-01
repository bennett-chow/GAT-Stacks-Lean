/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffEnergy
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Smooth weighted divergence

A smooth nowhere-zero scalar weight gives smoothness of the actual
Levi-Civita weighted divergence. No positivity or finite-volume assumption
is needed for this regularity statement.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Integral.DivergenceTheorem
/-- The actual weighted divergence is smooth for a smooth nowhere-zero weight. -/
theorem contMDiff_weightedDivergence
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (weightedDivergence g m B) := by
  have hd : ContMDiff I 𝓘(ℝ) ∞ (divergence (LeviCivita g) B) := by
    have hid : divergence (LeviCivita g) B = divergenceG g B := by
      funext x
      exact divergence_levi_eq g B x
    rw [hid]
    exact divergence_g_contMDiff g B
  exact hd.add ((contMDiff_directionalDerivative hm B).div₀ hm hm0)
end DifferentialGeometry.Geometry.Operator


