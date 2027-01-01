/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalRealConnection
import RicciFlow.Geometry.Kahler.LeviCivitaComplexForm
import RicciFlow.LinearAlgebra.TopAlternatingTrace

/-! # The Levi–Civita connection induced on the anticanonical line -/
noncomputable section
open DifferentialGeometry Bundle
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal

/-- The global operator on sections, computed at each point in the determinant of
a tangent chart at that point. For parallel `J` it has the same local formula
in every overlapping holomorphic tangent chart. -/
def anticanonicalConnection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    CovariantDerivative 𝓘(ℝ, E) (AnticanonicalModel E) (AnticanonicalBundle E M) :=
  anticanonicalGlobalConnection E M (fun x => leviCivitaDeterminantForm g x x)

/-- In a determinant frame the zero-order term is obtained by differentiating
each vector in the wedge once. The formula includes complex dimension zero. -/
theorem determinantForm_slotAction {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hJ : IsComplexParallel g) (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (X : TangentSpace 𝓘(ℝ, E) x) (v : AnticanonicalModel E) :
    ContinuousAlternatingMap.dualSlotActionCLM
      (leviCivitaComplexForm hJ p hx X).toContinuousLinearMap (Module.finBasis ℂ E) v =
        leviCivitaDeterminantForm g p x X • v := by
  rw [ContinuousAlternatingMap.dualSlotActionCLM_eq_trace_smul,
    leviCivitaDeterminantForm_eq_trace hJ p hx]
  rfl

end RicciFlow.Geometry.Kahler
