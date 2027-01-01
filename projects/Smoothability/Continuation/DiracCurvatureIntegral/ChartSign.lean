module

public import Continuation.DiracCurvatureIntegral.SignBasis
public import TauCeti.Geometry.Manifold.Orientation.Lift
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Relative tangent-basis signs in an arbitrary preferred chart. -/
public section
noncomputable section
open Bundle
open scoped Manifold
namespace TauCeti.Manifold.OrientationLift
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [Fintype ι] [DecidableEq ι]

/-- The orientation sign of an actual chart basis is the model-basis sign times
that chart's sign at the point. No choice of the point's preferred chart is required. -/
theorem signBasis_basisAt (l : OrientationLift I M ι) (b : Module.Basis ι ℝ E)
    {α x : M} (hx : x ∈ (chartAt H α).source) :
    _root_.Orientation.signBasis (l.orientationAt x)
      ((trivializationAt E (TangentSpace I) α).basisAt b
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)) =
      _root_.Orientation.signBasis l.modelOrientation b * l.signAt α x := by
  let e := trivializationAt E (TangentSpace I) α
  have he : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  let A := e.linearEquivAt ℝ x he
  have hb : (e.basisAt b he).map A = b := by
    ext i
    simp only [Bundle.Trivialization.basisAt, Module.Basis.map_apply]
    exact A.apply_symm_apply (b i)
  have h := _root_.Orientation.signBasis_map (l.orientationAt x) (e.basisAt b he) A
  rw [hb] at h
  rw [← Bundle.Trivialization.mapOrientation_apply e he,
    l.mapOrientation_orientationAt hx] at h
  rw [← h, l.chartOrientation_eq_ite, l.signAt_of_mem hx]
  rcases Int.units_eq_one_or (l.sign α ⟨x, hx⟩) with hs | hs <;> simp [hs]

end TauCeti.Manifold.OrientationLift
