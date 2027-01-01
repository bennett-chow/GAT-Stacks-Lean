/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.SingularScale

/-! Monotonicity of the geometric singular scale in the chosen tolerance. -/

noncomputable section

open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M

omit [T2Space (TangentBundle I M)] in
/-- Relaxing the tolerance decreases the singular scale of the original
harmonic map. The measures and ball are fixed. -/
theorem harmonicMapSingularScale_antitone (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) {R : ℝ} (hR : 0 ≤ R)
    (hc : IsCompact (closure (riemannianBallOf g x R)))
    (h : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R))) :
    Antitone (fun δ => harmonicMapSingularScale g u x δ R hc h) :=
  fun _ _ hδε => variationSingularScale_antitone_tolerance _ _ _ hR hδε

/-- A splitting may be used with any larger tolerance. Every radius above
the original singular scale is also above the relaxed singular scale. -/
theorem IsComponentSplittingOnBall.singularScale_mono_tolerance
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {δ η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hδη : δ ≤ η)
    (hg : RiemannianMetricComplete g) (hx : x ∈ riemannianBallOf g p 1) :
    (hu.mono hδη).singularScale hg hx ≤ hu.singularScale hg hx :=
  harmonicMapSingularScale_antitone g u x (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hg.isCompact_closure_ball x (1 / 2)) (hu.harmonic_near_halfBall hx) hδη

end DifferentialGeometry
