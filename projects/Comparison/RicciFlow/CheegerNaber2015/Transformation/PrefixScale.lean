/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicMapSingularScale
import RicciFlow.MeasureTheory.VariationSingularScaleReindex

/-!
# Restricting the geometric singular scale to an initial coordinate segment

Dropping terminal coordinates preserves every retained prefix wedge and its
distributional Laplacian. Thus the induction hypothesis for the shorter map
applies everywhere above the full map's singular scale.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {k l : ℕ} {u : Fin k → M → ℝ}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Restricting to an initial coordinate segment preserves smooth harmonicity near a set. -/
theorem IsSmoothHarmonicMapNear.prefix {K : Set M} (hu : IsSmoothHarmonicMapNear g u K)
    (h : l ≤ k) : IsSmoothHarmonicMapNear g (fun a => u (Fin.castLE h a)) K := by
  obtain ⟨U, hU, hK, hs, hΔ⟩ := hu
  exact ⟨U, hU, hK, fun a => hs (Fin.castLE h a), fun a => hΔ (Fin.castLE h a)⟩

variable [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Definition 1.30 scale of an initial coordinate segment is bounded by
the original map's scale, with the same center, cap, and tolerance. -/
theorem harmonicMapSingularScale_prefix_le (x : M) (δ R : ℝ)
    (hc : IsCompact (closure (riemannianBallOf g x R)))
    (hu : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R))) (h : l ≤ k) :
    harmonicMapSingularScale g (fun a => u (Fin.castLE h a)) x δ R hc (hu.prefix h) ≤
      harmonicMapSingularScale g u x δ R hc hu := by
  let ball := riemannianBallOf g x
  have hU : IsOpen (ball R) := isOpen_lt (continuous_riemannianEDist _ _) continuous_const
  let V := fun a : Fin k =>
    (laplacianMeasureOn g (prefixDifferentialWedgeNorm g u a.succ) (ball R)
      (hu.exists_prefixLaplacian hU hc a.succ)).variation
  let W := fun a : Fin k => (riemannianVolumeMeasure I M g).withDensity
    (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u a.succ y))
  exact variationSingularScale_comp_le ball V W (Fin.castLE h) δ R

end DifferentialGeometry
