/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramScaling
import RicciFlow.Bamler.Structure.SplittingHeatScaling

/-! # Parabolic transport of actual weak splitting maps -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The literal original coordinates, rescaled in space and time, satisfy
the complete weak-map contract at the rescaled radius and pole time.
The metric and kernel are the canonical rescaled expressions; no flow or
kernel equations, connectedness or positive-dimensional hypothesis is needed. -/
theorem IsWeakSplittingMap.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap g K T ε r p y)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsWeakSplittingMap (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p (rescaledSplittingCoordinates c t₀ y) := by
  refine ⟨rescaledSplittingCoordinates_smooth hc t₀ hy.smooth, ?_, ?_⟩
  · intro i
    rw [show rescaledSplittingCoordinates c t₀ y i =
      (fun t x => Real.sqrt c * y i (t₀ + t / c) x) from rfl,
      splittingHeatError_rescaled g K hc t₀ T hε hr p (y i) (hy.smooth i)]
    exact hy.heat i
  · intro i j
    rw [splittingGramError_rescaled g K hc t₀ T ε r p y hy.smooth i j]
    exact hy.gram i j

/-- Existence of weak splitting is preserved with the same signed
dimension and tolerance, by transporting the original witness. -/
theorem IsWeaklySplit.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℤ} (h : IsWeaklySplit g K T ε r p k)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsWeaklySplit (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨rescaledSplittingCoordinates c t₀ y, hy.rescaled hc t₀ hε hr⟩

end RicciFlow.Bamler.Structure
