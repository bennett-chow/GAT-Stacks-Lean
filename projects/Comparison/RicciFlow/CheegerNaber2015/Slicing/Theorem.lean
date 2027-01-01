/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.FixedDirection
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.Tolerance

/-! The almost-full image estimate (1.34) and Cheeger--Naber's Slicing Theorem 1.23. -/

noncomputable section

open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- The centered unit-ball image of the original splitting map misses arbitrarily little
Euclidean volume. The splitting tolerance depends only on the dimensions and accuracy. -/
theorem exists_componentSplitting_image_coverage (n k : ℕ) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin k → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ →
      volume (ball (euclideanTuple u p) 1 \ euclideanTuple u '' riemannianBallOf g p 1) <
        ENNReal.ofReal ε := by
  obtain ⟨θ, hθ, hθh, hc⟩ := exists_image_coverage_tolerance_of_fixed_directions.{u} n k hn hε
  obtain ⟨δ, hδ, hδ1, hall⟩ :=
    hc (fixedDirectionCost k hθ hθh) (fixedDirectionCost_pos _ hθ hθh)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  exact hall M g hg p u hRic hu hd (hu.hasFixedDirectionImageBound hg (hd.trans hδ1) hθ hθh)

/-- Theorem 1.23. A single tolerance depending on dimension and accuracy gives a measurable
set of good values, each having a nonempty local fiber and triangular corrections at all scales. -/
theorem exists_slicing_good_fibers (n : ℕ) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin (n - 2) → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ → ∃ G, IsSlicingGoodValueSet g p u ε G := by
  obtain ⟨θ, hθ, hθh, hc⟩ := exists_slicing_good_fibers_of_fixed_directions.{u} n hn hε
  obtain ⟨δ, hδ, hδ1, hall⟩ :=
    hc (fixedDirectionCost (n - 2) hθ hθh) (fixedDirectionCost_pos _ hθ hθh)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (by omega : 0 < n).ne'⟩
  exact hall M g hg p u hRic hu hd (hu.hasFixedDirectionImageBound hg (hd.trans hδ1) hθ hθh)

end DifferentialGeometry
