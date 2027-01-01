/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import MatchedCurvature

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


/-- Use any positive coordinate density z of the common reference
volume. It cancels, even if a different chart is used at each point.
The only generation condition is on the incoming compact space. -/
theorem section_weight_lower (h : SmoothRiemannianMetric II N) (μ : Measure N)
    (m q : N → ℝ) (hm : ∀ x, 0 < m x) (cq : Continuous q) (hq : ∀ x, 0 < q x)
    (he : μ = adaptedVolume h q)
    {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Finite I]
    {r : ℕ} (hr : 0 < r) (a : N → X) (b : N → Y)
    (u : I → X → ℝ) (v : I → Y → ℝ)
    (cu : ∀ i, Continuous (u i)) (cv : ∀ i, Continuous (v i))
    (nonneg : ∀ i x, 0 ≤ u i x) (gen : ∀ x, ∃ i, 0 < u i x)
    (w : I → N → ℝ) (z : N → ℝ) (hz : ∀ x, 0 < z x)
    (minus : ∀ i x, u i (a x) = w i x * (z x * m x) ^ r)
    (plus : ∀ i x, v i (b x) = w i x * (z x * q x) ^ r) :
    ∀ p : N → ℝ, Continuous p → (∀ x, 0 < p x) → μ = adaptedVolume h p →
      ∃ L : ℝ, ∀ x, L ≤ Real.log (m x / p x) := by
  intro p cp hp hμ
  obtain ⟨L, hL⟩ := sections_log_ratio_lower hr a b u v cu cv nonneg gen w
    (fun x => z x * m x) (fun x => z x * q x)
    (fun x => mul_pos (hz x) (hm x)) (fun x => mul_pos (hz x) (hq x)) minus plus
  rw [unique_weight h p q cp cq hp hq (hμ.symm.trans he)]
  exact ⟨L, fun x => by simpa only [mul_div_mul_left _ _ (hz x).ne'] using hL x⟩

end MMPCheck
end
