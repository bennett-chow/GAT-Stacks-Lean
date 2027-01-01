/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two initial-value formulations.
-/
import AtlasSegment
import GivenSpeed
import GivenTrace

/-! # The scalar initial-value problem

Use the pointwise scalar speed in the interior and test only the
spatial complex Hessian at time zero. The two descriptions concern
the very same metric, potential, initial current and volume.
-/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := U)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- The prescribed scalar solution with weak initial trace, using a
single interior time τ as a reference for the volume densities. -/
def GivenSolution (T τ : ℝ) (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      (1 - s / T) • A + (s / T) • B + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  PointwiseVolume T τ g μ (fun s => ⇑(φ s)) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧ WeakPotentialTests φ u

/-- Retain all the given objects and change only the two equations. -/
theorem given_solution_iff {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) :
    GivenSolution T τ A B μ φ g u ↔ SegmentSolution T A B μ φ g u := by
  unfold GivenSolution SegmentSolution
  refine and_congr_right fun hφ => and_congr_right fun _ => and_congr_right fun hg => ?_
  rw [pointwise_volume_iff hτ g μ (fun s => ⇑(φ s)) hφ]
  rw [weak_initial_iff_potential_tests (A := A) (B := B) (φ := φ)
    (ωₜ := fun s => canonicalFundamentalForm (g s)) (hτ.1.trans hτ.2) (fun s hs => (hg s hs).2)]

end MMPCheck
end
