/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two initial-value formulations.
-/
import ChartSolution
import CurrentRestriction

/-! # The supplied scalar solution with its global initial current

Use all compactly supported smooth complementary test forms on
the given regular manifold. The volume equation and the family
in proper time are unchanged by restriction to charts.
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
def RegularSolution (T τ : ℝ) (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      (1 - s / T) • A + (s / T) • B + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  PointwiseVolume T τ g μ (fun s => ⇑(φ s)) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  let n := Module.finrank ℂ E
  ∃ m : ℕ, ∃ b : Module.Basis (Fin (n * 2)) ℝ E, ∃ hm : m + 2 = n * 2,
    RegularCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u

/-- Apply the global initial condition on the regular manifold to the
extensions of chart tests. Use the given metric at τ for local integrability. -/
theorem chart_solution_of_regular_current {T τ : ℝ}
    {A B : DifferentialForm II U 2} {μ : Measure U}
    {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U} {u : U → ℝ}
    (hr : RegularSolution T τ A B μ φ g u) : ChartSolution T τ A B μ φ g u := by
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  obtain ⟨hφ, hb, hg, hv, hu, hl, m, b, hm, hw⟩ := hr
  exact ⟨hφ, hb, hg, hv, hu, hl, m, b.reindex (finCongr hm).symm,
    regular_current_charts b hm (g τ) hu hl hw⟩

end MMPCheck
end
