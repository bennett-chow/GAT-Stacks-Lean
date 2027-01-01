/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two initial-value formulations.
-/
import ChartCurrent

/-! # The interior equation with a prescribed initial current

A single real frame on the model space suffices. Weak convergence
is tested against arbitrary compactly supported smooth complementary
forms in holomorphic parameters on the regular locus.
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
def ChartSolution (T τ : ℝ) (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      (1 - s / T) • A + (s / T) • B + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  PointwiseVolume T τ g μ (fun s => ⇑(φ s)) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  ∃ m : ℕ, ∃ b : Module.Basis (Fin (m + 2)) ℝ E,
    ChartCurrentTests b (fun s => canonicalFundamentalForm (g s)) A u

/-- The current tests supply the initial condition in both scalar formulations. -/
theorem given_solution_of_chart_current {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    {A B : DifferentialForm II U 2} {μ : Measure U}
    {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U} {u : U → ℝ}
    (hc : ChartSolution T τ A B μ φ g u) :
    GivenSolution T τ A B μ φ g u ∧ SegmentSolution T A B μ φ g u := by
  obtain ⟨hφ, hb, hg, hv, hu, hl, m, b, hw⟩ := hc
  have hs : SegmentSolution T A B μ φ g u :=
    ⟨hφ, hb, hg, (pointwise_volume_iff hτ g μ (fun s => ⇑(φ s)) hφ).mp hv,
      hu, hl, initial_forms_of_chart_currents b hw⟩
  exact ⟨(given_solution_iff hτ A B μ φ g u).mpr hs, hs⟩

end MMPCheck
end
