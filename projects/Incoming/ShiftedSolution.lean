/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction to positive subintervals of the supplied restart.
-/
import PositiveTranslate
import ProperTrace

/-! # The affine initial-value problem at any positive starting time -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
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

set_option maxHeartbeats 600000 in
-- Infer the joint smoothness and real basis at the translated endpoint.
/-- The original positive solution supplies its own initial condition at
every interior time. This needs neither a zero-time trace nor a new measure. -/
theorem shifted_solution [Nontrivial E] {A χ : DifferentialForm II U 2} {L a T : ℝ}
    {μ : Measure U} {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    (h : PositiveSolution L A χ μ φ g) (ha : a ∈ Ioo 0 L) (he : a + T ≤ L) :
    AffineSolution T (A + a • χ) χ μ (fun s => φ (a + s)) (fun s => g (a + s)) (φ a) := by
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  obtain ⟨hφ, hb, hg, hμ⟩ := positive_translate h ha.1 he
  obtain ⟨K, hK⟩ := h.2.1 a a ha.1 le_rfl ha.2
  have hn := Module.finrank_pos (R := ℂ) (M := E)
  let n := Module.finrank ℂ E
  let b := complexRealBasis (Module.finBasis ℂ E)
  have hm : n * 2 - 2 + 2 = n * 2 := by unfold n; omega
  refine ⟨hφ, hb, hg, hμ, (φ a).contMDiff.continuous.upperSemicontinuous,
    ⟨K, hK a ⟨le_rfl, le_rfl⟩⟩, n * 2 - 2, b, hm, ?_⟩
  exact proper_trace (A := A) (χ := χ) (φ := φ)
    (ωₜ := fun s => canonicalFundamentalForm (g s)) b hm (g a) ha h.1.continuousOn
    (fun s hs => (h.2.2.1 s hs).2)

end MMPCheck
end
