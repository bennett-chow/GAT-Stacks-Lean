/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels at the restart.
-/
import PolePullback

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


open DifferentialGeometry.DifferentialForm
local notation "IC" => 𝓘(ℂ, E)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Identify the coefficients as pullbacks from the same regular model.
The label change is a biholomorphism only between the two opens. -/
theorem lift_pole_transfer (d : N ≃ₘ⟮IC, IC⟯ M) (k : M → V) (hk : ContMDiff IC IC ∞ k)
    (j : N → V) (hj : ContMDiff IC IC ∞ j) (he : ∀ x, k (d x) = j x)
    {T : ℝ} {A χ : Form E V 2}
    (poles : let ck := SchwarzPotential.contMDiff_real_of_complex hk
             ComparisonPoles T (pullback k ck A) (pullback k ck χ)) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj
    ComparisonPoles T (pullback j cj A) (pullback j cj χ) := by
  have eq : k ∘ d = j := funext he
  subst j
  have cd := SchwarzPotential.contMDiff_real_of_complex d.contMDiff
  have ck := SchwarzPotential.contMDiff_real_of_complex hk
  intro cj
  rw [pullback_comp d cd k ck, pullback_comp d cd k ck]
  exact pullback_poles d poles

end MMPCheck
end
