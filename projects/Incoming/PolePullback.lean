/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels at the restart.
-/
import MatchedDeterminant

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

local notation "II" => 𝓘(ℝ, E)


open DifferentialGeometry.DifferentialForm
local notation "IC" => 𝓘(ℂ, E)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Nonpositive comparison functions for every proper class, with compact
superlevel sets in the open where the flow is smooth. -/
def ComparisonPoles (T : ℝ) (A χ : Form E N 2) : Prop :=
  ∀ r ∈ Ioo 0 T, ∃ f : C^∞⟮II, N; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ f x}) ∧
    (∀ x, f x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
      0 ≤ A x e + r * χ x e + manifoldDdc J f f.contMDiff x e

set_option maxHeartbeats 700000 in
-- Both tangent slots of three pullbacks are compared after passing to real charts.
/-- Pass comparison functions between two regular opens by their
biholomorphism. No extension across either exceptional set is used. -/
theorem pullback_poles (d : M ≃ₘ⟮IC, IC⟯ N) {T : ℝ} {A χ : Form E N 2}
    (poles : ComparisonPoles T A χ) :
    let cd := SchwarzPotential.contMDiff_real_of_complex d.contMDiff
    ComparisonPoles T (pullback d cd A) (pullback d cd χ) := by
  intro cd r hr
  obtain ⟨f, hc, hf, h⟩ := poles r hr
  let g : C^∞⟮II, M; ℝ⟯ := ⟨f ∘ d, f.contMDiff.comp cd⟩
  refine ⟨g, ?_, fun x => hf (d x), ?_⟩
  · intro z
    have him : {x | z ≤ g x} = d.symm '' {y | z ≤ f y} := by
      ext x
      constructor
      · exact fun hx => ⟨d x, hx, d.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change z ≤ f (d (d.symm y))
        rwa [d.apply_symm_apply]
    rw [him]
    exact (hc z).image d.symm.continuous
  intro x v e
  have hJ := fun y => canonicalRealTangentJ_mfderiv (d.contMDiff.mdifferentiable (by simp) y)
  have hg : manifoldDdc J g g.contMDiff = pullback d cd (manifoldDdc J f f.contMDiff) :=
    (pullback_manifoldDdc J J cd hJ f.contMDiff).symm
  let w := mfderiv II II d x v
  have hw : mfderiv II II d x ∘ e = ![w, J (d x) w] := by
    funext i
    fin_cases i
    · rfl
    · exact hJ x v
  rw [hg, pullback_apply, pullback_apply, pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hw]
  exact h (d x) w

end MMPCheck
end
