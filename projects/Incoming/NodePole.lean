/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ImplicitHorizontalInputs
import ScalarKahler

/-! # A comparison pole with controlled Laplacian on an implicit node -/

noncomputable section

open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "J" => 𝓘(ℝ, F)
local notation "n" => Module.finrank ℝ E

open private scalar_laplacian_sum from ScalarKahler
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

omit [SigmaCompactSpace G] in
/-- Subtract the bounded node potential before tracing. This only
requires semipositivity of the background corrected by the given pole. -/
theorem node_pole (g : SmoothRiemannianMetric I G) : NodePole g := by
  intro hg T r hr A χ poles u hu low eq
  obtain ⟨B, hb⟩ := low
  obtain ⟨ℓ, compact, neg, form⟩ := poles r hr
  let ψ := fun x => ℓ x + (-1 : ℝ) * u x + B
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := contMDiff_affine ℓ.contMDiff hu (-1) B
  have le (x) : ψ x ≤ ℓ x := by
    unfold ψ
    linarith only [show B ≤ u x from hb (mem_range_self x)]
  refine ⟨ψ, hψ, fun x => (le x).trans (neg x), tendsto_atBot.mpr ?_, ?_⟩
  · intro b
    filter_upwards [(compact b).compl_mem_cocompact] with x hx
    exact (le x).trans (le_of_not_ge hx)
  intro x
  rw [laplacian_levi_eq g hψ]
  rw [scalar_laplacian_sum g hg ⟨ψ, hψ⟩ x]
  have sum : -(n : ℝ) = ∑ _i : Fin n, (-1 : ℝ) := by simp
  rw [sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let v := smoothOrthoFrameBasis g x i
  have one : canonicalFundamentalForm g x ![v, JJ x v] = 1 := by
    rw [canonicalFundamentalForm_apply g hg.1, hg.1]
    simpa only [v, smoothOrthoFrameBasis_apply, frame] using
      (frame_orthonormal g x i i).trans (ite_eq_left rfl)
  rw [eq, form_add_apply, form_add_apply, form_smul_apply] at one
  change -1 ≤ manifoldDdc JJ ψ hψ x ![v, JJ x v]
  rw [manifoldDdc_affine_apply ℓ.contMDiff hu (-1) B hψ]
  have good := form x v
  dsimp only at good
  linarith only [one, good]

end MMPCheck.Projective
end
