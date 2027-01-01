/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ComparisonSobolevInputs

/-! # Finite energy cutoffs on a fixed affine slice -/

open Set Filter Manifold MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

open private scalar_laplacian_sum from ScalarKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- The pole and the solution have the same affine background. Subtract
the actual potential before taking the trace in the physical metric.
The lower bound has one negative unit for each real frame vector. -/
theorem comparison_cutoffs (g : SmoothRiemannianMetric II M) : PoleCutoffs g := by
  intro hg hfin A χ T t ht poles φ B hφ eq
  obtain ⟨P, proper, neg, pos⟩ := poles t ht
  refine outgoing_cutoffs_of_pole g P φ 1 B one_pos proper neg hφ ?_ hfin
  intro x
  rw [one_mul, scalar_laplacian_sum g hg, scalar_laplacian_sum g hg, ← Finset.sum_sub_distrib]
  have he : -(Module.finrank ℝ E : ℝ) = ∑ _i : Fin (Module.finrank ℝ E), (-1 : ℝ) := by simp
  rw [he]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := smoothOrthoFrameBasis g x i
  have hn : g.inner x u u = 1 := by
    simpa only [u, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      (CurvedMapEnergy.frame_orthonormal g x i i).trans (ite_eq_left rfl)
  have e := congrArg (fun H : DifferentialForm II M 2 => H x ![u, JJ x u]) eq
  rw [canonicalFundamentalForm_apply g hg.1, hg.1, hn, form_add_apply, form_add_apply,
    form_smul_apply] at e
  have hp := pos x u
  change 0 ≤ A x ![u, JJ x u] + t * χ x ![u, JJ x u] +
    manifoldDdc JJ P P.contMDiff x ![u, JJ x u] at hp
  change -1 ≤ manifoldDdc JJ P P.contMDiff x ![u, JJ x u] -
    manifoldDdc JJ φ φ.contMDiff x ![u, JJ x u]
  linarith only [hp, e]

end MMPCheck.Projective
