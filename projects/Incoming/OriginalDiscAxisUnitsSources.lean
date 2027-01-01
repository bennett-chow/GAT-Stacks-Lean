/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisUnits
import OriginalDiscRowPullbackSources

/-! # Resolution neighborhoods from affine germs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

variable [T2Space M]

/-- Supply the actual regular cover premise for the exceptional
slab using centered charts, local factors and affine branch maps. -/
def nativeDiscAffineCoverContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    ∀ (Θ : Form E M 2) (n : ℕ), IsSemipositive11 Θ →
    (∀ p, nativeDiscAffineChart r Θ n p) →
    ∀ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = 1 - Real.log (∏ i, r x i)) →
      ∀ p : M, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
        nativeDiscAdaptedPatch F (h.restrictOpen Ω)
          (DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val Θ) n
          {y | (y : M) ∈ O}

/-- Construct the full regular cover from the actual centers,
allowing the affine presentations to change from point to point. -/
theorem native_disc_affine_cover (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineCoverContract h := by
  intro hh Ω ι _ r ho hs Θ n ht hdata
  apply native_disc_factor_cover h hh Ω r ho Θ n ht
  intro p
  obtain ⟨χ, a, ha, hp, hz, hb, hc, hd, I, j, u, hj, hu, hpos, hon, hoff, hbranch⟩ :=
    native_disc_axis_units Θ r hs n p (hdata p)
  refine ⟨χ, a, ha, hp, hz, hb, hc, hd, I, j, u, hj, hu, hpos, hon, hoff, ?_⟩
  intro i hi
  exact native_disc_affine_rank Θ ht n χ.symm (j i) (2 * a) (hd.mono hb) (hbranch i hi)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_cover))

end DifferentialGeometry.PDE.RicciFlow
end
