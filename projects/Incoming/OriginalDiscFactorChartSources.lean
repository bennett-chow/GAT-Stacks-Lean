/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart
import OriginalDiscChartTensorsSources

/-! # Original regular cover from component equations -/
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

/-- Obtain the entire neighborhood input for the resolution
cover from the individual normal crossings data. -/
def nativeDiscFactorCoverContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    ∀ (Θ : Form E M 2) (n : ℕ), IsSemipositive11 Θ →
    (∀ p, nativeDiscFactorData r Θ n p) →
    ∀ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = 1 - Real.log (∏ i, r x i)) →
      ∀ p : M, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
        nativeDiscAdaptedPatch F (h.restrictOpen Ω)
          (DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val Θ) n
          {y | (y : M) ∈ O}

/-- Produce the original regular neighborhoods, including those
centered on intersections, without specifying any new metric or logarithm. -/
theorem native_disc_factor_cover (h : SmoothRiemannianMetric II M) :
    nativeDiscFactorCoverContract h := by
  intro hh Ω ι _ r ho Θ n ht hdata F hF p
  obtain ⟨O, hopen, hp, a, ha, ψ, s, q, hc, hd, hq, hpos, hr, he, hcov⟩ :=
    native_disc_factor_chart Ω r ho Θ n p (hdata p)
  refine ⟨O, hopen, hp, native_disc_geometric_patch h hh Ω Θ ht F n _ a ha ψ s q hc hd hq hpos
    hr ?_ hcov⟩
  intro x hx hs
  obtain ⟨hm, hprod⟩ := he x hx hs
  refine ⟨hm, ?_⟩
  exact (hF ⟨ψ x, hm⟩).trans (congrArg (fun z => 1 - Real.log z) hprod)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_factor_cover))

end DifferentialGeometry.PDE.RicciFlow
end
