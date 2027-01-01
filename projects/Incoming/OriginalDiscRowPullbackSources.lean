/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowPullback
import OriginalDiscRowGramSources

/-! # Tangential rank on all active chart hyperplanes -/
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

/-- The original rank clause at every point of an active
coordinate hyperplane, with no rank or kernel hypothesis. -/
def nativeDiscAffineRankContract (Θ : Form E M 2) : Prop :=
  IsSemipositive11 Θ →
  ∀ (n : ℕ) (ψ : Model (n + 2) → M) (i : Fin (n + 2)) (r : ℝ),
    ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ ψ (Metric.ball 0 r) →
    (∀ y : Model (n + 1), tangentInclusion n y ∈ Metric.ball 0 r →
      nativeDiscAffineBranch Θ ψ i y) →
    ∀ x ∈ Metric.ball (0 : Model (n + 2)) r, coordinate n x = 0 →
      (RankMass.complexGram
        (tangentBilinear (swappedField (nativeDiscChartField Θ ψ) i x))).rank ≤ n

open private field_properties from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors

omit [FiniteDimensional ℂ E] in
/-- At a point of the actual hyperplane split off the zero coordinate,
then use the local affine data and transfer the resulting kernel. -/
theorem native_disc_affine_rank (Θ : Form E M 2) : nativeDiscAffineRankContract Θ := by
  intro ht n ψ i r hψ hdata x hx hzero
  let y : Model (n + 1) := WithLp.toLp 2 (fun j => x j.succ)
  have he : tangentInclusion n y = x := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change tangentInclusion n y 0 = x 0
      change x 0 = 0 at hzero
      simp [hzero]
    change tangentInclusion n y k.succ = x k.succ
    simp [y]
  rw [← he] at hx ⊢
  let T := nativeDiscBranchAxis i
  have hm : T y ∈ Metric.ball 0 r := by
    change swapCoord n i (tangentInclusion n y) ∈ Metric.ball 0 r
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hd := hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds hm)
  have hf := (field_properties Θ ht ψ (T y) (hd.mdifferentiableAt (by simp))).2.2
  obtain ⟨A, K, cr, fld, alg, dom, noeth, ic, frac, ca, l, m, row, z, e, ρ, H,
    hrow, hdim, hρ, hval, hvan, hH⟩ := hdata y hx
  obtain ⟨L, hL, hb⟩ := native_disc_row_pullback Θ n m ψ i y ρ H hd hρ hH
  exact native_disc_row_rank A row hrow n hdim m e z y L
    (hL.congr_of_eventuallyEq hval) hvan (nativeDiscChartField Θ ψ) i hf H hb

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_rank))

end DifferentialGeometry.PDE.RicciFlow
end
