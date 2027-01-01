/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockRestriction
import OriginalDiscClockAmbientSources

/-! # Uniform logarithmic cost on a smaller regular open -/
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
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩

/-- The smaller open is fixed independently of the physical time.
One upper Levi bound there gives a single integral budget through T. -/
def nativeDiscNestedLogContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  0 < Module.finrank ℂ E →
  ∀ (h q : SmoothRiemannianMetric II M) (f : ℝ → C^∞⟮II, M; ℝ⟯)
    (R : M → ℝ) (A χ : Form E M 2) (T H : ℝ),
    CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure (riemannianVolumeMeasure II M h) →
    nativeDiscAffineClockPath q f S.family.metric R A χ T → 0 ≤ H →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t) ∧
      IsSemipositive11 (H • canonicalFundamentalForm h - (A + t • χ))) →
    ∀ (W : TopologicalSpace.Opens M) (L : C^∞⟮II, W; ℝ⟯) (C : ℝ),
      (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
      0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff +
        C • canonicalFundamentalForm (h.restrictOpen W)) →
      ∀ a : ℝ, 0 ≤ a → nativeUniformOpenLog S a T W

/-- Apply mixed mass on the selected open at each time.
The size of the bounded potential does not enter the final cost. -/
theorem native_disc_nested_log {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscNestedLogContract S := by
  intro hn h q f R A χ T H hh hv path hH hb W L C hL hk hc he a ha
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨hG, hν, hw⟩ := native_disc_clock_restriction h hh hv W
  have ht (t : ℝ) (hr : t ∈ Ioo a T) : t ∈ Ioo 0 T := ⟨ha.trans_lt hr.1, hr.2⟩
  refine native_potential_log S a T W (h.restrictOpen W) L C H hn hG hν hL hk hc he hH
    (fun t hr => (hb t (ht t hr)).1) ?_
  intro t hr α
  have ho := ht t hr
  obtain ⟨B, hB⟩ := path.2.2.2.2.1 t t ho.1 le_rfl ho.2
  let v : C^∞⟮II, W; ℝ⟯ :=
    ⟨(f t) ∘ (Subtype.val : W → M), (f t).contMDiff.comp contMDiff_subtype_val⟩
  refine ⟨|B|, v, abs_nonneg _, ?_, ?_⟩
  · exact fun x => (hB t ⟨le_rfl, le_rfl⟩ x).trans (le_abs_self _)
  exact hw (S.family.metric t) (f t) H (A + t • χ) (hb t ho).2 (path.2.2.2.1 t ho).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_nested_log))

end DifferentialGeometry.PDE.RicciFlow
end
