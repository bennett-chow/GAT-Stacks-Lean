/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockMaximum
import OriginalDiscClockTraceSources

/-! # Comparison with the physical speeds on an open carrier -/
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

/-- The metric difference is bounded by the complex
Hessian of the trial. Its time derivative uses the same
physical density and the positive strictness parameter. -/
def nativeDiscClockContactContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ {ι : Type*} [Fintype ι] (a l : ι → ℝ) (R : M → ℝ)
    (G : ℝ → ι → SmoothRiemannianMetric II M) (g : ℝ → SmoothRiemannianMetric II M)
    (W : ℝ → C^∞⟮II, M; ℝ⟯) (L : M → ℝ) (b K η : ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∑ i, a i * l i) = 1 →
    (∀ x, 0 < R x) → 0 < η → (∀ s : ℝ, IsCompact {x | s ≤ L x}) →
    ContinuousOn (fun p : ℝ × M => W p.1 p.2) (Icc 0 b ×ˢ univ) →
    (∀ t ∈ Icc 0 b, ∀ x, W t x ≤ K + η * L x) → (∀ x, W 0 x ≤ 0) →
    (∀ t ∈ Ioc 0 b, ∀ x, ∀ u : TangentSpace II x,
      (∑ i, a i * (G t i).inner x u u) - (g t).inner x u u ≤
        manifoldDdc J (W t) (W t).contMDiff x ![u, J x u]) →
    (∀ t ∈ Ioc 0 b, ∀ x,
      let v := fun q => 2 * Real.log (riemannianVolumeDensity h q x / R x)
      HasDerivAt (fun r => W r x)
        ((∑ i, a i * l i * (v (G t i) - (Module.finrank ℝ E : ℝ) * Real.log (l i))) -
          v (g t) - η) t) →
    ∀ t ∈ Icc 0 b, ∀ x, W t x ≤ 0

open FCapacityCanonicalApproximation

/-- Use the actual velocities only at a spatial maximum. -/
theorem native_disc_clock_contact (h : SmoothRiemannianMetric II M) :
    nativeDiscClockContactContract h := by
  intro ι _ a l R G g W L b K η ha hl hw hr hη hc hcont hu h₀ hform hd
  refine native_disc_clock_maximum (fun t x => W t x) L b K η hη hc hcont hu h₀ ?_
  intro t ht x hm
  have hmax := manifoldDdc_nonpos_of_isLocalMax E M (W t) (W t).contMDiff x hm
  have ho (u : TangentSpace II x) :
      (∑ i, a i * (G t i).inner x u u) ≤ (g t).inner x u u :=
    sub_nonpos.mp ((hform t ht x u).trans (hmax u))
  have hv := native_disc_velocity_trace h (g t) x (R x) (hr x) (G t) a l ha hl hw ho
  exact ⟨_, hd t ht x, sub_neg.mpr ((sub_nonpos.mpr hv).trans_lt hη)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_clock_contact))

end DifferentialGeometry.PDE.RicciFlow
end
