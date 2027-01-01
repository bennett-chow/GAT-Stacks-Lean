/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
import OriginalPhysicalTraceSources

/-! # The logarithmic cost from a single exhaustion and bounded potentials -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open ComplexManifold ComplexManifold.PotentialCurrent
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩

/-- No scalar cutoff or sign normalization of the potentials is an input. -/
def nativePotentialLogContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M),
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    ∀ (h : SmoothRiemannianMetric II W) (L : C^∞⟮II, W; ℝ⟯) (C H : ℝ),
      let η := canonicalFundamentalForm h
      0 < Module.finrank ℂ E → CanonicalKahlerPotential.IsKahler h →
      IsFiniteMeasure (riemannianVolumeMeasure II W h) →
      (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
      0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • η) → 0 ≤ H →
      (∀ r ∈ Ioo a T, CanonicalKahlerPotential.IsKahler (S.family.metric r)) →
      (∀ r ∈ Ioo a T, let α := canonicalFundamentalForm ((S.family.metric r).restrictOpen W)
        ∃ (B : ℝ) (u : C^∞⟮II, W; ℝ⟯), 0 ≤ B ∧ (∀ x, |u x| ≤ B) ∧
          IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α)) →
      nativeUniformOpenLog S a T W

open private ddc_sub from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

/-- The constructed cutoffs work before any proper time is chosen.
Normalize a potential only after fixing the time. -/
theorem native_potential_log {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativePotentialLogContract S := by
  intro a T W σ h L C H η hn hh hv hL hK hc he hH hg hp
  have hcut := native_levi_cutoffs h hh L C hK hc he
  refine native_reference_log S a T W h L C H hn hh hv hcut hL hK hc he hH hg ?_
  intro r hr α
  obtain ⟨B, u, hB, hu, hd⟩ := hp r hr
  let w : C^∞⟮II, W; ℝ⟯ := ⟨fun _ => B, contMDiff_const⟩
  refine ⟨2 * B, u - w, by positivity, ?_, ?_⟩
  · intro x
    change u x - B ∈ Icc (-(2 * B)) (0 : ℝ)
    obtain ⟨hl, hh'⟩ := abs_le.mp (hu x)
    exact ⟨by linarith, by linarith⟩
  have hw : manifoldDdc J w w.contMDiff = 0 := manifoldDdc_const J B w.contMDiff
  have heq : manifoldDdc J (⇑(u - w)) (u - w).contMDiff = manifoldDdc J u u.contMDiff := by
    rw [ddc_sub, hw, sub_zero]
  rw [heq]
  exact hd

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_log))

end DifferentialGeometry.PDE.RicciFlow
end
