/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
import OriginalOpenMassSources

/-! # Reference geometry supplies the open logarithmic cost -/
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

/-- One reference Kähler metric and Levi bound work on the entire proper
interval. The size of each shifted potential may depend on the time. -/
def nativeReferenceLogContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M),
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    ∀ (h : SmoothRiemannianMetric II W) (L : C^∞⟮II, W; ℝ⟯) (C H : ℝ),
      let η := canonicalFundamentalForm h
      0 < Module.finrank ℂ E → CanonicalKahlerPotential.IsKahler h →
      IsFiniteMeasure (riemannianVolumeMeasure II W h) →
      nativeSmallLeviCutoffs η → (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
      0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • η) → 0 ≤ H →
      (∀ r ∈ Ioo a T, CanonicalKahlerPotential.IsKahler (S.family.metric r)) →
      (∀ r ∈ Ioo a T, let α := canonicalFundamentalForm ((S.family.metric r).restrictOpen W)
        ∃ (B : ℝ) (u : C^∞⟮II, W; ℝ⟯), 0 ≤ B ∧ (∀ x, u x ∈ Icc (-B) 0) ∧
          IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α)) →
      nativeUniformOpenLog S a T W

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma reference_strict (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahler.Hermitian g) :
    ∀ x v, v ≠ 0 → 0 < canonicalFundamentalForm g x ![v, J x v] := by
  intro x v hv
  rw [canonicalFundamentalForm_apply g hg, hg]
  exact g.pos x v hv

/-- The bound on the potentials disappears separately at each proper time. -/
theorem native_reference_log {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeReferenceLogContract S := by
  intro a T W σ h L C H η hn hh hv hcut hL hK hc he hH hg hpot
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact E W
  obtain ⟨k, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let V := (riemannianVolumeMeasure II W h).real univ
  refine ⟨L, 2 * C * (((k : ℝ) + 1) * H ^ k * V), hL, hK, ?_⟩
  intro r hr g μ
  have ho := HolomorphicPullbackHarmonic.openRestrictionContract (S.family.metric r) W
  have hk : CanonicalKahlerPotential.IsKahler g := ⟨ho.1 (hg r hr).1, ho.2.1 (hg r hr).2⟩
  obtain ⟨B, u, hB, hu, hα⟩ := hpot r hr
  have hm := native_open_trace_mass (canonicalFundamentalForm g) η
    ⟨hk.2, (hermitian_reference g hk.1).1⟩ (reference_strict g hk.1)
    ⟨hh.2, (hermitian_reference h hh.1).1⟩ (reference_strict h hh.1) hcut
    H B u hH hB hu hα k
  obtain ⟨hi, hb, hp, hl⟩ := native_physical_trace g h hk hh.1 hv k hd
    (H ^ k) (pow_nonneg hH k) hm
  refine ⟨fun x => 2 * C * MixedTrace.complexTrace g η x, hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  intro x
  exact ⟨mul_nonneg (by positivity) (hp x), hl L C he x⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_reference_log))

end DifferentialGeometry.PDE.RicciFlow
end
