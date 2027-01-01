/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineCeiling
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian

/-! # Physical volume from compact Kähler mass tests -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Bounded potentials and small Levi cutoffs give finite physical
volume, with the real volume normalized by the complex factorial. -/
def nativeDiscClockVolumeContract (g h : SmoothRiemannianMetric II M) : Prop :=
  let α := canonicalFundamentalForm g
  let B := canonicalFundamentalForm h
  let μ := riemannianVolumeMeasure II M g
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler g → CanonicalKahlerPotential.IsKahler h →
  IsFiniteMeasure ν → nativeSmallLeviCutoffs B →
  ∀ k : ℕ, Module.finrank ℂ E = k + 1 →
    ∀ (H U : ℝ) (u : C^∞⟮II, M; ℝ⟯), 0 ≤ H → 0 ≤ U → (∀ x, u x ∈ Icc (-U) 0) →
      IsSemipositive11 (H • B + manifoldDdc J u u.contMDiff - α) →
        IsFiniteMeasure μ ∧ μ.real univ ≤ H ^ (k + 1) * ν.real univ

open DifferentialGeometry.DifferentialForm
open private oriented_pair hermitian_reference reference_mass exhaust_trace from
  RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

private lemma volume_test_limit {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (g : SmoothRiemannianMetric II M) (hg : CanonicalKahler.Hermitian g)
    (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E)
    (hp : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr (by omega :
      (k + 1) * 2 = 2 * (k + 1)))))
    (V : ℝ) (hv : 0 ≤ V)
    (h : nativeMassCeiling b (castForm (by omega)
      (formWedgePow (canonicalFundamentalForm g) (k + 1))) (((k + 1).factorial : ℝ) * V)) :
    let μ := riemannianVolumeMeasure II M g
    IsFiniteMeasure μ ∧ μ.real univ ≤ V := by
  intro μ
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have ht := exhaust_trace μ (fun _ => 1) (fun _ => zero_le_one) V hv (by
    intro f hf hr
    obtain ⟨hi, he⟩ := TerminalPhysicalVolume.integral_compact_support_volume hd
      (by omega) g hg b hp f hf
    simp only [mul_one]
    refine ⟨hi, ?_⟩
    rw [castForm_fun_smul] at he
    rw [he, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm V]
    exact h f hf hr)
  refine ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp ht.1, ?_⟩
  simpa only [integral_const, smul_eq_mul, mul_one] using ht.2

/-- Take the empty fixed tail in the compact mass comparison.
The common factorial cancels before the exhaustion limit. -/
theorem native_disc_clock_volume (g h : SmoothRiemannianMetric II M) :
    nativeDiscClockVolumeContract g h := by
  unfold nativeDiscClockVolumeContract
  intro α B μ ν hg hh hν cut k hd H U u hH hU hu hm
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨b, hb, hp⟩ := oriented_pair hd
  have hr := reference_mass hd h hh.1 hν b hp
  have ha : IsClosedReal11 α := ⟨hg.2, (hermitian_reference g hg.1).1⟩
  have hc : IsClosedReal11 B := ⟨hh.2, (hermitian_reference h hh.1).1⟩
  have hpos (x v) (hv : v ≠ 0) : 0 < B x ![v, J x v] := by
    rw [show B = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos x v hv
  have hpa (x v) (hv : v ≠ 0) : 0 < α x ![v, J x v] := by
    rw [show α = canonicalFundamentalForm g from rfl, canonicalFundamentalForm_apply g hg.1, hg.1]
    exact g.pos x v hv
  have hzero : formWedgePow B 0 = oneForm E M := by rw [formWedgePow, castForm_rfl]
  have hm' := native_open_mass α B ha hpa hc hpos cut H U u hH hU hu hm
    (k + 1) (k + 1) 0 (by omega) b hb (formWedgePow B 0)
    (exteriorDerivative_formWedgePow hc.1 _) (jPullback_formWedgePow jPullbackSmooth hc.2 _)
    (PositiveCone.isStronglyPositive_formWedgePow B hc.2 hpos _)
    (((k + 1).factorial : ℝ) * ν.real univ) (by
      rw [hzero, wedge_oneForm]
      exact hr)
  rw [hzero, wedge_oneForm, mul_left_comm] at hm'
  exact volume_test_limit hd g hg.1 b hp _ (mul_nonneg (pow_nonneg hH _) measureReal_nonneg) hm'

end DifferentialGeometry.PDE.RicciFlow
end
