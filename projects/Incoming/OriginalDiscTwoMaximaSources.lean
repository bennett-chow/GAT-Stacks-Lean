/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTwoMaxima
import OriginalDiscFirstNormSources

/-! # Bernstein comparison for two scalar rates in a moving frame -/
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

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- The upper time face is included. A single frame at each point
suffices for both rates, even without a smooth choice of frames. -/
def nativeDiscBernsteinRatesContract : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (K : Set X) (s b H C a c : ℝ) (U V Y : ℝ → X → ℝ),
    let W := Icc s b ×ˢ K
    let δ := a * c / 2
    IsCompact K → 0 < H → 0 ≤ C → 0 < a → 0 < c →
    ContinuousOn (Function.uncurry U) W → ContinuousOn (Function.uncurry V) W →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 ≤ V t z ∧ a * V t z ≤ 1 / 2) →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 < U t z →
      s < t ∧ K ∈ 𝓝 z ∧ U t z ≤ H * Y t z) →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 < U t z → s < t →
      ContDiffAt ℝ ∞ (U t) z ∧ ContDiffAt ℝ ∞ (V t) z ∧
      ∃ (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (p q : ℝ),
        HasDerivAt (fun r => U r z) p t ∧ HasDerivAt (fun r => V r z) q t ∧
        p + nativeMetricTrace e z (U t) ≤ C * (1 + Y t z) + δ * U t z * Y t z ∧
        q + nativeMetricTrace e z (V t) ≤ C - c * Y t z) →
    ∀ t ∈ Icc s b, ∀ z ∈ K, U t z ≤ 2 * H + (2 * C + a * (2 * H) * C) / δ

open private cutoff_trace_nonneg cutoff_linear from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffMaximum
open private trace_add from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

/-- At a positive maximum use one frame for the two upper rates.
Only the time derivative from the left enters the argument. -/
theorem native_disc_bernstein_rates : nativeDiscBernsteinRatesContract := by
  intro X _ _ K s b H C a c U V Y W δ hK hH hC ha hc hu hv hV hU hrate
  apply native_disc_two_maxima K s b H C a c U V Y hK hH hC ha hc hu hv hV hU
  intro t ht z hz hp hst Z hZ F hloc htime
  obtain ⟨hs, hr, e, p, q, dp, dq, h₁, h₂⟩ := hrate t ht z hz hp hst
  have hd := dp.add (dq.const_mul (a * Z))
  have hl := hasDerivWithinAt_nonneg_of_isMaxOn_Icc hst le_rfl htime hd.hasDerivWithinAt
  let G := fun x => a * Z * V t x
  have hg : ContDiffAt ℝ ∞ G z := contDiffAt_const.mul hr
  have htrace : nativeMetricTrace e z G = a * Z * nativeMetricTrace e z (V t) := by
    simpa only [sub_zero] using cutoff_linear e z (a * Z) 0 (V t) hr
  have hs' := cutoff_trace_nonneg e z _ (hs.add hg) hloc
  change 0 ≤ nativeMetricTrace e z (U t + G) at hs'
  rw [trace_add e z hs hg, htrace] at hs'
  have hz' := hp.trans_le hZ
  have hq := mul_le_mul_of_nonneg_left h₂ (mul_pos ha hz').le
  change 0 ≤ C * (1 + Y t z) + δ * U t z * Y t z + a * Z * (C - c * Y t z)
  linarith only [hl, hs', h₁, hq]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_bernstein_rates))

end DifferentialGeometry.PDE.RicciFlow
end
