/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJointChart

/-! # A one-sided parabolic estimate with a moving denominator -/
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

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- The clock t may be the last clock. R is the negative
spatial trace. Both homogeneous test functions use the same R. -/
def nativeDiscParabolicContactContract : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (z : V)
    (ρ B T Q : ℝ → V → ℝ) (s t K m k H W : ℝ),
    let R := nativeMetricTrace e z
    let A := nativeTraceWeight K
    let F := fun r p => (ρ r p * B r p) ^ 2 + (A * T r p - m) * Q r p
    s < t → 1 ≤ K → ContDiffAt ℝ ∞ (ρ t) z → ContDiffAt ℝ ∞ (B t) z →
    ContDiffAt ℝ ∞ (T t) z → ContDiffAt ℝ ∞ (Q t) z → Q t z = 1 → fderiv ℝ (Q t) z = 0 →
    HasDerivAt (fun r => ρ r z) k t → HasDerivAt (fun r => B r z) (-(R (B t))) t →
    HasDerivAt (fun r => T r z) (-H) t → HasDerivAt (fun r => Q r z) (-(R (Q t))) t →
    0 ≤ H - R (T t) → 2 * (B t z) ^ 2 ≤ W * (H - R (T t)) →
    |ρ t z| ≤ K → |k + R (ρ t)| ≤ K → (∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2) ≤ K →
    T t z ≤ K → W ≤ K → m = (ρ t z * B t z) ^ 2 + A * T t z →
    IsLocalMax (F t) z → IsMaxOn (fun r => F r z) (Icc s t) t → m ≤ nativeTraceCeiling K

/-- At the final clock the derivative is nonnegative from the
left. Adding it to the negative trace leaves only the trace
defect and cutoff costs. -/
theorem native_disc_parabolic_contact : nativeDiscParabolicContactContract := by
  intro V _ _ e z ρ B T Q s t K m k H W R A F hst hK hρ hB hT hQ h₀ h₁
    dρ dB dT dQ hdef hco hr hc hj ht hw hm hx hu
  have hspace := native_cutoff_maximum V e z (ρ t) (B t) (T t) (Q t) A m
    hρ hB hT hQ h₀ h₁ hm hx
  have hd := ((dρ.mul dB).pow 2).add (((dT.const_mul A).sub_const m).mul dQ)
  have htime := hasDerivWithinAt_nonneg_of_isMaxOn_Icc hst le_rfl hu hd.hasDerivWithinAt
  simp only [Pi.mul_apply, h₀, hm, Nat.cast_ofNat, Nat.reduceSub, pow_one] at htime
  let J₁ := ∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2
  have h : 0 ≤ 2 * ρ t z * (B t z) ^ 2 * (k + R (ρ t)) +
      6 * (B t z) ^ 2 * J₁ + A * (R (T t) - H) := by
    dsimp only [J₁, R] at *
    linarith only [hspace, htime]
  have hk := zero_le_one.trans hK
  have hz : |(0 : ℝ)| ≤ K := by rwa [abs_zero]
  rw [hm]
  apply native_contact_absorption K (ρ t z) (B t z) (T t z) W 0 (R (T t) - H) 0
    (k + R (ρ t)) J₁ 0 hK hr ht hw hk hz hc hj hz
  · rwa [zero_sub, neg_sub]
  · rwa [zero_sub, neg_sub]
  simpa only [mul_zero, zero_add, sub_zero] using h

end DifferentialGeometry.PDE.RicciFlow
end
