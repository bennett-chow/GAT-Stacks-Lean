/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceMargin

/-! # Physical trace mass by one compact superlevel test -/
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

/-- The trace mass follows from the pole sign and the scalar
potential inequality on this slice. The pole can vary by slice. -/
def nativeDiscSchwarzMassContract (g : SmoothRiemannianMetric II M) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  IsFiniteMeasure μ →
  ∀ (P f : C^∞⟮II, M; ℝ⟯) (Q : M → ℝ) (d c U : ℝ), 0 ≤ d → 0 < c →
    (∀ z : ℝ, IsCompact {x | z ≤ P x}) → (∀ x, -U ≤ f x) →
    Continuous Q → (∀ x, 0 ≤ Q x) →
    (∀ x, -d ≤ ΔG g P x - ΔG g f x) →
    (∀ x, ΔG g f x + c * Q x ≤ d) →
    Integrable Q μ ∧ (∫ x, Q x ∂μ) ≤ 2 * d * μ.real univ / c

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-- The first copy of the potential corrects the pole and the
second copy controls the trace. Only one Stokes test is needed. -/
theorem native_disc_schwarz_mass (g : SmoothRiemannianMetric II M) :
    nativeDiscSchwarzMassContract g := by
  unfold nativeDiscSchwarzMassContract
  intro μ hμ P f Q d c U hd hc hP hf hQ hn ha hb
  let Z : C^∞⟮II, M; ℝ⟯ := P + (-2 : ℝ) • f
  have hk (z : ℝ) : IsCompact {x | z ≤ Z x} := by
    apply (hP (z - 2 * U)).of_isClosed_subset
      (isClosed_le continuous_const Z.contMDiff.continuous)
    intro x hx
    change z ≤ P x + -2 * f x at hx
    change z - 2 * U ≤ P x
    linarith only [hx, hf x]
  have he (x) : c * Q x ≤ ΔG g Z x + 2 * d := by
    unfold Z
    rw [Δ_g_add, laplace_scale]
    linarith only [ha x, hb x]
  obtain ⟨hi, hm⟩ := native_disc_clock_stokes g hμ Z (2 * d) (by positivity) hk
    (fun x => by linarith only [he x, mul_nonneg hc.le (hn x)])
  have hd' : Integrable (fun _ : M => 2 * d) μ := integrable_const _
  have hi' : Integrable (fun x => (ΔG g Z x + 2 * d) / c) μ := (hi.add hd').div_const c
  have hle (x) : Q x ≤ (ΔG g Z x + 2 * d) / c :=
    (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (he x))
  have hint : Integrable Q μ := hi'.mono' hQ.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hle x)
  refine ⟨hint, (integral_mono hint hi' hle).trans ?_⟩
  change (∫ x, (ΔG g Z x + 2 * d) / c ∂μ) ≤ _
  rw [integral_div, integral_add (show Integrable (ΔG g Z) μ from hi) hd',
    integral_const, smul_eq_mul]
  exact div_le_div_of_nonneg_right (by linarith only [hm]) hc.le

end DifferentialGeometry.PDE.RicciFlow
end
