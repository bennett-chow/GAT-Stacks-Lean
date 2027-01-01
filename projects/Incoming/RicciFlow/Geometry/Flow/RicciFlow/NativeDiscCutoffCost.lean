/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTripleMaximum

/-! # Uniform cost of a cutoff vanishing at the initial clock -/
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

/-- The constant is selected before the clock and the metric.
Only a duration bound and the fixed two metric orders enter. -/
def nativeDiscCutoffCostContract : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (U : Set V)
    (ψ : V → ℝ) (R L : ℝ), IsCompact U → (∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) →
    1 ≤ R → 0 ≤ L → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (s t : ℝ), s ≤ t → t - s ≤ L → ∀ z ∈ U, ∀ g : V →L[ℝ] V →L[ℝ] ℝ,
      (∀ a, ‖a‖ ^ 2 ≤ R * g a a ∧ g a a ≤ R * ‖a‖ ^ 2) →
      let ρ := fun r p => (r - s) * ψ p
      ContDiffAt ℝ ∞ (ρ t) z ∧ |ρ t z| ≤ K ∧ (∑ i, g (b i) (b i)) ≤ K ∧
      (∀ v, g v v = 1 → (∑ i, (b.repr v i) ^ 2) ≤ K) ∧
      ∀ e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
        Matrix.of (fun i j => g (e i) (e j)) = 1 →
        (∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2) ≤ K ∧
        ∃ k, HasDerivAt (fun r => ρ r z) k t ∧ |k + nativeMetricTrace e z (ρ t)| ≤ K

open private cutoff_uniform coord_uniform direction_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
open private cutoff_linear from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffMaximum

/-- The fixed cutoff has a compact first and second derivative
budget on all frames of length at most R. Elapsed time multiplies
the first two spatial derivatives, and its time derivative is one. -/
theorem native_disc_cutoff_cost : nativeDiscCutoffCostContract := by
  intro V _ _ _ b U ψ R L hc hψ hR hL
  have hcont : ContinuousOn ψ U := fun z hz => (hψ z hz).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont
  obtain ⟨B, hB, hm, hcut, hcoord, hsum⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop M).and
      ((cutoff_uniform U ψ R hc hψ).and ((coord_uniform b R).and
        (eventually_ge_atTop (∑ i, R * ‖b i‖ ^ 2)))))).exists
  have hb := zero_le_one.trans hB
  let K := B + L * B + L ^ 2 * B
  have h₁ : B + L * B ≤ K := le_add_of_nonneg_right (by positivity)
  have h₂ := (le_add_of_nonneg_right (mul_nonneg hL hb)).trans h₁
  refine ⟨K, hB.trans h₂, ?_⟩
  intro s t hst hl z hz g hg ρ
  have ht : 0 ≤ t - s := sub_nonneg.mpr hst
  have hp : |ψ z| ≤ B := (hM z hz).trans hm
  have hn := direction_bound R hR g hg
  refine ⟨contDiffAt_const.mul (hψ z hz), ?_, ?_, fun v hv => (hcoord v (hn v hv)).trans h₂, ?_⟩
  · unfold ρ
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul hl hp (abs_nonneg _) hL).trans ((le_add_of_nonneg_left hb).trans h₁)
  · exact (Finset.sum_le_sum fun i _ => (hg (b i)).2).trans (hsum.trans h₂)
  intro e he
  have hlen (i) : ‖e i‖ ≤ R := by
    apply hn
    simpa using congrArg (fun N => N i i) he
  obtain ⟨_, htr, hj⟩ := hcut z hz e hlen
  constructor
  · unfold ρ
    rw [fderiv_const_mul ((hψ z hz).differentiableAt (by simp))]
    simp only [_root_.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul (pow_le_pow_left₀ ht hl 2) hj (by positivity) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨ψ z, ?_, ?_⟩
  · simpa only [one_mul] using (((hasDerivAt_id' t).sub_const s).mul_const (ψ z))
  have htrace : nativeMetricTrace e z (ρ t) = (t - s) * nativeMetricTrace e z ψ := by
    simpa only [sub_zero] using cutoff_linear e z (t - s) 0 ψ (hψ z hz)
  rw [htrace]
  refine (abs_add_le _ _).trans ((add_le_add hp ?_).trans h₁)
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_mul hl htr (abs_nonneg _) hL

end DifferentialGeometry.PDE.RicciFlow
end
