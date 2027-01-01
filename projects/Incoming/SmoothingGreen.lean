/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingTraceInputs
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Compact testing of a logarithmic trace with an integrable error -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem green_transition (g : SmoothRiemannianMetric I G)
    {Q : G → ℝ} (sm : ContMDiff I 𝓘(ℝ) ∞ Q) (L : ℝ) :
    (∫ x, Real.smoothTransition (Q x - L) * laplacian (LeviCivita g) g Q x ∂(vol g)) ≤ 0 := by
  let β := fun r => Real.smoothTransition (r - L)
  have smooth : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have mon : Monotone β :=
    fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)
  have ibp : (∫ x, g.inner x (gradientFun g (β ∘ Q) x) (gradientFun g Q x) ∂(vol g)) =
      -∫ x, β (Q x) * ΔG g ⟨Q, sm⟩ x ∂(vol g) :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      (smooth.contMDiff.comp sm) sm (HasCompactSupport.of_compactSpace _)
  simp_rw [laplacian_levi_eq g sm]
  apply neg_nonneg.mp
  rw [← ibp]
  apply integral_nonneg
  intro x
  change 0 ≤ g.inner x (gradientFun g (fun y => β (Q y)) x) (gradientFun g Q x)
  rw [gradientFun_comp g (smooth.differentiable (by simp) _)
    (sm.mdifferentiable (by simp) x), map_smul, _root_.smul_apply, smul_eq_mul]
  exact mul_nonneg mon.deriv_nonneg (metric_inner_self_nonneg g x _)

/-- One compact Green test controls the volume of any measurable
subset beyond the transition by twice the total Ricci loss. -/
theorem smoothing_green (g : SmoothRiemannianMetric I G)
    {Q e : G → ℝ} (sm : ContMDiff I 𝓘(ℝ) ∞ Q) (hi : Integrable e (vol g))
    (he : ∀ x, 0 ≤ e x) (L : ℝ)
    (ineq : ∀ x, L < Q x → 1 - 2 * e x ≤ laplacian (LeviCivita g) g Q x)
    (U : Set G) (meas : MeasurableSet U) (sub : ∀ x ∈ U, L + 1 ≤ Q x) :
    (vol g).real U ≤ 2 * ∫ x, e x ∂(vol g) := by
  have : IsFiniteMeasure (vol g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let w := fun x => Real.smoothTransition (Q x - L)
  let Δ := laplacian (LeviCivita g) g Q
  have cw : Continuous w :=
    Real.smoothTransition.continuous.comp (sm.continuous.sub continuous_const)
  have cd : Continuous Δ := by
    have eq : Δ = ΔG g ⟨Q, sm⟩ := funext (laplacian_levi_eq g sm)
    exact eq.symm ▸ (Δ_g_contMDiff g ⟨Q, sm⟩).continuous
  have hw : Integrable (fun x => w x * Δ x) (vol g) :=
    (cw.mul cd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (x : G) : U.indicator (fun _ => (1 : ℝ)) x ≤ w x * Δ x + 2 * e x := by
    have hn := he x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, show w x = 1 from
        Real.smoothTransition.one_of_one_le (by linarith [sub x hx]), one_mul]
      linarith [show 1 - 2 * e x ≤ Δ x from ineq x (by linarith [sub x hx])]
    rw [indicator_of_notMem hx]
    by_cases hq : L < Q x
    · have hp : 0 ≤ w x := Real.smoothTransition.nonneg _
      have hb : w x ≤ 1 := Real.smoothTransition.le_one _
      have hd : 1 - 2 * e x ≤ Δ x := ineq x hq
      linarith only [hp, mul_le_mul_of_nonneg_left hd hp, mul_le_mul_of_nonneg_right hb hn]
    · rw [show w x = 0 from Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hq))]
      linarith
  have est := integral_mono ((integrable_const (1 : ℝ)).indicator meas) (hw.add (hi.const_mul 2)) h
  simp only [Pi.add_apply] at est
  rw [integral_indicator meas, setIntegral_const, smul_eq_mul, mul_one, integral_add hw
    (hi.const_mul 2), integral_const_mul] at est
  exact est.trans (add_le_of_nonpos_left (green_transition g sm L))

end MMPCheck.Projective
end
