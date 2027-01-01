/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.PhaseJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailAlgebra

/-! # Uniform translated scalar and normal derivative throughout the end -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

/-- The same translated reference is smooth on every exterior with positive translated height. -/
theorem smooth_shifted_profile {B : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ B (Ioi 0)) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun s => B (s + c)) (Ioi (-c)) := by
  apply hs.comp (contDiff_id.add contDiff_const).contDiffOn
  intro x hx
  change 0 < x + c
  linarith [show -c < x from hx]

/-- All derivatives of a translated Bryant scalar have polynomial ray bounds. -/
theorem ReferenceScalar.polynomial_shift {B : ℝ → ℝ} (hB : ReferenceScalar B) (c : ℝ) :
    PolynomialDerivativesAtTop (fun t => B (t + c)) := by
  intro j
  obtain ⟨K, _, hK⟩ := hB.bounded_derivatives j
  refine ⟨1, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop c tendsto_id).eventually hK,
    eventually_ge_atTop K] with s hs hKs
  rw [iteratedDeriv_comp_add_const, pow_one]
  exact hs.trans hKs

namespace NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [T3Space M] in
/-- The actual scalar on a translated shell differs uniformly from its reference scalar. -/
theorem scalar_phase_value {B : ℝ → ℝ} {c : ℝ}
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hphase : ExpSmall (fun s => C.scalarProfile s - B (s + c))) :
    TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c)) := by
  apply (hiso.value.add (hphase.comp_height norm)).congr
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (C.start + 3))] with x hx
  rw [C.scalarProfile_eq hx]
  ring

omit [T3Space M] in
/-- Uniform scalar convergence to zero over all angular directions after tracking the ray. -/
theorem chartScalar_zero {B : ℝ → ℝ} (hB : ReferenceScalar B) {c : ℝ}
    (hsc : TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c))) :
    Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0) := by
  have hB' := (tendsto_zero_of_mul_argument hB.leading).comp
    ((tendsto_atTop_add_const_right atTop c (tendsto_id (α := ℝ))).comp
      (tendsto_comap (f := (norm : Euc 4 → ℝ))))
  have hh := hsc.tendsto_zero.add hB'
  rw [add_zero] at hh
  exact hh.congr (fun x => sub_add_cancel _ _)

set_option maxHeartbeats 650000 in
-- Composition of the exterior chart, a radial scalar and their iterated jets unfolds both models.
/-- Cartesian interpolation of the scalar phase gives every order of the scalar
component of the matched-end condition. -/
theorem shellJetDecay_scalar_phase {B : ℝ → ℝ} (hB : ReferenceScalar B)
    (hBs : ContDiffOn ℝ ∞ B (Ioi 0)) (hsrc : PolynomialJetGrowth
      (fun x => metricScalarAt g (C.chart x))) {c : ℝ}
    (hsc : TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c))) :
    ShellJetDecay (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c)) := by
  let S := max C.start (-c)
  let U := {x : Euc 4 | S < ‖x‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUt : U ∈ ∞₄ := tendsto_comap.eventually (eventually_gt_atTop S)
  have h₁ : ContDiffOn ℝ ∞ (fun x => metricScalarAt g (C.chart x)) U := by
    apply ((metricScalar_smooth g).comp_contMDiffOn C.chart.contMDiffOn).contDiffOn.mono
    intro x hx
    exact (C.source_iff x).mpr ((le_max_left ..).trans_lt hx)
  have hN : ContDiffOn ℝ ∞ (norm : Euc 4 → ℝ) U := by
    intro x hx
    have hpos : 0 < ‖x‖ := C.start_pos.trans ((le_max_left ..).trans_lt hx)
    exact (contDiffAt_norm ℝ (norm_pos_iff.mp hpos)).contDiffWithinAt
  have h₂ : ContDiffOn ℝ ∞ (fun x : Euc 4 => B (‖x‖ + c)) U :=
    (smooth_shifted_profile hBs c).comp hN (fun x hx =>
      show -c < ‖x‖ from (le_max_right C.start (-c)).trans_lt hx)
  have hBpoly : PolynomialJetGrowth (fun x : Euc 4 => B (‖x‖ + c)) :=
    polynomialJetGrowth_radial (H := Euc 4) (σ := fun t : ℝ => B (t + c))
      (smooth_shifted_profile hBs c) (hB.polynomial_shift c)
  have huG := PolynomialJetGrowth.sub_on (f := fun x : Euc 4 => metricScalarAt g (C.chart x))
    (g := fun x : Euc 4 => B (‖x‖ + c)) hU hUt h₁ h₂ hsrc hBpoly
  exact shellJetDecay_of_interpolation (S := S) hsc (h₁.sub h₂) huG

/-- The radial part of the differentiated angular error is bounded by its first Cartesian jet. -/
theorem radial_scalar_error_value (hsol : PositiveSolitonChart g f)
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hzero : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0)) :
    TailExp norm (fun x => -2 * ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x) -
      deriv C.scalarProfile ‖x‖) := by
  let U := (BryantComparison.difference g f C.scalarProfile_smooth : M → ℝ) ∘ C.chart
  obtain ⟨K, hK, a, ha, T, hT⟩ := C.shellJetDecay_comparison_error hiso 1
  refine tailExp_iff_eventually.mpr ⟨K, hK, a, ha, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop T),
    tendsto_comap.eventually (eventually_gt_atTop C.start),
    hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hxT hxS hR
  let s := ‖x‖
  let θ := ‖x‖⁻¹ • x
  have hs : 0 < s := C.start_pos.trans hxS
  have hθ : ‖θ‖ = 1 := by
    have hxpos : 0 < ‖x‖ := hs
    simp [θ, norm_smul, hxpos.ne']
  have hx : s • θ = x := by simp [s, θ, smul_smul, mul_inv_cancel₀ hs.ne']
  have hRx : metricScalarAt g (C.chart (s • θ)) < 1 := hx ▸ hR
  have hD := C.hasDerivAt_scalar_ray hsol hxS hθ hRx
  have hF := (C.scalarProfile_smooth.differentiable (by simp) s).hasDerivAt
  have hU : ContDiffAt ℝ ∞ U x := ((BryantComparison.difference g f
    C.scalarProfile_smooth).contMDiff.contMDiffAt.comp x
      (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds ((C.source_iff x).mpr hxS))))
        |>.contDiffAt
  have hpath : HasDerivAt (fun r : ℝ => r • θ) θ s := by
    simpa using (hasDerivAt_id s).smul_const θ
  have hur := (hU.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s hpath hx.symm
  have he : (fun t : ℝ => U (t • θ)) =ᶠ[𝓝 s]
      (fun t => metricScalarAt g (C.chart (t • θ)) - C.scalarProfile t) := by
    filter_upwards [Ioi_mem_nhds hxS] with t ht
    simp only [U, Function.comp_apply, BryantComparison.difference_apply, C.potential_ray ht hθ]
  have heq := hur.unique ((hD.sub hF).congr_of_eventuallyEq he)
  rw [hx] at heq
  change ‖-2 * ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x) -
    deriv C.scalarProfile s‖ ≤ _
  rw [← heq]
  apply ((fderiv ℝ U x).le_opNorm θ).trans
  rw [hθ, mul_one]
  simpa only [norm_iteratedFDeriv_one] using hT x hxT 1 le_rfl

/-- The selected phase controls the full normal derivative over all angular directions. -/
theorem radial_scalar_phase_value {B : ℝ → ℝ} (hB : ReferenceScalar B)
    (hsol : PositiveSolitonChart g f) (hBs : ContDiffOn ℝ ∞ B (Ioi 0)) (hsrc : PolynomialJetGrowth
      (fun x => metricScalarAt g (C.chart x))) {c : ℝ}
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hphase : ExpSmall (fun s => C.scalarProfile s - B (s + c))) :
    TailExp norm (fun x => -2 * ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x) -
      deriv B (‖x‖ + c)) := by
  have hs := C.scalar_phase_value hiso hphase
  have hq := C.radial_scalar_error_value hsol hiso (C.chartScalar_zero hB hs)
  have he : ExpSmall (fun s => deriv C.scalarProfile s - deriv B (s + c)) := by
    simpa only [iteratedDeriv_one] using C.expSmall_phase_jets hB hBs hsrc hphase 1
  apply (hq.add (he.comp_height norm)).congr
  exact .of_forall (fun _ => by ring)

end NormalEndChart
end BryantBlueprint
