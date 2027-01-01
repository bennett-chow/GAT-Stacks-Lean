/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarTail
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ProfileJets

/-! # Derivatives of the translated scalar and of the angular scalar error -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

/-- Restricting Cartesian polynomial jet bounds to a unit-speed radial line preserves
the exponent at each order. -/
theorem PolynomialJetGrowth.unit_ray {U : Euc 4 → ℝ} (hU : PolynomialJetGrowth U)
    {S : ℝ} (hs : ContDiffOn ℝ ∞ U {x | S < ‖x‖}) {θ : Euc 4} (hθ : ‖θ‖ = 1) :
    PolynomialDerivativesAtTop (fun t : ℝ => U (t • θ)) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ θ
  let W : Set (Euc 4) := {x | S < ‖x‖}
  have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hV := hW.preimage L.continuous
  intro j
  obtain ⟨m, hm⟩ := hU j
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp hm)
  refine ⟨m, ?_⟩
  filter_upwards [eventually_gt_atTop S, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop T]
    with t ht ht₀ htT
  have hn : ‖L t‖ = t := by simp [L, hθ, norm_smul, abs_of_pos ht₀]
  have hw : L t ∈ W := by simpa only [W, mem_ofPred_eq, hn] using ht
  have hv : t ∈ L ⁻¹' W := hw
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ j (U ∘ L) t‖ ≤ t ^ m
  rw [← iteratedFDerivWithin_of_isOpen j hV hv,
    L.iteratedFDerivWithin_comp_right hs hW.uniqueDiffOn hV.uniqueDiffOn hw (by simp),
    iteratedFDerivWithin_of_isOpen j hW hw]
  apply ((iteratedFDeriv ℝ j U (L t)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  simpa [L, hθ, norm_smul, abs_of_pos ht₀] using hT t htT (L t) hn j le_rfl

namespace NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The smooth extension of the ray scalar has the jet bounds of the actual chart scalar. -/
theorem polynomial_scalarProfile (h : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x))) :
    PolynomialDerivativesAtTop C.scalarProfile := by
  have hs : ContDiffOn ℝ ∞ (fun x => metricScalarAt g (C.chart x)) C.chart.source :=
    ((metricScalar_smooth g).comp_contMDiffOn C.chart.contMDiffOn).contDiffOn
  rw [C.source_eq] at hs
  have hu := h.unit_ray hs norm_north
  intro j
  obtain ⟨m, hm⟩ := hu j
  refine ⟨m, ?_⟩
  filter_upwards [eventually_gt_atTop (C.start + 3), hm] with t ht hbound
  have he : C.scalarProfile =ᶠ[𝓝 t] C.rayScalar := by
    filter_upwards [Ioi_mem_nhds ht] with y hy using
      C.scalarProfile_eq (show C.start + 3 < y from hy).le
  rwa [(he.iteratedDeriv j).eq_of_nhds]

/-- On every regular normal ray the outward scalar slope is exactly minus twice radial Ricci. -/
theorem hasDerivAt_scalar_ray (hsol : PositiveSolitonChart g f) {s : ℝ}
    (hst : C.start < s) {θ : Euc 4} (hθ : ‖θ‖ = 1)
    (hR : metricScalarAt g (C.chart (s • θ)) < 1) :
    let x := s • θ
    let p := C.chart x
    HasDerivAt (fun t : ℝ => metricScalarAt g (C.chart (t • θ)))
      (-2 * ricciTensor g p (C.normalVector x) (C.normalVector x)) s := by
  let u : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let x := s • θ
  let p := C.chart x
  have hh := C.ray_derivative u hst hθ
  apply hh.congr_deriv
  have h := BryantComparison.Local.scalar_differential hsol p (gradFun g f p)
  have he : BryantComparison.dEval u p (gradFun g f p) =
      -2 * ricciTensor g p (gradFun g f p) (gradFun g f p) := h
  change (1 - metricScalarAt g p)⁻¹ * BryantComparison.dEval u p _ = _
  rw [he]
  change metricScalarAt g p < 1 at hR
  have ht := sub_pos.mpr hR
  have hq := Real.sq_sqrt ht.le
  have hqp := Real.sqrt_pos.mpr ht
  simp only [normalVector, map_smul, smul_apply, smul_eq_mul]
  let r := ricciTensor g p (gradFun g f p) (gradFun g f p)
  change (1 - metricScalarAt g p)⁻¹ * (-2 * r) = -2 *
    ((√(1 - metricScalarAt g p))⁻¹ * ((√(1 - metricScalarAt g p))⁻¹ * r))
  field_simp [ht.ne', hqp.ne']
  rw [hq]
  ring

/-- The slope limit used by phase tracking follows from radial Ricci tending to zero. -/
theorem slope_tendsto_of_radial_ricci (hsol : PositiveSolitonChart g f)
    (hzero : Tendsto C.rayScalar atTop (𝓝 0))
    (hr : Tendsto (fun t : ℝ => ricciTensor g (C.chart (t • north))
      (C.normalVector (t • north)) (C.normalVector (t • north))) atTop (𝓝 0)) :
    Tendsto (deriv C.scalarProfile) atTop (𝓝 0) := by
  have hlim := hr.const_mul (-2 : ℝ)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (C.start + 3),
    hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht htR
  have he : C.scalarProfile =ᶠ[𝓝 t] C.rayScalar := by
    filter_upwards [Ioi_mem_nhds ht] with y hy using
      C.scalarProfile_eq (show C.start + 3 < y from hy).le
  have hray := C.hasDerivAt_scalar_ray hsol (by linarith) norm_north htR
  exact (hray.congr_of_eventuallyEq he).deriv.symm

/-- The same unique phase matches every differentiated scalar jet. -/
theorem expSmall_phase_jets {B : ℝ → ℝ} (hB : ReferenceScalar B)
    (hBs : ContDiffOn ℝ ∞ B (Ioi 0))
    (hsrc : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x))) {c : ℝ}
    (hphase : ExpSmall (fun s => C.scalarProfile s - B (s + c))) (j : ℕ) :
    ExpSmall (fun s => iteratedDeriv j C.scalarProfile s - iteratedDeriv j B (s + c)) := by
  have hB' : ContDiffOn ℝ ∞ (fun s : ℝ => B (s + c)) (Ioi (-c)) := by
    apply hBs.comp (contDiff_id.add contDiff_const).contDiffOn
    intro s hs
    change 0 < s + c
    linarith [show -c < s from hs]
  have hij (i : ℕ) : ∀ᶠ s in atTop, iteratedDeriv i (fun t => C.scalarProfile t - B (t + c)) s =
      iteratedDeriv i C.scalarProfile s - iteratedDeriv i B (s + c) := by
    filter_upwards [eventually_gt_atTop (-c)] with s hs
    rw [iteratedDeriv_fun_sub (C.scalarProfile_smooth.contDiffAt.of_le (by simp))
      ((hB'.contDiffAt (Ioi_mem_nhds hs)).of_le (by simp)), iteratedDeriv_comp_add_const]
  have hp : PolynomialDerivativesAtTop (fun s => C.scalarProfile s - B (s + c)) := by
    intro i
    obtain ⟨m, hm⟩ := C.polynomial_scalarProfile hsrc i
    obtain ⟨K, _, hK⟩ := hB.bounded_derivatives i
    have hf := (tendsto_atTop_add_const_right atTop c tendsto_id).eventually hK
    refine ⟨m + 2, ?_⟩
    filter_upwards [hij i, hm, hf, eventually_ge_atTop (max 2 K)] with s he hF hB hs
    have hs₂ : 2 ≤ s := (le_max_left ..).trans hs
    have hsp : 1 ≤ s ^ m := one_le_pow₀ (by linarith)
    rw [he, Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    have hF' : |iteratedDeriv i C.scalarProfile s| ≤ s ^ m := hF
    change |iteratedDeriv i B (s + c)| ≤ K at hB
    calc
      _ ≤ s ^ m + s := add_le_add hF' (hB.trans ((le_max_right ..).trans hs))
      _ ≤ s ^ m * s + s ^ m * s := add_le_add (le_mul_of_one_le_right (by positivity) (by linarith))
        (le_mul_of_one_le_left (by linarith) hsp)
      _ ≤ (s ^ m * s) * s := by
        have hh := mul_le_mul_of_nonneg_left hs₂ (by positivity : 0 ≤ s ^ m * s)
        linarith only [hh]
      _ = _ := by ring
  have he := hphase.iteratedDeriv (C.scalarProfile_smooth.contDiffOn.sub hB') hp j
  exact he.of_eventually_abs_le_mul (K := 1) (by norm_num) ((hij j).mono (fun s hs => by
    rw [hs, one_mul]))

end NormalEndChart
end BryantBlueprint
