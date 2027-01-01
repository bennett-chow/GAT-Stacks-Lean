/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.ScalarRate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Convergence of marked lengths on the spherical link

We integrate the evolution of each positive quadratic form value on a fixed
transported level. The bounds on the logarithms are uniform over basepoints and
nonzero tangent vectors. Brendle and Zhao–Zhu use the normal metric evolution
to study the round limit. Here the initial marking is arbitrary.
-/

noncomputable section
open Set Filter Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)

private theorem scalar_factor_bound {s R B H w : ℝ} (hs : 0 < s) (hR : 0 < R) (hh : R ≤ 1 / 2)
    (hr : R ≤ H * w) (hb : |s * R - 3 / 2| ≤ B * w) :
    |2 / 3 * (1 - R)⁻¹ * R - 1 / s| ≤ (2 * B + 2 * H) * w / s := by
  have hd : 0 < 1-R := by linarith
  have heq : 2/3*(1-R)⁻¹*R-1/s = (2/3*(s*R-3/2)+R)/((1-R)*s) := by
    field_simp; ring
  have hnum := abs_add_le (2/3*(s*R-3/2)) R
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2/3), abs_of_pos hR] at hnum
  have hBw := (abs_nonneg _).trans hb
  have hplus : 0 ≤ (2*B+2*H)*w := by nlinarith only [hr,hR.le,hBw]
  rw [heq, abs_div, abs_of_pos (mul_pos hd hs), div_le_div_iff₀ (mul_pos hd hs) hs]
  rw [mul_left_comm ((2*B+2*H)*w), ← mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_right hnum hs.le,
    mul_le_mul_of_nonneg_right hb hs.le, mul_le_mul_of_nonneg_right hr hs.le,
    mul_nonneg (mul_nonneg hplus hs.le) (sub_nonneg.mpr hh),
    mul_nonneg hBw hs.le]

private theorem level_log_derivative_bound (hs : PositiveSolitonChart g f) {s : ℝ}
    (hstart : C.start < s) (q : S) (v : TangentSpace (𝓡 3) q) (hv : v ≠ 0)
    (hR : metricScalarAt g (C.levelSphereMap s q) ≤ 1 / 2) :
    let y := C.levelSphereMap s q
    let R := metricScalarAt g y
    let A (t : ℝ) := (C.normalizedLevelMetric t).inner q v v
    DifferentiableAt ℝ (fun t => Real.log (A t)) s ∧
      |deriv (fun t => Real.log (A t)) s| ≤
        2 * √(normSq0S g y 2 (brendleDeviation g f y)) + |2/3 * (1-R)⁻¹ * R - 1/s| := by
  intro y R A
  let θ := (q : V)
  let Z := dIncl (n := 3) q v
  have hθ : ‖θ‖ = 1 := norm_eq_of_mem_sphere q
  have hZ : angularPart θ Z = Z := by
    have hm : ⟪θ, Z⟫_ℝ = 0 := by
      change inner ℝ (q : V) (dIncl (n := 3) q v) = 0
      rw [← dInclEquiv_coe (n := 3) q]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := 3) q v).property
    simp [angularPart, hm]
  have hp := C.start_pos.trans hstart
  have hpos : 0 < A s := (C.normalizedLevelMetric s).pos q v hv
  have hEq (t : ℝ) (ht : C.start < t) : A t = C.angularForm t θ Z Z / (4*t) := by
    rw [show A t = _ from C.normalizedLevelMetric_inner ht q v v]
    unfold angularForm
    rw [hZ]
    change t / 4 * _ = t^2 * C.gram (t • θ) Z Z / (4*t)
    field_simp [(C.start_pos.trans ht).ne']
    rfl
  have hd := (C.hasDerivAt_normalized_angularForm hs hstart hθ Z Z
    (lt_of_le_of_lt hR (by norm_num))).congr_of_eventuallyEq
    ((lt_mem_nhds hstart).mono fun t ht => hEq t ht)
  have hlog := hd.log hpos.ne'
  refine ⟨hlog.differentiableAt, ?_⟩
  rw [hlog.deriv]
  let P := mfderiv I₄ I₄ C.chart (s • θ) Z
  let G := g.inner y P P
  let T := brendleDeviation g f y
  let U := √(normSq0S g y 2 T)
  have hG : 0 < G := by
    have hscale := C.normalizedLevelMetric_inner hstart q v v
    change A s = (s/4) * G at hscale
    exact pos_of_mul_pos_right (hscale ▸ hpos) (by positivity)
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g y finrank_euclideanSpace_fin
  have hb : |T (vec2 (I := I₄) P P)| ≤ U * G := by
    simpa [vec2, Fin.prod_univ_two, U, G, Real.mul_self_sqrt
      (metric_inner_self_nonneg g y P)] using
      abs_apply_le_sqrt_normSq0S g y 2 e he T (vec2 (I := I₄) P P)
  have hA : C.angularForm s θ Z Z = s^2 * G := by unfold angularForm; rw [hZ]; rfl
  have hAs := hEq s hstart
  rw [hA] at hAs
  have hdE := C.angularEvolutionDefect_eq_brendleDeviation hstart hθ Z Z
  simp only [hZ, hA] at hdE
  let Vslot := T (vec2 (I := I₄) P P)
  let b := 2/3 * (1-R)⁻¹
  let c := b*R-1/s
  change C.angularEvolutionDefect s θ Z Z = b*(s^2*Vslot) + c*(s^2*G) at hdE
  rw [hdE, hAs]
  have halg : (b*(s^2*Vslot) + c*(s^2*G)) / (4*s) / (s^2*G / (4*s)) =
      b * (Vslot / G) + c := by field_simp [hp.ne', hG.ne']
  rw [halg]
  have hb₀ : 0 ≤ b := mul_nonneg (by norm_num) (inv_nonneg.mpr (by change 0 ≤ 1-R; linarith))
  have hb₂ : b ≤ 2 := by
    change 2/3*(1-R)⁻¹ ≤ 2
    rw [← div_eq_mul_inv, div_le_iff₀ (by change 0 < 1-R; linarith)]
    linarith
  have hv' : |Vslot / G| ≤ U := by
    rw [abs_div, abs_of_pos hG, div_le_iff₀ hG]; exact hb
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg hb₀]
  exact add_le_add (mul_le_mul hb₂ hv' (abs_nonneg _) zero_le_two) le_rfl

/-- From one-eighth scalar pinching and half-power Ricci pinching the logarithmic
rate of change of each marked quadratic value is integrable, uniformly over the
entire unit sphere and all nonzero tangent directions. -/
theorem normalizedLevelMetric_log_derivative (hs : PositiveSolitonChart g f)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x))
      (comap (norm : V → ℝ) atTop) (𝓝 0))
    (hscale : ∃ B ≥ 0, ∀ᶠ x in comap (norm : V → ℝ) atTop,
      |‖x‖ * metricScalarAt g (C.chart x) - 3 / 2| ≤ B * ‖x‖ ^ (-(1 / 8 : ℝ)))
    (hT : ∃ J ≥ 0, ∀ᶠ y in comap (f : M → ℝ) atTop,
      √(normSq0S g y 2 (brendleDeviation g f y)) ≤ J * (f y) ^ (-(3 / 2 : ℝ))) :
    ∃ K ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ q : S, ∀ v : TangentSpace (𝓡 3) q, v ≠ 0 →
      let F (t : ℝ) := Real.log ((C.normalizedLevelMetric t).inner q v v)
      DifferentiableAt ℝ F s ∧ |deriv F s| ≤ K * s ^ (-(1 / 8 : ℝ) - 1) := by
  obtain ⟨B, hB, hb⟩ := hscale
  obtain ⟨J, hJ, hj⟩ := hT
  refine ⟨2*J + (2*B+2*(2+B)), by positivity, ?_⟩
  filter_upwards [eventually_comap.mp hb, eventually_comap.mp hj,
    eventually_comap.mp (hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)),
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop C.start] with s hb hj hhalf h₁ hst q v hv
  let y := C.levelSphereMap s q
  let R := metricScalarAt g y
  let w := s ^ (-(1/8 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg (zero_le_one.trans h₁) _
  have hs₀ := C.start_pos.trans hst
  have hnorm : ‖s • (q : V)‖ = s := by
    simp [norm_smul, norm_eq_of_mem_sphere q, abs_of_pos hs₀]
  have hhalf' : R ≤ 1/2 := (hhalf _ hnorm).le
  obtain ⟨hd, hder⟩ := C.level_log_derivative_bound hs hst q v hv hhalf'
  refine ⟨hd, hder.trans ?_⟩
  have hpot : f y = s := C.potential_ray hst (norm_eq_of_mem_sphere q)
  have hu := hj y hpot
  rw [hpot] at hu
  have hx := hb _ hnorm
  rw [hnorm] at hx
  change |s * R - 3/2| ≤ B*w at hx
  have hcoeff : |2/3*(1-R)⁻¹*R-1/s| ≤ (2*B+2*(2+B))*w/s := by
    have hi : s⁻¹ ≤ w := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    have hwi : w / s ≤ w := div_le_self hw h₁
    have hbound : R ≤ (2+B)*w := by
      have hupp := (abs_le.mp hx).2
      have hR' : R ≤ (3/2+B*w)/s := (le_div_iff₀ hs₀).mpr (by linarith)
      rw [add_div, mul_div_assoc, div_eq_mul_inv (3/2 : ℝ)] at hR'
      nlinarith only [hR', hi, mul_le_mul_of_nonneg_left hwi hB, hw]
    exact scalar_factor_bound hs₀ (hs.scalar_pos y) hhalf' hbound hx
  have ht := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : -(3/2 : ℝ) ≤ -(1/8 : ℝ) - 1)
  have hwdiv : w / s = s^(-(1/8 : ℝ)-1) := (Real.rpow_sub_one hs₀.ne' _).symm
  rw [mul_div_assoc, hwdiv] at hcoeff
  change 2 * √(normSq0S g y 2 (brendleDeviation g f y)) + _ ≤ _
  nlinarith only [hu, mul_le_mul_of_nonneg_left ht hJ, hcoeff]

/-- The marked length of every nonzero tangent vector has a positive limit.
A common rate bounds the logarithmic distortion from that limit at all points
and in all tangent directions of the fixed link. -/
theorem normalizedLevelMetric_quadratic_limits (hs : PositiveSolitonChart g f)
    (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x))
      (comap (norm : V → ℝ) atTop) (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) (comap (norm : V → ℝ) atTop) (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) (comap (norm : V → ℝ) atTop) (𝓝 (1 / 3 : ℝ))) :
    ∃ Q : (q : S) → TangentSpace (𝓡 3) q → ℝ,
      (∀ q v, v ≠ 0 → 0 < Q q v ∧
        Tendsto (fun s => (C.normalizedLevelMetric s).inner q v v) atTop (𝓝 (Q q v))) ∧
      ∃ A ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ q v, v ≠ 0 →
        |Real.log ((C.normalizedLevelMetric s).inner q v v) - Real.log (Q q v)| ≤
          A * s ^ (-(1 / 8 : ℝ)) := by
  classical
  obtain ⟨K, hK, hk⟩ := C.normalizedLevelMetric_log_derivative hs hR
    (C.scalar_leading_power_rate hs hf hc hR hlap hric)
    (C.brendleDeviation_half_power_of_cylindrical_curvature hs hf hc hR hlap hric)
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop (1 : ℝ)))
  let F (q : S) (v : TangentSpace (𝓡 3) q) (s : ℝ) :=
    Real.log ((C.normalizedLevelMetric s).inner q v v)
  have hlim (q : S) (v : TangentSpace (𝓡 3) q) (hv : v ≠ 0) :
      Tendsto (F q v) atTop (𝓝 (limUnder atTop (F q v))) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := a) (f' := deriv (F q v))
      (fun t ht => ((ha t ht.le).1 q v hv).1.hasDerivAt)
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(1/8 : ℝ)-1 < -1)
      (zero_lt_one.trans_le (ha a le_rfl).2)).const_mul K).mono'
      (stronglyMeasurable_deriv (F q v)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((ha t ht.le).1 q v hv).2
  refine ⟨fun q v => if v = 0 then 0 else Real.exp (limUnder atTop (F q v)), ?_, ?_⟩
  · intro q v hv
    simp only [ite_eq_right hv]
    refine ⟨Real.exp_pos _, ((Real.continuous_exp.tendsto _).comp (hlim q v hv)).congr ?_⟩
    intro s
    exact Real.exp_log ((C.normalizedLevelMetric s).pos q v hv)
  · refine ⟨K/(1/8), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop a] with s hsa q v hv
    rw [ite_eq_right hv, Real.log_exp]
    exact abs_sub_limit_le_rpow_of_derivative (by norm_num : (0 : ℝ) < 1/8)
      (zero_lt_one.trans_le (ha s hsa).2) (hlim q v hv)
      (fun t ht => ((ha t (hsa.trans ht)).1 q v hv).1.hasDerivAt)
      (fun t ht => ((ha t (hsa.trans ht)).1 q v hv).2)

end BryantBlueprint.NormalEndChart
