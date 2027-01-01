/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Analysis.Calculus.SmoothTransition
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Uniformly bounded smooth scalar approximation

A fixed smooth scalar contraction preserves a supplied compact smooth
approximation of a bounded weak scalar pair. Both limits use the original
metric gradient witness and the actual Riemannian volume measure.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

private def saturation (C η t : ℝ) : ℝ :=
  (Real.smoothAbs (η / 4) (t + (C + η / 2)) -
    Real.smoothAbs (η / 4) (t - (C + η / 2))) / 2

private lemma saturation_smooth (C η : ℝ) : ContDiff ℝ ∞ (saturation C η) :=
  (((Real.smoothAbs.contDiff _).comp (contDiff_id.add contDiff_const)).sub
    ((Real.smoothAbs.contDiff _).comp (contDiff_id.sub contDiff_const))).div_const 2

private lemma saturation_zero (C η : ℝ) (hη : 0 < η) : saturation C η 0 = 0 := by
  dsimp [saturation]
  rw [zero_add, zero_sub, Real.smoothAbs.neg (by positivity)]
  simp

private lemma saturation_identity {C η t : ℝ} (hη : 0 < η)
    (ht : |t| ≤ C + η / 4) : saturation C η t = t := by
  obtain ⟨htl, htr⟩ := abs_le.mp ht
  have hplus : η / 4 ≤ t + (C + η / 2) := by linarith
  have hminus : t - (C + η / 2) ≤ -(η / 4) := by linarith
  dsimp [saturation]
  rw [Real.smoothAbs.eq_self_of_le (by positivity) hplus,
    Real.smoothAbs.eq_neg_of_le (by positivity) hminus]
  ring

private lemma saturation_lipschitz (C η : ℝ) : LipschitzWith 1 (saturation C η) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hp := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t + (C + η / 2)) (s + (C + η / 2))
  have hm := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t - (C + η / 2)) (s - (C + η / 2))
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right] at hp hm
  rw [Real.dist_eq]
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have heq : saturation C η t - saturation C η s =
      ((Real.smoothAbs (η / 4) (t + (C + η / 2)) -
        Real.smoothAbs (η / 4) (s + (C + η / 2))) -
       (Real.smoothAbs (η / 4) (t - (C + η / 2)) -
        Real.smoothAbs (η / 4) (s - (C + η / 2)))) / 2 := by
    dsimp [saturation]
    ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub
    (Real.smoothAbs (η / 4) (t + (C + η / 2)) -
      Real.smoothAbs (η / 4) (s + (C + η / 2)))
    (Real.smoothAbs (η / 4) (t - (C + η / 2)) -
      Real.smoothAbs (η / 4) (s - (C + η / 2)))
  linarith

private lemma saturation_bound (C η t : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    |saturation C η t| ≤ C + η := by
  have h := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t + (C + η / 2)) (t - (C + η / 2))
  have heq : t + (C + η / 2) - (t - (C + η / 2)) = 2 * (C + η / 2) := by ring
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, heq] at h
  rw [abs_of_nonneg (show 0 ≤ 2 * (C + η / 2) by positivity)] at h
  dsimp [saturation]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma saturation_deriv_one {C η t : ℝ} (hη : 0 < η)
    (ht : |t| < C + η / 4) : deriv (saturation C η) t = 1 := by
  have heq : saturation C η =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds ht] with s hs
    exact saturation_identity hη hs.le
  simpa using heq.deriv_eq

private lemma measure_bad_set_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k => μ {x | r ≤ |f k x|}) atTop (𝓝 0) := by
  have hbound (k : ℕ) : μ {x | r ≤ |f k x|} ≤
      (ENNReal.ofReal r)⁻¹ ^ (2 : ℝ) * eLpNorm (f k) 2 μ ^ (2 : ℝ) := by
    have h := meas_ge_le_mul_pow_eLpNorm_enorm μ (p := 2) (f := f k)
      (by norm_num) (by norm_num) (ε := ENNReal.ofReal r)
      (by positivity) (by simp)
    simpa only [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using h
  have hlim := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal r)⁻¹ ^ (2 : ℝ))
    (hf.ennrpow_const (2 : ℝ)) (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim) (fun _ => zero_le) hbound

private lemma indicator_norm_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : α → ℝ}
    (hN : MemLp N 2 μ) {A : ℕ → Set α}
    (hA : ∀ k, MeasurableSet (A k))
    (hlim : Tendsto (fun k => μ (A k)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((A k).indicator N) 2 μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hsmall⟩ := hN.eLpNorm_indicator_le (by norm_num) (by norm_num) hε
  exact (ENNReal.tendsto_nhds_zero.1 hlim δ hδ).mono fun k hk =>
    hsmall (A k) (hA k) hk

private lemma saturation_defect_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u N : α → ℝ} {v : ℕ → α → ℝ}
    (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hlim : Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2 μ) atTop (𝓝 0))
    {C η : ℝ} (hu : ∀ x, |u x| ≤ C) (hη : 0 < η) :
    Tendsto (fun k => eLpNorm
      (fun x => |deriv (saturation C η) (v k x) - 1| * N x) 2 μ)
      atTop (𝓝 0) := by
  classical
  let A (k : ℕ) := {x | η / 4 ≤ |v k x - u x|}
  let H (k : ℕ) := toMeasurable μ (A k)
  have hmeasure : Tendsto (fun k => μ (H k)) atTop (𝓝 0) := by
    simpa only [H, measure_toMeasurable] using measure_bad_set_tendsto hlim
      (show 0 < η / 4 by positivity)
  have hind := indicator_norm_tendsto hN (fun k => measurableSet_toMeasurable μ (A k))
    hmeasure
  have hcont : Continuous (deriv (saturation C η)) :=
    (saturation_smooth C η).continuous_deriv (by simp)
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun x => |deriv (saturation C η) (v k x) - 1| * N x) μ :=
    ((hcont.comp_aestronglyMeasurable (hv k)).sub aestronglyMeasurable_const).norm.mul
      hN.aestronglyMeasurable
  have hbound (k : ℕ) : eLpNorm
      (fun x => |deriv (saturation C η) (v k x) - 1| * N x) 2 μ ≤
      ‖(2 : ℝ)‖ₑ * eLpNorm ((H k).indicator N) 2 μ := by
    rw [← eLpNorm_const_smul]
    apply eLpNorm_mono_ae_real (hmeas k)
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hNpos x)),
      Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ H k
    · rw [indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_right _ (hNpos x)
      have hd : |deriv (saturation C η) (v k x)| ≤ 1 := by
        simpa only [Real.norm_eq_abs, NNReal.coe_one] using
          norm_deriv_le_of_lipschitz (x₀ := v k x) (saturation_lipschitz C η)
      have ht := abs_sub (deriv (saturation C η) (v k x)) 1
      norm_num only [abs_one] at ht
      linarith
    · have hsmall : |v k x - u x| < η / 4 :=
        lt_of_not_ge fun h => hx (subset_toMeasurable μ (A k) h)
      have hvsmall : |v k x| < C + η / 4 := by
        have ht : |v k x| ≤ |v k x - u x| + |u x| := by
          simpa only [sub_add_cancel] using abs_add_le (v k x - u x) (u x)
        linarith [hu x]
      rw [saturation_deriv_one hη hvsmall, sub_self, abs_zero, zero_mul,
        indicator_of_notMem hx, mul_zero]
  have hzero := ENNReal.Tendsto.const_mul hind
    (a := ‖(2 : ℝ)‖ₑ) (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hzero) (fun _ => zero_le) hbound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma metric_error_aestronglyMeasurable [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    AEStronglyMeasurable (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
      (gradFun g v x - G x))) (riemannianVolumeMeasure I M g) := by
  let Z := gradG g ⟨v, hv⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    apply Real.sq_sqrt
    by_cases hx : G x = 0
    · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact (g.pos x (G x) hx).le
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hself

/-- A fixed bounded smooth contraction preserves every term of a supplied compact
smooth approximation of a bounded native weak scalar pair. Both actual-volume
`L²` errors converge to zero against the originally supplied metric witness. -/
theorem exists_bounded_smooth_saturation_of_metricL2_approx
    [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (G : ∀ x : M, TangentSpace I x)
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, |u x| ≤ C)
    (v : ℕ → M → ℝ)
    (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k))
    (hvL2 : Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hvGrad : Tendsto (fun k => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v k) x - G x)
        (gradFun g (v k) x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ F : ℝ → ℝ,
      (∀ t, F t = (Real.smoothAbs (η / 4) (t + (C + η / 2)) -
        Real.smoothAbs (η / 4) (t - (C + η / 2))) / 2) ∧
      ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ LipschitzWith 1 F ∧
      (∀ t, |deriv F t| ≤ 1) ∧
      (∀ t, |t| ≤ C + η / 4 → F t = t) ∧
      (∀ t, |F t| ≤ C + η) ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (fun x => F (v k x)) ∧
        HasCompactSupport (fun x => F (v k x)) ∧
        tsupport (fun x => F (v k x)) ⊆ tsupport (v k) ∧
        (∀ x, |F (v k x)| ≤ C + η) ∧
        (∀ x, gradFun g (fun y => F (v k y)) x =
          deriv F (v k x) • gradFun g (v k) x)) ∧
      Tendsto (fun k => eLpNorm (fun x => F (v k x) - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (fun y => F (v k y)) x - G x)
          (gradFun g (fun y => F (v k y)) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let F := saturation C η
  let μ := riemannianVolumeMeasure I M g
  have hFs : ContDiff ℝ ∞ F := saturation_smooth C η
  have hFz : F 0 = 0 := saturation_zero C η hη
  have hFl : LipschitzWith 1 F := saturation_lipschitz C η
  have hFd (t : ℝ) : |deriv F t| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      norm_deriv_le_of_lipschitz (x₀ := t) hFl
  have hFu (x : M) : F (u x) = u x :=
    saturation_identity hη ((hbound x).trans (by linarith))
  have hw (k : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun x => F (v k x)) :=
    hFs.comp_contMDiff (hv k).1
  have hchain (k : ℕ) (x : M) : gradFun g (fun y => F (v k y)) x =
      deriv F (v k x) • gradFun g (v k) x :=
    gradFun_comp g ((hFs.differentiable (by simp)) _) ((hv k).1.mdifferentiableAt (by simp))
  have hscalar (k : ℕ) : eLpNorm (fun x => F (v k x) - u x) 2 μ ≤
      eLpNorm (fun x => v k x - u x) 2 μ := by
    apply eLpNorm_mono_ae ((hw k).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable)
    filter_upwards with x
    have h := hFl.dist_le_mul (v k x) (u x)
    simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, one_mul, hFu x,
      Pi.sub_apply] using h
  have hdefect := saturation_defect_tendsto hGn (fun x => Real.sqrt_nonneg _)
    (fun k => (hv k).1.continuous.aestronglyMeasurable) hvL2 hbound hη
  have hmetric (k : ℕ) : eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (fun y => F (v k y)) x - G x)
        (gradFun g (fun y => F (v k y)) x - G x))) 2 μ ≤
      eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2 μ +
      eLpNorm (fun x => |deriv F (v k x) - 1| * Real.sqrt (g.inner x (G x) (G x))) 2 μ := by
    let A (x : M) := Real.sqrt
      (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))
    let B (x : M) := |deriv F (v k x) - 1| * Real.sqrt (g.inner x (G x) (G x))
    apply le_trans (b := eLpNorm (A + B) 2 μ) _ (eLpNorm_add_le (by norm_num))
    apply eLpNorm_mono_ae_real (metric_error_aestronglyMeasurable hG hGn (hw k))
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have heq : gradFun g (fun y => F (v k y)) x - G x =
        deriv F (v k x) • (gradFun g (v k) x - G x) +
          (deriv F (v k x) - 1) • G x := by
      rw [hchain]
      module
    rw [heq]
    have ht := sqrt_inner_add_le g x
      (deriv F (v k x) • (gradFun g (v k) x - G x))
      ((deriv F (v k x) - 1) • G x)
    rw [sqrt_inner_smul, sqrt_inner_smul] at ht
    exact ht.trans (add_le_add
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hFd _)) le_rfl)
  refine ⟨F, fun _ => rfl, hFs, hFz, hFl, hFd, fun t ht => saturation_identity hη ht,
    (fun t => saturation_bound C η t hC hη), ?_, ?_, ?_⟩
  · intro k
    exact ⟨hw k, (hv k).2.comp_left hFz, tsupport_comp_subset hFz (v k),
      fun x => saturation_bound C η (v k x) hC hη, hchain k⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvL2
      (fun _ => zero_le) hscalar
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hvGrad.add hdefect) (fun _ => zero_le) hmetric

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
