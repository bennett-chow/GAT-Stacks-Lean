/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedSchauder

/-! # Uniform radial growth from one anchor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A strict trace condition on every nonzero complex direction. -/
def nativeStrictLines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (V : Set E) : Prop :=
  ∀ p ∈ V, ContDiffAt ℝ 2 f p ∧ ∀ v : E, v ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ f) p v v +
      fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v)

/-- A fixed point of height at least −B within the half radius
controls every fourfold increment of the maximum. -/
def nativeRadialBarrierContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → ℝ) (x y z : E) (r R B : ℝ), 0 < r → 4 * r ≤ R → 0 ≤ B →
    ContinuousOn f (Metric.closedBall x R) → nativeStrictLines f (Metric.ball x R) →
    (∀ p ∈ Metric.closedBall x R, f p ≤ 0) →
    dist y x ≤ R / 2 → -B ≤ f y → IsMaxOn f (Metric.closedBall x r) z →
    ∀ w ∈ Metric.closedBall x (4 * r), f w ≤ f z + 2 * (B + 1)

open Metric InnerProductSpace FCapacityCanonicalApproximation
open private disk_hessian_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk

/-- Scaling a ball works with every normalization of Haar measure. -/
theorem native_real_ball_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E)
    [Measure.IsAddHaarMeasure ρ] (x y : E) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ρ.real (ball x (a * r)) = a ^ Module.finrank ℝ E * ρ.real (ball y r) := by
  rw [Measure.addHaar_real_ball_center ρ y, measureReal_def,
    Measure.addHaar_ball_mul_of_pos ρ x ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

private theorem no_log_max {u : ℂ → ℝ} {a : ℝ}
    (hd : ContDiffAt ℝ 2 u 1)
    (hp : 0 < fderiv ℝ (fderiv ℝ u) 1 1 1 +
      fderiv ℝ (fderiv ℝ u) 1 Complex.I Complex.I)
    (hm : IsLocalMax (fun z : ℂ => u z - a * Real.log ‖z‖) 1) : False := by
  let l := fun z : ℂ => Real.log ‖z‖
  have hh : HarmonicAt l 1 :=
    (show AnalyticAt ℂ (fun z : ℂ => z) 1 by fun_prop).harmonicAt_log_norm one_ne_zero
  have hl := hh.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hl
  let F := (1 : ℝ) • u + (-a) • l
  have hf : IsLocalMax F 1 := by simpa [F, l, IsLocalMax, IsMaxFilter, sub_eq_add_neg] using hm
  have h₂ : ContDiffAt ℝ 2 F 1 := (hd.const_smul (1 : ℝ)).add (hh.1.const_smul (-a))
  have hx := add_nonpos (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hf h₂ 1)
    (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hf h₂ Complex.I)
  unfold F at hx
  rw [disk_hessian_sum 1 (-a) hd hh.1] at hx
  simp only [add_apply, smul_apply, smul_eq_mul] at hx
  linarith only [hp, hx, congrArg (a * ·) hl]

private theorem no_radial_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x p : E} {a : ℝ} (hne : p ≠ x) (hd : ContDiffAt ℝ 2 f p)
    (ht : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p v v +
      fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v))
    (hm : IsLocalMax (fun w => f w - a * Real.log (dist w x)) p) : False := by
  let v := p - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let L : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have h₁ : L 1 = v := one_smul ℂ v
  have he : x + L 1 = p := by rw [h₁]; simp [v]
  obtain ⟨h₂, hH⟩ := native_affine_hessian f x L 1 (he.symm ▸ hd)
  refine no_log_max (a := a) h₂ ?_ ?_
  · rw [hH, hH, he, h₁]
    exact ht v hv
  have hc : Tendsto (fun z => x + L z) (𝓝 (1 : ℂ)) (𝓝 p) :=
    he ▸ (continuous_const.add L.continuous).continuousAt
  filter_upwards [hc.eventually hm, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz hz'
  change f (x + L z) - a * Real.log (dist (x + L z) x) ≤ f p - a * Real.log (dist p x) at hz
  change f (x + L z) - a * Real.log ‖z‖ ≤ f (x + L 1) - a * Real.log ‖(1 : ℂ)‖
  rw [he, norm_one, Real.log_one, show L z = z • v from rfl]
  rw [dist_eq_norm, add_sub_cancel_left, show L z = z • v from rfl, norm_smul,
    Real.log_mul (norm_ne_zero_iff.mpr hz') (norm_ne_zero_iff.mpr hv), dist_eq_norm p x] at hz
  unfold v at *
  linarith only [hz]

/-- Subtract one multiple of log distance on the annulus. If the
anchor is outside the inner ball, it rules out the outer boundary.
Only the increment between the two small radii is then used. -/
theorem native_radial_barrier : nativeRadialBarrierContract := by
  intro E _ _ _ f x y z r R B hr hR hb hc ht hu hy ha hz w hw
  have hR' : 0 < R := by linarith
  have hmax (p) (h : dist p x ≤ r) : f p ≤ f z := hz (mem_closedBall.mpr h)
  have hwr := (mem_closedBall.mp hw).trans hR
  rcases le_or_gt (dist y x) r with h | h
  · linarith only [ha, hmax y h, hu w (mem_closedBall.mpr hwr), hb]
  rcases le_or_gt (dist w x) r with h' | h'
  · linarith only [hmax w h', hb]
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let a := (B + 1) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < a := by unfold a; positivity
  have he : a * Real.log 2 = B + 1 := div_mul_cancel₀ _ hlog.ne'
  let K := closedBall x R ∩ {p | r ≤ dist p x}
  let F := fun p => f p - a * Real.log (dist p x)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hF : ContinuousOn F K := (hc.mono inter_subset_left).sub
    (continuousOn_const.mul ((show ContinuousOn (fun p => dist p x) K by fun_prop).log
      fun _ hp => (hr.trans_le hp.2).ne'))
  have hy' : y ∈ K := ⟨mem_closedBall.mpr (by linarith), h.le⟩
  obtain ⟨p, hp, hm⟩ := hk.exists_isMaxOn ⟨y, hy'⟩ hF
  have hpR : dist p x < R := by
    apply (mem_closedBall.mp hp.1).lt_of_ne
    intro heq
    have hl := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2)
      (hr.trans h)) (show 2 * dist y x ≤ R by linarith)
    rw [Real.log_mul (by norm_num) (hr.trans h).ne'] at hl
    have h₁ : F y ≤ F p := hm hy'
    unfold F at h₁
    rw [heq] at h₁
    linarith only [h₁, ha, he, hu p hp.1, mul_le_mul_of_nonneg_left hl hpos.le]
  have hpr : dist p x = r := by
    refine hp.2.eq_or_lt.resolve_right (fun hlt => ?_) |>.symm
    have hn : K ∈ 𝓝 p := by
      refine inter_mem (closedBall_mem_nhds_of_mem (mem_ball.mpr hpR)) ?_
      change ∀ᶠ w in 𝓝 p, r ≤ dist w x
      exact ((continuous_id.dist (continuous_const (y := x))).continuousAt.eventually
        (lt_mem_nhds hlt)).mono fun _ hw => le_of_lt hw
    obtain ⟨hd, htrace⟩ := ht p (mem_ball.mpr hpR)
    exact no_radial_max (dist_pos.mp (hr.trans hlt)) hd htrace (hm.isLocalMax hn)
  have h₁ : F w ≤ F p := hm ⟨mem_closedBall.mpr hwr, h'.le⟩
  unfold F at h₁
  rw [hpr] at h₁
  have h₂ := Real.log_le_log (hr.trans h') (mem_closedBall.mp hw)
  rw [Real.log_mul (by norm_num) hr.ne', show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at h₂
  linarith only [h₁, he, mul_le_mul_of_nonneg_left h₂ hpos.le,
    hmax p hpr.le]

end DifferentialGeometry.PDE.RicciFlow
end
