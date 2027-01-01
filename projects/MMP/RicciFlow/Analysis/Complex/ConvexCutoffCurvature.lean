/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ConvexLogCutoff
import RicciFlow.Analysis.Complex.MixedLogarithmicMassBound

/-!
# Native curvature of the convex logarithmic cutoff

The cutoff vanishes locally at every section zero. Off the zeros, the exact
logarithmic curvature and scalar chain rule give the reference-form lower bound,
with the original ddC normalization. No global curvature bound is assumed proved.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.ComplexDifferential.ConvexCutoffCurvature
open ClosedForm

/-- The convex profile of the actual weighted squared norm, extended through zeros. -/
def logProfile {d : ℕ} (f : Model d → ℂ) (ψ : Model d → ℝ)
    (C : ℝ) (k : ℕ) (x : Model d) : ℝ :=
  if weightedNorm f ψ x = 0 then 0 else
    Analysis.ConvexLogCutoff.cutoff k (Real.log (weightedNorm f ψ x) - C)

private theorem logProfile_eq_zero_of_small {d : ℕ} (f : Model d → ℂ)
    (ψ : Model d → ℝ) (C : ℝ) (k : ℕ) (x : Model d)
    (hx : weightedNorm f ψ x < Real.exp (C - ((k : ℝ) + 1))) :
    logProfile f ψ C k x = 0 := by
  by_cases hz : weightedNorm f ψ x = 0
  · simp only [logProfile, hz, ite_eq_left]
  · rw [logProfile, ite_eq_right hz]
    apply (Analysis.ConvexLogCutoff.cutoff_spec k).2.1
    have hp := lt_of_le_of_ne (weightedNorm_nonneg f ψ x) (Ne.symm hz)
    have hl := (Real.log_lt_iff_lt_exp hp).mpr hx
    linarith

private theorem logProfile_eventually_zero {d : ℕ} {f : Model d → ℂ}
    {ψ : Model d → ℝ} {x : Model d}
    (hr : ContinuousAt (weightedNorm f ψ) x) (hz : weightedNorm f ψ x = 0)
    (C : ℝ) (k : ℕ) : logProfile f ψ C k =ᶠ[𝓝 x] 0 := by
  have hh : weightedNorm f ψ x < Real.exp (C - ((k : ℝ) + 1)) := by
    rw [hz]
    exact Real.exp_pos _
  filter_upwards [hr.eventually (gt_mem_nhds hh)] with y hy
  exact logProfile_eq_zero_of_small f ψ C k y hy

private theorem logProfile_eventually_comp {d : ℕ} {f : Model d → ℂ}
    {ψ : Model d → ℝ} {x : Model d}
    (hr : ContinuousAt (weightedNorm f ψ) x) (hz : weightedNorm f ψ x ≠ 0)
    (C : ℝ) (k : ℕ) : logProfile f ψ C k =ᶠ[𝓝 x]
      (fun y => Analysis.ConvexLogCutoff.cutoff k (Real.log (weightedNorm f ψ y) - C)) := by
  filter_upwards [hr.eventually_ne hz] with y hy
  simp only [logProfile, ite_eq_right hy]

/-- The original norm profile is smooth on the whole open chart, including zeros. -/
theorem contDiffOn_logProfile {d : ℕ} {Ω : Set (Model d)}
    {f : Model d → ℂ} {ψ : Model d → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (C : ℝ) (k : ℕ) : ContDiffOn ℝ ∞ (logProfile f ψ C k) Ω := by
  intro x hx
  have hr := (contDiffOn_weightedNorm hf hψ).contDiffAt (hΩ.mem_nhds hx)
  by_cases hz : weightedNorm f ψ x = 0
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (logProfile_eventually_zero hr.continuousAt hz C k)).contDiffWithinAt
  · have hcomp := (Analysis.ConvexLogCutoff.cutoff_spec k).1.contDiffAt.comp x
      ((hr.log hz).sub (contDiffAt_const (c := C)))
    exact (hcomp.congr_of_eventuallyEq
      (logProfile_eventually_comp hr.continuousAt hz C k)).contDiffWithinAt

private theorem ddC_sub_const {d : ℕ} (φ : Model d → ℝ) (C : ℝ) (x : Model d) :
    ddC (fun y => φ y - C) x = ddC φ x := by
  have h : fderiv ℝ (fun y => φ y - C) = fderiv ℝ φ :=
    funext fun y => fderiv_sub_const (𝕜 := ℝ) (f := φ) (x := y) C
  rw [ddC, h]
  rfl

/-- The curvature loss is at most c/(k+1) in the actual reference form,
including points on the divisor. -/
theorem ddC_logProfile_lower {d : ℕ} {Ω : Set (Model d)}
    {f : Model d → ℂ} {ψ : Model d → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B : Model d → RealForm d 2)
    (hB : ∀ x ∈ Ω, ∀ v, 0 ≤ B x ![v, complexJ d v])
    {c : ℝ} (hc : 0 ≤ c)
    (hcurv : ∀ x ∈ Ω, ∀ v, ddC ψ x ![v, complexJ d v] ≤ c * B x ![v, complexJ d v])
    (C : ℝ) (k : ℕ) :
    ∀ x ∈ Ω, ∀ v, -(c / ((k : ℝ) + 1)) * B x ![v, complexJ d v] ≤
      ddC (logProfile f ψ C k) x ![v, complexJ d v] := by
  intro x hx v
  have hr := contDiffOn_weightedNorm hf hψ
  have hrx := (hr.contDiffAt (hΩ.mem_nhds hx)).continuousAt
  have hm : 0 < (k : ℝ) + 1 := by positivity
  by_cases hz : weightedNorm f ψ x = 0
  · rw [ddC_congr (logProfile_eventually_zero hrx hz C k)]
    change -(c / ((k : ℝ) + 1)) * B x ![v, complexJ d v] ≤
      ddC (fun _ => (0 : ℝ)) x ![v, complexJ d v]
    rw [ddC_const]
    change -(c / ((k : ℝ) + 1)) * B x ![v, complexJ d v] ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc hm.le)) (hB x hx v)
  · obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp
      (inter_mem (hΩ.mem_nhds hx) (hrx.eventually_ne hz))
    have hUΩ : U ⊆ Ω := fun _ hy => (hUsub hy).1
    have hUne : ∀ y ∈ U, weightedNorm f ψ y ≠ 0 := fun _ hy => (hUsub hy).2
    let ell := fun y => Real.log (weightedNorm f ψ y) - C
    have hell : ContDiffOn ℝ ∞ ell U := ((hr.mono hUΩ).log hUne).sub contDiffOn_const
    rw [ddC_congr (logProfile_eventually_comp hrx hz C k),
      MixedLogMass.ddC_scalar_comp_diagonal hU hell
        (Analysis.ConvexLogCutoff.cutoff_spec k).1 hxU]
    have he : ddC ell x = -ddC ψ x := by
      dsimp only [ell]
      rw [ddC_sub_const]
      exact ddC_log_weightedNorm hΩ hf hψ hx (by simpa using hz)
    rw [he, ContinuousAlternatingMap.neg_apply]
    have hd := (Analysis.ConvexLogCutoff.cutoff_spec k).2.2.2.2.1 (ell x)
    have hdd := (Analysis.ConvexLogCutoff.cutoff_spec k).2.2.2.2.2 (ell x)
    have hfirst := mul_le_mul_of_nonneg_left (hcurv x hx v) hd.1
    have hsecond := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg hc (hB x hx v))
    have hs := mul_nonneg hdd (add_nonneg
      (sq_nonneg (fderiv ℝ ell x v)) (sq_nonneg (fderiv ℝ ell x (complexJ d v))))
    have heq : (1 / ((k : ℝ) + 1)) * (c * B x ![v, complexJ d v]) =
        (c / ((k : ℝ) + 1)) * B x ![v, complexJ d v] := by ring
    rw [heq] at hsecond
    nlinarith

/-- Pairing the original semipositive form inequality with the original positive
weight gives the corresponding wedge-trace lower bound. -/
theorem weightedTrace_ddC_logProfile_lower {n : ℕ} {Ω : Set (Model (n + 1))}
    {f : Model (n + 1) → ℂ} {ψ : Model (n + 1) → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B : Model (n + 1) → RealForm (n + 1) 2)
    (hBJ : ∀ x ∈ Ω, (B x).compContinuousLinearMap (complexJ (n + 1)) = B x)
    (hB : ∀ x ∈ Ω, ∀ v, 0 ≤ B x ![v, complexJ (n + 1) v])
    {c : ℝ} (hc : 0 ≤ c)
    (hcurv : ∀ x ∈ Ω, ∀ v,
      ddC ψ x ![v, complexJ (n + 1) v] ≤ c * B x ![v, complexJ (n + 1) v])
    (T : Model (n + 1) → RealForm (n + 1) (2 * n))
    (hT : ∀ x ∈ Ω, PositiveWeight (T x)) (C : ℝ) (k : ℕ) :
    ∀ x ∈ Ω, -(c / ((k : ℝ) + 1)) * weightedTrace (T x) (B x) ≤
      weightedTrace (T x) (ddC (logProfile f ψ C k) x) := by
  intro x hx
  let a := c / ((k : ℝ) + 1)
  let A := ddC (logProfile f ψ C k) x
  have hAJ : A.compContinuousLinearMap (complexJ (n + 1)) = A :=
    MixedLocalMass.ddC_comp_complexJ
      ((contDiffOn_logProfile hΩ hf hψ C k).contDiffAt (hΩ.mem_nhds hx))
  have hJ : (A + a • B x).compContinuousLinearMap (complexJ (n + 1)) = A + a • B x := by
    ext v
    change A ((complexJ (n + 1)) ∘ v) + a * B x ((complexJ (n + 1)) ∘ v) =
      A v + a * B x v
    have ha := congrArg (fun D => D v) hAJ
    have hb := congrArg (fun D => D v) (hBJ x hx)
    change A ((complexJ (n + 1)) ∘ v) = A v at ha
    change B x ((complexJ (n + 1)) ∘ v) = B x v at hb
    rw [ha, hb]
  have hpos : ∀ v, 0 ≤ (A + a • B x) ![v, complexJ (n + 1) v] := by
    intro v
    change 0 ≤ A ![v, complexJ (n + 1) v] + a * B x ![v, complexJ (n + 1) v]
    have hh := ddC_logProfile_lower hΩ hf hψ B hB hc hcurv C k x hx v
    dsimp only [A, a]
    linarith
  have hh := (hT x hx).2 (A + a • B x) hJ hpos
  rw [weightedTrace_add, weightedTrace_smul] at hh
  change -a * weightedTrace (T x) (B x) ≤ weightedTrace (T x) A
  linarith

end DifferentialGeometry.ComplexDifferential.ConvexCutoffCurvature
