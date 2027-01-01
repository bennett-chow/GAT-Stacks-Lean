/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts
import RicciFlow.Analysis.ODE.ScalarStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Tail estimates for scalar phase tracking

Uniformly damped first-order equations preserve exponential decay of the forcing,
and a phase with exponentially small derivative converges with an exponential tail.
-/

noncomputable section
open Set Filter Topology

namespace BryantBlueprint

private theorem exp_neg_mul_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun s : ℝ => Real.exp (-b * s)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul, id_eq] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id (α := ℝ)).const_mul_atTop hb)

/-- Exponential decay implies convergence to zero. -/
theorem ExpSmall.tendsto_zero {u : ℝ → ℝ} (h : ExpSmall u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨C, _, b, hb, h⟩ := h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun s => C * Real.exp (-b * s))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · simpa only [Real.norm_eq_abs] using h
  · simpa only [mul_zero] using (exp_neg_mul_tendsto hb).const_mul C

/-- A bounded factor may be absorbed in an exponential estimate. -/
theorem ExpSmall.of_eventually_abs_le_mul {u v : ℝ → ℝ} (hu : ExpSmall u) {K : ℝ}
    (hK : 0 < K) (h : ∀ᶠ s in atTop, |v s| ≤ K * |u s|) : ExpSmall v := by
  obtain ⟨C, hC, b, hb, hbound⟩ := hu
  refine ⟨K * C, mul_pos hK hC, b, hb, ?_⟩
  filter_upwards [h, hbound] with s hv hu
  exact hv.trans ((mul_le_mul_of_nonneg_left hu hK.le).trans_eq (mul_assoc _ _ _).symm)

/-- Any fixed nonnegative integral power of the tail variable can be absorbed by decreasing
the exponential rate. -/
theorem ExpSmall.pow_mul {u : ℝ → ℝ} (hu : ExpSmall u) (n : ℕ) :
    ExpSmall (fun s => s ^ n * u s) := by
  obtain ⟨C, hC, b, hb, h⟩ := hu
  let r := b / 2
  have hr : 0 < r := half_pos hb
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    ((tendsto_id (α := ℝ)).const_mul_atTop hr)
  have hsmall : ∀ᶠ s : ℝ in atTop, (r*s)^n * Real.exp (-(r*s)) ≤ 1 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hs => hs.le
  refine ⟨C / r^n, div_pos hC (pow_pos hr _), r, hr, ?_⟩
  filter_upwards [h, hsmall, eventually_ge_atTop (0 : ℝ)] with s hs he hpos
  rw [mul_pow] at he
  have he' : s^n * Real.exp (-r*s) ≤ 1 / r^n := by
    rw [le_div_iff₀ (pow_pos hr _)]
    rw [neg_mul]
    linarith only [he]
  have hsplit : Real.exp (-b * s) = Real.exp (-r*s) * Real.exp (-r*s) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [r]
    ring
  rw [abs_mul, abs_of_nonneg (pow_nonneg hpos _)]
  calc
    s^n * |u s| ≤ s^n * (C * Real.exp (-b * s)) := by gcongr
    _ = (C * (s^n * Real.exp (-r*s))) * Real.exp (-r*s) := by rw [hsplit]; ring
    _ ≤ (C * (1/r^n)) * Real.exp (-r*s) := by gcongr
    _ = _ := by ring

/-- Eventual damping bounded below by a positive number converts an exponentially small
forcing into an exponentially small solution. -/
theorem expSmall_of_damping {u a e : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ᶠ s in atTop, α ≤ a s)
    (hd : ∀ᶠ s in atTop, HasDerivAt u (-a s * u s + e s) s)
    (he : ExpSmall e) : ExpSmall u := by
  obtain ⟨C, hC, b, hb, he⟩ := he
  let r := min α b / 2
  have hr : 0 < r := half_pos (lt_min hα hb)
  have hra : r < α := (half_lt_self (lt_min hα hb)).trans_le (min_le_left _ _)
  have hrb : r < b := (half_lt_self (lt_min hα hb)).trans_le (min_le_right _ _)
  let U := fun s : ℝ => Real.exp (r*s) * u s
  let E := fun s : ℝ => Real.exp (r*s) * e s
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [he] with s hs
      change |Real.exp (r*s) * e s| ≤ C * Real.exp (-(b-r)*s)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (r*s) * (C * Real.exp (-b * s)) := by gcongr
        _ = C * Real.exp (-(b-r)*s) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    · simpa only [mul_zero] using (exp_neg_mul_tendsto (sub_pos.mpr hrb)).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ha.and hd)
  have hU : Tendsto U atTop (𝓝 0) :=
    ODEComparison.tendsto_zero_of_uniform_damping (T := T) (sub_pos.mpr hra)
      (a := fun s => a s - r) (b := E)
      (fun s hs => by
        have h := (((hasDerivAt_id s).const_mul r).exp).mul (hT s hs).2
        convert h using 1
        · rfl
        · dsimp [U, E, id]
          ring)
      (fun s hs => sub_le_sub_right (hT s hs).1 _) hE
  have hsmall := hU.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
  refine ⟨1, zero_lt_one, r, hr, ?_⟩
  filter_upwards [hsmall] with s hs
  change |Real.exp (r*s) * u s| < 1 at hs
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hs
  rw [one_mul, neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hs.le

private theorem upper_change {q v : ℝ → ℝ} {C b T : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hd : ∀ s ≥ T, HasDerivAt q (v s) s) (hv : ∀ s ≥ T, v s ≤ C * Real.exp (-b * s))
    {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
    q t - q s ≤ (C / b) * Real.exp (-b * s) := by
  let A := fun x : ℝ => q x + (C / b) * Real.exp (-b * x)
  have hA (x : ℝ) (hx : T ≤ x) : HasDerivAt A (v x - C * Real.exp (-b * x)) x := by
    have h := (hd x hx).add ((((hasDerivAt_id x).const_mul (-b)).exp).const_mul (C / b))
    convert h using 1
    · dsimp [A]; rfl
    · dsimp
      field_simp
      ring
  have hanti : AntitoneOn A (Ici T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (hA x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hA x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (hv x (interior_subset hx)))
  have hz := hanti hs (hs.trans hst) hst
  dsimp [A] at hz
  linarith [mul_pos (div_pos hC hb) (Real.exp_pos (-b * t))]

/-- A real function with exponentially small derivative has a finite limit with an
exponentially small tail. Only differentiability on some tail is needed. -/
theorem exists_limit_expSmall_of_derivative {q v : ℝ → ℝ}
    (hd : ∀ᶠ s in atTop, HasDerivAt q (v s) s) (hv : ExpSmall v) :
    ∃ c : ℝ, Tendsto q atTop (𝓝 c) ∧ ExpSmall (fun s => q s - c) := by
  obtain ⟨C, hC, b, hb, hv⟩ := hv
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hd.and hv)
  have hbound {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
      |q t - q s| ≤ (C/b) * Real.exp (-b * s) := by
    apply abs_le.mpr
    constructor
    · have h := upper_change hb hC (fun s hs => ((hT s hs).1).neg)
          (fun s hs => (neg_le_abs (v s)).trans (hT s hs).2) hs hst
      dsimp at h
      linarith
    · exact upper_change hb hC (fun s hs => (hT s hs).1)
          (fun s hs => (le_abs_self (v s)).trans (hT s hs).2) hs hst
  have hcau : CauchySeq q := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hlim : Tendsto (fun s : ℝ => (C/b) * Real.exp (-b * s)) atTop (𝓝 0) := by
      simpa using (exp_neg_mul_tendsto hb).const_mul (C/b)
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T S, fun s hs => ?_⟩
    rw [Real.dist_eq]
    exact (hbound (le_max_left _ _) hs).trans_lt (hS _ (le_max_right _ _))
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨c, hc, C/b, div_pos hC hb, b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop T] with s hs
  rw [abs_sub_comm]
  apply le_of_tendsto ((hc.sub_const (q s)).abs)
  filter_upwards [eventually_ge_atTop s] with t ht using hbound hs ht

end BryantBlueprint
