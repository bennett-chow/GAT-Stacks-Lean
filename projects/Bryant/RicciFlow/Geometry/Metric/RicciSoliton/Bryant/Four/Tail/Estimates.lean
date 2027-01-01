/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.RadialModel

/-! # Tail bounds for a four-dimensional Bryant profile

Write `V = -F′` in the classical potential convention. Two scalar quantities
satisfy damped equations in physical distance. For `h = b b′` one has
`h′ = 2 - b′² - V h`. Once this controls `b²` and `b′`, the equation
`Q′ = -(V - b′/b) Q + V h²` for `Q = -b³ b″` bounds the second derivative.
These barriers give the estimates of Chow et al., *The Ricci Flow: Techniques
and Applications*, Part I, Chapter 1, §4, directly from the radial equations.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantFour

/-- A constant upper barrier for a scalar differential equation on a ray. -/
private theorem upper_barrier {u d : ℝ → ℝ} {T B : ℝ}
    (hd : ∀ x ≥ T, HasDerivAt u (d x) x) (hT : u T ≤ B)
    (hbound : ∀ x ≥ T, u x = B → d x < 0) {r : ℝ} (hr : T ≤ r) : u r ≤ B := by
  exact image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := r)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) hT
    (fun x => hasDerivAt_const x B) (fun x hx => hbound x hx.1) ⟨hr, le_rfl⟩

private theorem product_bounds {h V v : ℝ → ℝ} {a B : ℝ}
    (hinit : 0 < h 1) (ha : 0 < a) (hB : 0 < B)
    (hV : ∀ r ≥ 1, a ≤ V r ∧ V r ≤ B)
    (hv : ∀ r ≥ 1, 0 < v r ∧ v r ≤ 1)
    (hd : ∀ r ≥ 1, HasDerivAt h (2 - v r ^ 2 - V r * h r) r) :
    ∃ m > 0, ∃ M > 0, ∀ r ≥ 1, m ≤ h r ∧ h r ≤ M := by
  let m := min (h 1) (1 / (2 * B))
  let M := max (h 1) (3 / a)
  have hm : 0 < m := lt_min hinit (by positivity)
  have hM : 0 < M := hinit.trans_le (le_max_left ..)
  refine ⟨m, hm, M, hM, fun r hr => ⟨?_, ?_⟩⟩
  · have hneg : -h r ≤ -m := by
      apply upper_barrier (u := fun x => -h x) (T := 1)
        (fun x hx => (hd x hx).neg) (neg_le_neg (min_le_left ..)) _ hr
      intro x hx heq
      have he : h x = m := neg_inj.mp heq
      have hBm : m * (2 * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
      have hVm := mul_le_mul_of_nonneg_right (hV x hx).2 hm.le
      have hv₂ := (sq_le_sq₀ (hv x hx).1.le zero_le_one).mpr (hv x hx).2
      rw [he]
      linarith
    linarith
  · apply upper_barrier hd (le_max_left ..) _ hr
    intro x hx heq
    have hMa : 3 ≤ M * a := (div_le_iff₀ ha).mp (le_max_right ..)
    have hVM := mul_le_mul_of_nonneg_right (hV x hx).1 hM.le
    rw [heq]
    linarith [sq_nonneg (v x)]

private theorem square_bounds {b h : ℝ → ℝ} {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hh : ∀ r ≥ 1, m ≤ h r ∧ h r ≤ M)
    (hd : ∀ r ≥ 1, HasDerivAt (fun x => b x ^ 2) (2 * h r) r) :
    ∀ r ≥ 2, m * r ≤ b r ^ 2 ∧ b r ^ 2 ≤ (b 1 ^ 2 + 2 * M) * r := by
  let u := fun x => b x ^ 2
  have hc : ContinuousOn u (Ici 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ u (interior (Ici 1)) := fun x hx =>
    (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro r hr
  have h1 : 1 ≤ r := by linarith
  have hlow := (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv hc hf
    (C := 2 * m) (fun x hx => by
      rw [(hd x (interior_subset hx)).deriv]
      linarith [(hh x (interior_subset hx)).1]) 1 (by simp) r h1 h1
  have hupp := (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le hc hf
    (C := 2 * M) (fun x hx => by
      rw [(hd x (interior_subset hx)).deriv]
      linarith [(hh x (interior_subset hx)).2]) 1 (by simp) r h1 h1
  dsimp [u] at hlow hupp
  constructor
  · nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hr), sq_nonneg (b 1)]
  · nlinarith [mul_nonneg (sq_nonneg (b 1)) (sub_nonneg.mpr h1)]

/-- The rescaled radial curvature `Q = -b³ b″` solves a damped scalar equation. -/
private theorem hasDerivAt_scaled_curvature {b v V : ℝ → ℝ} {r w : ℝ}
    (hb : HasDerivAt b (v r) r) (hv : HasDerivAt v w r)
    (hV : HasDerivAt V (-3 * w / b r) r) (hn : b r ≠ 0)
    (ht : V r * (b r * v r) - 2 + 2 * v r ^ 2 = -b r * w) :
    let h := fun s => b s * v s
    let Q := fun s => b s ^ 2 * (V s * h s - 2 + 2 * v s ^ 2)
    HasDerivAt Q (-(V r - v r / b r) * Q r + V r * h r ^ 2) r := by
  dsimp only
  convert (hb.pow 2).mul (((hV.mul (hb.mul hv)).sub_const 2).add ((hv.pow 2).const_mul 2)) using 1
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

private theorem curvature_bound {b v V Q : ℝ → ℝ} {a B m M : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ r ≥ 2, 0 < b r) (hv : ∀ r ≥ 2, 0 < v r)
    (hV : ∀ r ≥ 2, a ≤ V r ∧ V r ≤ B)
    (hh : ∀ r ≥ 2, b r * v r ≤ M)
    (hb₂ : ∀ r ≥ 2, m * r ≤ b r ^ 2)
    (hd : ∀ r ≥ 2, HasDerivAt Q
      (-(V r - v r / b r) * Q r + V r * (b r * v r) ^ 2) r) :
    ∃ K > 0, ∀ᶠ r in atTop, Q r ≤ K := by
  let T := max 2 (2 * M / (a * m))
  have hT : 2 ≤ T := le_max_left ..
  have hdamp {r : ℝ} (hr : T ≤ r) : a / 2 ≤ V r - v r / b r := by
    have h2 := hT.trans hr
    have hr' : 2 * M ≤ r * (a * m) :=
      (div_le_iff₀ (mul_pos ha hm)).mp ((le_max_right ..).trans hr)
    have haux := mul_le_mul_of_nonneg_left (hb₂ r h2) ha.le
    have hmul : b r * v r ≤ (a / 2 * b r) * b r := by nlinarith only [haux, hr', hh r h2]
    have hv' : v r ≤ a / 2 * b r := by
      apply (mul_le_mul_iff_left₀ (hb r h2)).mp
      simpa [mul_comm] using hmul
    linarith [(div_le_iff₀ (hb r h2)).mpr hv', (hV r h2).1]
  let K := max (Q T) ((B * M ^ 2 + 1) / (a / 2))
  have hK : 0 < K := lt_of_lt_of_le (div_pos (by positivity) (half_pos ha)) (le_max_right ..)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop T] with r hr
  apply upper_barrier (fun x hx => hd x (hT.trans hx)) (le_max_left ..) _ hr
  intro x hx heq
  have h2 := hT.trans hx
  have hK' : B * M ^ 2 + 1 ≤ K * (a / 2) := (div_le_iff₀ (half_pos ha)).mp (le_max_right ..)
  have hupper := mul_le_mul (hV x h2).2
    ((sq_le_sq₀ (mul_pos (hb x h2) (hv x h2)).le hM.le).mpr (hh x h2))
    (sq_nonneg _) hB.le
  have hlower := mul_le_mul_of_nonneg_right (hdamp hx) hK.le
  change Q x = K at heq
  rw [heq]
  linarith only [hlower, hupper, hK']

private theorem radialBounds_of_weighted_bounds {b : ℝ → ℝ} {m M D K : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (hb : ∀ᶠ r in atTop, 0 < b r ∧ m * r ≤ b r ^ 2 ∧ b r ^ 2 ≤ D * r)
    (hv : ∀ᶠ r in atTop, b r * |deriv b r| ≤ M)
    (hw : ∀ᶠ r in atTop, b r ^ 3 * |deriv (deriv b) r| ≤ K) :
    BryantBlueprint.RadialBounds b := by
  let c := √m
  have hc : 0 < c := Real.sqrt_pos.mpr hm
  let C := max (√D) (max (M / c) (K / c ^ 3))
  have h₀ : √D ≤ C := le_max_left ..
  have h₁ : M / c ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₂ : K / c ^ 3 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨c, hc, C, (Real.sqrt_pos.mpr hD).trans_le h₀, ?_⟩
  filter_upwards [hb, hv, hw, eventually_gt_atTop (0 : ℝ)] with r h₃ h₄ h₅ hr
  have hs := Real.sqrt_pos.mpr hr
  have hlo : c * √r ≤ b r := by
    simpa only [c, Real.sqrt_mul hm.le, Real.sqrt_sq h₃.1.le] using Real.sqrt_le_sqrt h₃.2.1
  have hhi : b r ≤ √D * √r := by
    simpa only [Real.sqrt_mul hD.le, Real.sqrt_sq h₃.1.le] using Real.sqrt_le_sqrt h₃.2.2
  refine ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right h₀ hs.le), ?_, ?_⟩
  · apply (le_div_iff₀ hs).2
    apply le_trans _ h₁
    apply (le_div_iff₀ hc).2
    calc
      |deriv b r| * √r * c = (c * √r) * |deriv b r| := by ring
      _ ≤ b r * |deriv b r| := mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
      _ ≤ M := h₄
  · apply (le_div_iff₀ (mul_pos hr hs)).2
    apply le_trans _ h₂
    apply (le_div_iff₀ (pow_pos hc 3)).2
    calc
      |deriv (deriv b) r| * (r * √r) * c ^ 3 = (c * √r) ^ 3 * |deriv (deriv b) r| := by
        linear_combination -(√r * c ^ 3 * |deriv (deriv b) r|) * Real.sq_sqrt hr.le
      _ ≤ b r ^ 3 * |deriv (deriv b) r| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hc hs).le hlo 3) (abs_nonneg _)
      _ ≤ K := h₅

/-- Positive curvature and the steady equations imply the quantitative Bryant
tail estimates. The Hamilton energy is arbitrary and the potential uses
`Ric + Hess F = 0`. -/
theorem radialBounds_of_steady {b F : ℝ → ℝ} {H : ℝ}
    (hb : ContDiff ℝ ∞ b) (hF : ContDiff ℝ ∞ F)
    (hb₁ : deriv b 0 = 1) (hF₀ : deriv F 0 = 0)
    (hpos : ∀ r > 0, 0 < b r) (hslope : ∀ r > 0, 0 < deriv b r)
    (hconc : ∀ r > 0, deriv (deriv b) r < 0)
    (hrad : ∀ r > 0, deriv (deriv F) r = 3 * deriv (deriv b) r / b r)
    (htan : ∀ r > 0, deriv F r * b r * deriv b r =
      b r * deriv (deriv b) r - 2 * (1 - deriv b r ^ 2))
    (hham : ∀ r > 0, H - deriv F r ^ 2 =
      -(deriv (deriv F) r + 3 * deriv F r * deriv b r / b r)) :
    BryantBlueprint.RadialBounds b := by
  let v := deriv b
  let w := deriv v
  let V := fun r => -deriv F r
  let h := fun r => b r * v r
  let Q := fun r => b r ^ 2 * (V r * h r - 2 + 2 * v r ^ 2)
  have db (r : ℝ) : HasDerivAt b (v r) r := (hb.differentiable (by simp) r).hasDerivAt
  have dv (r : ℝ) : HasDerivAt v (w r) r :=
    ((hb.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  have dV (r : ℝ) (hr : 0 < r) : HasDerivAt V (-3 * w r / b r) r := by
    convert (((hF.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt.neg) using 1
    rw [hrad r hr]
    ring
  have haV : StrictMonoOn V (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (hF.deriv' (n := ∞)).continuous.neg.continuousOn
    intro x hx
    have hx' : 0 < x := by simpa using hx
    change 0 < deriv V x
    rw [(dV x hx').deriv]
    exact div_pos (mul_pos_of_neg_of_neg (by norm_num) (hconc x hx')) (hpos x hx')
  have hvanti : StrictAntiOn v (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0)
    (hb.deriv' (n := ∞)).continuous.continuousOn fun r hr => hconc r (by simpa using hr)
  have hv1 (r : ℝ) (hr : 0 < r) : v r ≤ 1 := by
    simpa only [v, hb₁] using (hvanti (show (0 : ℝ) ∈ Ici 0 by simp) hr.le hr).le
  have hVpos (r : ℝ) (hr : 0 < r) : 0 < V r := by
    simpa only [V, hF₀, neg_zero] using haV (show (0 : ℝ) ∈ Ici 0 by simp) hr.le hr
  have hVup (r : ℝ) (hr : 0 < r) : V r ≤ √H := by
    have hsec : deriv (deriv F) r < 0 := hrad r hr ▸
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (hconc r hr)) (hpos r hr)
    have hneg : deriv F r < 0 := neg_pos.mp (hVpos r hr)
    have htrace := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 3) hneg) (hslope r hr)) (hpos r hr)
    apply Real.le_sqrt_of_sq_le
    dsimp [V]
    linarith only [hham r hr, hsec, htrace]
  have hVbounds (r : ℝ) (hr : 1 ≤ r) : V 1 ≤ V r ∧ V r ≤ √H :=
    ⟨haV.monotoneOn (show (1 : ℝ) ∈ Ici 0 by norm_num) (zero_le_one.trans hr) hr,
      hVup r (zero_lt_one.trans_le hr)⟩
  have htan' (r : ℝ) (hr : 0 < r) : V r * (b r * v r) - 2 + 2 * v r ^ 2 = -b r * w r := by
    dsimp [V, v, w]
    linarith only [htan r hr]
  have dh (r : ℝ) (hr : 1 ≤ r) : HasDerivAt h (2 - v r ^ 2 - V r * h r) r := by
    convert (db r).mul (dv r) using 1
    dsimp only [h]
    linarith only [htan' r (zero_lt_one.trans_le hr)]
  have hB : 0 < √H := (hVpos 1 zero_lt_one).trans_le (hVup 1 zero_lt_one)
  obtain ⟨m, hm, M, hM, hh⟩ := product_bounds (h := h) (v := v) (V := V)
    (mul_pos (hpos 1 one_pos) (hslope 1 one_pos))
    (hVpos 1 one_pos) hB hVbounds (fun r hr =>
      ⟨hslope r (zero_lt_one.trans_le hr), hv1 r (zero_lt_one.trans_le hr)⟩) dh
  have db₂ (r : ℝ) (_ : 1 ≤ r) : HasDerivAt (fun x => b x ^ 2) (2 * h r) r := by
    convert (db r).pow 2 using 1
    dsimp [h]
    ring
  have hb₂ := square_bounds (b := b) hm hM hh db₂
  have dQ (r : ℝ) (hr : 2 ≤ r) := hasDerivAt_scaled_curvature (db r) (dv r)
    (dV r (by linarith)) (hpos r (by linarith)).ne' (htan' r (by linarith))
  obtain ⟨K, _, hQ⟩ := curvature_bound (Q := Q) (hVpos 1 one_pos) hB hm hM
    (fun r hr => hpos r (by linarith)) (fun r hr => hslope r (by linarith))
    (fun r hr => hVbounds r (by linarith)) (fun r hr => (hh r (by linarith)).2)
    (fun r hr => (hb₂ r hr).1) dQ
  apply radialBounds_of_weighted_bounds (M := M) (K := K) hm (D := b 1 ^ 2 + 2 * M) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    exact ⟨hpos r (by linarith), hb₂ r hr⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [abs_of_pos (hslope r (by linarith))]
    exact (hh r hr).2
  · filter_upwards [hQ, eventually_gt_atTop (0 : ℝ)] with r hqr hr
    rw [abs_of_neg (hconc r hr)]
    dsimp only [Q, h] at hqr
    rw [htan' r hr] at hqr
    change b r ^ 3 * -w r ≤ K
    linarith only [hqr]

end BryantFour
