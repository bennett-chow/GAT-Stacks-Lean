module

public import GenericTypeI.Section08.CubicTaylor

/-!
# Section 8: unconditional ODE and bootstrap core of the proper dichotomy

This module collects the unconditional ODE, Riccati and bootstrap analysis behind
`thm:proper-dichotomy` (manuscript lines 4291--4645) together with the four
metric/slice lemmas used by the non-circular reductions of
`prop:sharp-instant-gradient` and `prop:integrated-slow-defect`:
`sec08_instant_gradient_of_projection_bound`, `sec08_sharp_instant_gradient_ode`,
`sec08_slowDefectIntegrand_expand` and `sec08_integrated_slow_defect_of_variation`.
It does not depend on the cubic-Taylor material of `lem:cubic-taylor`.

The main results are `sec08_riccati_fast_rate`, `sec08_riccati_slow_rate`,
`sec08_fast_entropy_bootstrap` and `sec08_slow_entropy_bootstrap`; the fast and
slow branch conclusions they feed are assembled in
`GenericTypeI.Section08.CubicTaylorClose`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Gaussian
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

/-! ## Unconditional Riccati / ODE cores of `thm:proper-dichotomy` -/

/-- The exact slow branch `u(s) = 1/(4s)` solves the Riccati equation `u' = -4u²` of
manuscript line 4425. -/
theorem sec08_slowBranch_hasDerivAt (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => 1 / (4 * s)) (-4 * (1 / (4 * s)) ^ 2) s := by
  have hlin : HasDerivAt (fun s : ℝ => 4 * s) 4 s := by
    simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
  have hpos : (4 : ℝ) * s ≠ 0 := by positivity
  have hinv : HasDerivAt (fun s : ℝ => (4 * s)⁻¹) (-4 / (4 * s) ^ 2) s := by
    convert hlin.inv hpos using 1
  have hderiv : (-4 : ℝ) * (1 / (4 * s)) ^ 2 = -4 / (4 * s) ^ 2 := by
    rw [one_div, div_eq_mul_inv, mul_pow, inv_pow]
    ring
  rw [hderiv]
  convert hinv using 1
  ext t
  rw [one_div]

/-- The slow branch tends to zero. -/
theorem sec08_slowBranch_tendsto :
    Tendsto (fun s : ℝ => 1 / (4 * s)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => (1 / 4 : ℝ) * s⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1 / 4 : ℝ)
  convert h using 1
  · funext s
    rw [one_div, mul_inv]
    ring

/-- Every shifted slow branch `u(s) = 1/(4(s-c))`, `s > c`, solves `u' = -4u²`. -/
theorem sec08_shiftedBranch_hasDerivAt (c : ℝ) {s : ℝ} (hs : c < s) :
    HasDerivAt (fun s : ℝ => 1 / (4 * (s - c))) (-4 * (1 / (4 * (s - c))) ^ 2) s := by
  have hlin : HasDerivAt (fun s : ℝ => 4 * (s - c)) 4 s := by
    simpa using ((hasDerivAt_id s).sub_const c).const_mul (4 : ℝ)
  have hpos : (4 : ℝ) * (s - c) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun s : ℝ => (4 * (s - c))⁻¹) (-4 / (4 * (s - c)) ^ 2) s := by
    convert hlin.inv hpos using 1
  have hderiv : (-4 : ℝ) * (1 / (4 * (s - c))) ^ 2 = -4 / (4 * (s - c)) ^ 2 := by
    rw [one_div, div_eq_mul_inv, mul_pow, inv_pow]
    ring
  rw [hderiv]
  convert hinv using 1
  ext t
  rw [one_div]

/-- The neutral fixed point `u ≡ 0` solves `u' = -4u²`. -/
theorem sec08_neutral_hasDerivAt (s : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-4 * ((0 : ℝ)) ^ 2) s := by
  simpa using hasDerivAt_const (x := s) (c := (0 : ℝ))

/-- The exponential `c e^{-λs}` solves the linearized (fast-branch) equation
`w' = -λ w`. -/
theorem sec08_exponential_hasDerivAt (lam c s : ℝ) :
    HasDerivAt (fun s : ℝ => c * Real.exp (-lam * s))
      (-lam * (c * Real.exp (-lam * s))) s := by
  have h : HasDerivAt (fun s : ℝ => -lam * s) (-lam) s := by
    simpa using (hasDerivAt_id s).const_mul (-lam)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
      (Real.exp (-lam * s) * (-lam)) s := (Real.hasDerivAt_exp _).comp s h
  have := hexp.const_mul c
  convert this using 1
  ring

/-- Positive fast-branch exponentials decay to zero. -/
theorem sec08_exponential_decay_tendsto {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    Tendsto (fun s : ℝ => c * Real.exp (-lam * s)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => Real.exp (-lam * s)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ => -lam * s) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using h.const_mul c

/-- Negative fast-branch exponentials grow without bound (positive coefficient). -/
theorem sec08_exponential_growth_tendsto {lam : ℝ} (hlam : lam < 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => c * Real.exp (-lam * s)) atTop atTop := by
  have h : Tendsto (fun s : ℝ => Real.exp (-lam * s)) atTop atTop := by
    have hlin : Tendsto (fun s : ℝ => -lam * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith : 0 < -lam) tendsto_id
    exact Real.tendsto_exp_atTop.comp hlin
  exact Filter.Tendsto.const_mul_atTop hc h


lemma sec08_tendsto_zero_of_deriv_le {V b : ℝ → ℝ} {s0 C δ : ℝ}
    (hs0 : 0 < s0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hV0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ V s)
    (hderiv : ∀ s : ℝ, s0 ≤ s → HasDerivAt V (deriv V s) s)
    (hineq : ∀ s : ℝ, s0 ≤ s → deriv V s ≤ -V s / s + b s)
    (hb : ∀ s : ℝ, s0 ≤ s → s * b s ≤ C * Real.rpow s (-δ)) :
    Tendsto V atTop (𝓝 0) := by
  let z : ℝ → ℝ := fun s => s * V s
  have hzderiv : ∀ s : ℝ, s0 ≤ s → HasDerivAt z (V s + s * deriv V s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
    have h := h1.mul (hderiv s hs)
    convert h using 1
    ring
  have hzineq : ∀ s : ℝ, s0 ≤ s → deriv z s ≤ C * Real.rpow s (-δ) := by
    intro s hs
    rw [(hzderiv s hs).deriv]
    have hsnonneg : 0 ≤ s := le_trans (le_of_lt hs0) hs
    have h := hineq s hs
    have hmul : s * deriv V s ≤ s * (-V s / s + b s) :=
      mul_le_mul_of_nonneg_left h hsnonneg
    have hsb := hb s hs
    have hsne : s ≠ 0 := by linarith
    calc V s + s * deriv V s ≤ V s + s * (-V s / s + b s) := by linarith
      _ = s * b s := by field_simp [hsne]; ring
      _ ≤ C * Real.rpow s (-δ) := hsb
  let w : ℝ → ℝ := fun s => C / (1 - δ) * Real.rpow s (1 - δ) - z s
  have hwderiv : ∀ s : ℝ, s0 < s → HasDerivAt w (C * Real.rpow s (-δ) - deriv z s) s := by
    intro s hs
    have hspos : s ≠ 0 := by linarith
    have hrpow : HasDerivAt (fun t : ℝ => Real.rpow t (1 - δ))
        ((1 - δ) * Real.rpow s (1 - δ - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hspos)
    have hconst : HasDerivAt (fun t : ℝ => C / (1 - δ) * Real.rpow t (1 - δ))
        (C / (1 - δ) * ((1 - δ) * Real.rpow s (1 - δ - 1))) s :=
      hrpow.const_mul _
    have hz : HasDerivAt z (deriv z s) s := by
      rw [(hzderiv s (le_of_lt hs)).deriv]
      exact hzderiv s (le_of_lt hs)
    have h := hconst.sub hz
    convert h using 1
    have hpow : Real.rpow s (1 - δ - 1) = Real.rpow s (-δ) := by
      congr 1
      ring
    rw [hpow]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 - δ)]
  have hwmono : MonotoneOn w (Set.Ici s0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s0)
    · apply ContinuousOn.sub
      · exact continuousOn_const.mul
          (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - δ)).continuousOn
      · exact continuousOn_id.mul
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    · intro x hx
      have hx' : s0 < x := by simpa [interior_Ici] using hx
      exact (hwderiv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : s0 < x := by simpa [interior_Ici] using hx
      rw [(hwderiv x hx').deriv]
      have hxge : s0 ≤ x := le_of_lt hx'
      have h := hzineq x hxge
      linarith
  have hbound : ∀ s : ℝ, s0 ≤ s → z s ≤ z s0 + C / (1 - δ) *
      (Real.rpow s (1 - δ) - Real.rpow s0 (1 - δ)) := by
    intro s hs
    have hmono := hwmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hw0 : w s0 = C / (1 - δ) * Real.rpow s0 (1 - δ) - z s0 := rfl
    have hws : w s = C / (1 - δ) * Real.rpow s (1 - δ) - z s := rfl
    rw [hw0, hws] at hmono
    linarith
  have hVbound : ∀ s : ℝ, s0 ≤ s → V s ≤ z s0 / s + C / (1 - δ) *
      (Real.rpow s (1 - δ) / s - Real.rpow s0 (1 - δ) / s) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hs0 hs
    have hsne : s ≠ 0 := ne_of_gt hspos
    have h := hbound s hs
    have hz : z s = s * V s := rfl
    rw [hz] at h
    have hle : V s ≤ (z s0 + C / (1 - δ) *
        (Real.rpow s (1 - δ) - Real.rpow s0 (1 - δ))) / s := by
      rw [le_div_iff₀ hspos]
      linarith
    calc V s ≤ (z s0 + C / (1 - δ) *
          (Real.rpow s (1 - δ) - Real.rpow s0 (1 - δ))) / s := hle
      _ = z s0 / s + C / (1 - δ) *
          (Real.rpow s (1 - δ) / s - Real.rpow s0 (1 - δ) / s) := by
        field_simp [hsne]
  have ht1 : Tendsto (fun s : ℝ => z s0 / s) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := z s0)).div_atTop tendsto_id
  have ht2 : Tendsto (fun s : ℝ => C / (1 - δ) * Real.rpow s (1 - δ) / s)
      atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => Real.rpow s (-δ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hδ0
    have h' : Tendsto (fun s : ℝ => C / (1 - δ) * Real.rpow s (-δ)) atTop (𝓝 0) := by
      simpa using h.const_mul (C / (1 - δ))
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (max s0 1)] with s hs
    have hspos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hs)
    rw [mul_div_assoc]
    rw [show Real.rpow s (1 - δ) / s = Real.rpow s (-δ) by
      change s ^ (1 - δ) / s = s ^ (-δ)
      rw [div_eq_mul_inv]
      rw [show s⁻¹ = s ^ (-1 : ℝ) from (Real.rpow_neg_one s).symm]
      change s ^ (1 - δ) * s ^ (-1 : ℝ) = s ^ (-δ)
      rw [← Real.rpow_add hspos]
      congr 1
      ring]
  have ht3 : Tendsto (fun s : ℝ => C / (1 - δ) * Real.rpow s0 (1 - δ) / s)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds
      (x := C / (1 - δ) * Real.rpow s0 (1 - δ))).div_atTop tendsto_id
  have hupper : Tendsto (fun s : ℝ => z s0 / s + C / (1 - δ) *
      (Real.rpow s (1 - δ) / s - Real.rpow s0 (1 - δ) / s)) atTop (𝓝 0) := by
    convert (ht1.add (ht2.sub ht3)) using 1
    · funext s
      field_simp
    · norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop s0] with s hs
    exact hV0 s hs
  · filter_upwards [eventually_ge_atTop s0] with s hs
    exact hVbound s hs


set_option backward.isDefEq.respectTransparency true

/-! ## The isolated Riccati input of the dichotomy -/

/-- The Riccati input used at manuscript line 4425: `|u' + 4u²| ≤ C s^{-(2+γ)}` on a tail,
with `γ > 0`.  This is the derivative estimate supplied by `lem:moment-two-estimates`
(manuscript lines 4082--4290); its geometric derivation (collar chart, cutoff differentiation,
`L²` projection) is the missing geometric input, not a conclusion. -/
def Sec08MomentRiccatiInput (u : ℝ → ℝ) : Prop :=
  ∃ (s0 C γ : ℝ), 0 < s0 ∧ 0 < γ ∧ 0 ≤ C ∧ ∀ s : ℝ, s0 ≤ s →
    HasDerivAt u (deriv u s) s ∧
      |deriv u s + 4 * (u s) ^ 2| ≤ C * Real.rpow s (-(2 + γ))

/-- The exact slow branch satisfies the Riccati input with zero error. -/
theorem sec08MomentRiccatiInput_slowBranch :
    Sec08MomentRiccatiInput (fun s : ℝ => 1 / (4 * s)) := by
  refine ⟨1, 0, 1, by norm_num, by norm_num, le_rfl, ?_⟩
  intro s hs
  have hderiv := sec08_slowBranch_hasDerivAt s (by linarith : (0 : ℝ) < s)
  have hd : HasDerivAt (fun s : ℝ => 1 / (4 * s))
      (deriv (fun s : ℝ => 1 / (4 * s)) s) s := by
    rw [hderiv.deriv]
    exact hderiv
  refine ⟨hd, ?_⟩
  rw [hderiv.deriv]
  ring_nf
  simp

/-- On a nonvanishing solution of `u' = -4u²`, the reciprocal `1/u` has derivative `4`. -/
lemma sec08_reciprocal_hasDerivAt {u : ℝ → ℝ} {s0 : ℝ}
    (hu : ∀ s : ℝ, s0 ≤ s → HasDerivAt u (-4 * (u s) ^ 2) s)
    (hne : ∀ s : ℝ, s0 ≤ s → u s ≠ 0)
    {s : ℝ} (hs : s0 ≤ s) :
    HasDerivAt (fun s : ℝ => (u s)⁻¹) 4 s := by
  have h := (hu s hs).inv (hne s hs)
  convert h using 1
  field_simp [hne s hs]

/-- Every nonvanishing solution of the exact Riccati equation `u' = -4u²` on a tail is a
shifted slow branch `1/(4(s-c))` (manuscript line 4425). -/
lemma sec08_bernoulli_nonzero_solution {u : ℝ → ℝ} {s0 : ℝ}
    (hu : ∀ s : ℝ, s0 ≤ s → HasDerivAt u (-4 * (u s) ^ 2) s)
    (hne : ∀ s : ℝ, s0 ≤ s → u s ≠ 0) :
    ∃ c : ℝ, ∀ s : ℝ, s0 ≤ s → u s = 1 / (4 * (s - c)) := by
  let v : ℝ → ℝ := fun s => (u s)⁻¹
  let w : ℝ → ℝ := fun s => v s - 4 * s
  have hw_deriv : ∀ s : ℝ, s0 ≤ s → HasDerivAt w 0 s := by
    intro s hs
    have hv := sec08_reciprocal_hasDerivAt hu hne hs
    have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    have h := hv.sub h4
    convert h using 1
    ring
  have hdiff : DifferentiableOn ℝ w (Set.Ici s0) := fun s hs =>
    (hw_deriv s hs).differentiableAt.differentiableWithinAt
  have hzero : ∀ s ∈ Set.Ici s0, fderivWithin ℝ w (Set.Ici s0) s = 0 := by
    intro s hs
    apply ContinuousLinearMap.ext
    intro c
    rw [zero_apply]
    have hxu : UniqueDiffWithinAt ℝ (Set.Ici s0) s :=
      (uniqueDiffWithinAt_Ici s).mono (Set.Ici_subset_Ici.mpr hs)
    have hd : derivWithin w (Set.Ici s0) s = 0 :=
      (hw_deriv s hs).hasDerivWithinAt (s := Set.Ici s0) |>.derivWithin hxu
    calc (fderivWithin ℝ w (Set.Ici s0) s) c
        = (fderivWithin ℝ w (Set.Ici s0) s) (c • (1 : ℝ)) := by
          rw [smul_eq_mul, mul_one]
      _ = c * (fderivWithin ℝ w (Set.Ici s0) s) 1 := by
          rw [map_smul, smul_eq_mul]
      _ = c * derivWithin w (Set.Ici s0) s := by
          rw [fderivWithin_derivWithin]
      _ = 0 := by rw [hd, mul_zero]
  refine ⟨s0 - (u s0)⁻¹ / 4, ?_⟩
  intro s hs
  have hw_eq : w s = w s0 :=
    (convex_Ici s0).is_const_of_fderivWithin_eq_zero hdiff hzero
      (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr le_rfl)
  have hw_def : w s = (u s)⁻¹ - 4 * s := rfl
  have hw0 : w s0 = (u s0)⁻¹ - 4 * s0 := rfl
  rw [hw_def, hw0] at hw_eq
  have hu_ne : u s ≠ 0 := hne s hs
  have h : (u s)⁻¹ = 4 * (s - (s0 - (u s0)⁻¹ / 4)) := by
    linarith [hw_eq]
  rw [← inv_inv (u s), h, one_div]

/-- The positive branch: if `u(s0) > 0`, the shift satisfies `c < s0`, and `u` stays
positive and equals `1/(4(s-c))` (the slow branch). -/
theorem sec08_bernoulli_positive_slow {u : ℝ → ℝ} {s0 : ℝ}
    (hu : ∀ s : ℝ, s0 ≤ s → HasDerivAt u (-4 * (u s) ^ 2) s)
    (hne : ∀ s : ℝ, s0 ≤ s → u s ≠ 0)
    (hpos : 0 < u s0) :
    ∃ c : ℝ, c < s0 ∧ ∀ s : ℝ, s0 ≤ s → u s = 1 / (4 * (s - c)) ∧ 0 < u s := by
  obtain ⟨c, hc⟩ := sec08_bernoulli_nonzero_solution hu hne
  have h0 := hc s0 le_rfl
  have hden : 0 < 4 * (s0 - c) := by
    have hpos' : 0 < 1 / (4 * (s0 - c)) := by
      rw [← h0]
      exact hpos
    exact inv_pos.mp (by simpa [one_div] using hpos')
  refine ⟨c, by linarith, ?_⟩
  intro s hs
  have hval := hc s hs
  have hden' : 0 < 4 * (s - c) := by nlinarith
  exact ⟨hval, by rw [hval]; positivity⟩

/-- The local negative branch: on `[s0,c)` the explicit function `1/(4(s-c))` solves
`u' = -4u²`, is negative, and tends to `-∞` as `s → c⁻`.  This is the finite-time blow-up
branch; unlike a global negative solution, it is not vacuous. -/
theorem sec08_negative_branch_local (c s0 : ℝ) (_hs0c : s0 < c) :
    (∀ s : ℝ, s0 ≤ s → s < c →
      HasDerivAt (fun s : ℝ => 1 / (4 * (s - c)))
        (-4 * (1 / (4 * (s - c))) ^ 2) s) ∧
    (∀ s : ℝ, s0 ≤ s → s < c → 1 / (4 * (s - c)) < 0) ∧
    Tendsto (fun s : ℝ => 1 / (4 * (s - c))) (𝓝[<] c) atBot := by
  have hderiv : ∀ s : ℝ, s0 ≤ s → s < c →
      HasDerivAt (fun s : ℝ => 1 / (4 * (s - c)))
        (-4 * (1 / (4 * (s - c))) ^ 2) s := by
    intro s hs hsc
    have hlin : HasDerivAt (fun s : ℝ => 4 * (s - c)) 4 s := by
      simpa using ((hasDerivAt_id s).sub_const c).const_mul (4 : ℝ)
    have hne : 4 * (s - c) ≠ 0 := by nlinarith
    have hinv : HasDerivAt (fun s : ℝ => (4 * (s - c))⁻¹)
        (-4 / (4 * (s - c)) ^ 2) s := by
      convert hlin.inv hne using 1
    have hderiv : (-4 : ℝ) * (1 / (4 * (s - c))) ^ 2 =
        -4 / (4 * (s - c)) ^ 2 := by
      rw [one_div, div_eq_mul_inv, mul_pow, inv_pow]
      ring
    rw [hderiv]
    convert hinv using 1
    ext t
    rw [one_div]
  have hneg : ∀ s : ℝ, s0 ≤ s → s < c → 1 / (4 * (s - c)) < 0 := by
    intro s hs hsc
    exact div_neg_of_pos_of_neg (by norm_num) (by nlinarith)
  have hlin_tend : Tendsto (fun s : ℝ => 4 * (s - c)) (𝓝[<] c) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[<] c) (𝓝 c) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hc : Tendsto (fun _ : ℝ => c) (𝓝[<] c) (𝓝 c) := tendsto_const_nhds
      have h : Tendsto (fun s : ℝ => s - c) (𝓝[<] c) (𝓝 0) := by
        simpa using hid.sub hc
      simpa using h.const_mul (4 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsc : s < c := hs
      change 4 * (s - c) < 0
      nlinarith
  have hinv_tend : Tendsto (fun s : ℝ => (4 * (s - c))⁻¹) (𝓝[<] c) atBot :=
    tendsto_inv_nhdsLT_zero.comp hlin_tend
  constructor
  · exact hderiv
  constructor
  · exact hneg
  · simpa [one_div] using hinv_tend

/-- The `ρ = s u` equation implied by the Riccati input:
`ρ' = (ρ - 4ρ²)/s + s e` with `|s e| ≤ C s^{-(1+γ)}`.  This is the scalar form of
manuscript line 4425 used for the slow/fast barrier analysis. -/
theorem sec08_rho_equation_of_riccati {u : ℝ → ℝ} (h : Sec08MomentRiccatiInput u) :
    ∃ (s0 C γ : ℝ), 0 < s0 ∧ 0 < γ ∧ 0 ≤ C ∧ ∀ s : ℝ, s0 ≤ s →
      HasDerivAt (fun s : ℝ => s * u s)
        (((s * u s) - 4 * (s * u s) ^ 2) / s +
          s * (deriv u s + 4 * (u s) ^ 2)) s ∧
      |s * (deriv u s + 4 * (u s) ^ 2)| ≤
        C * s * Real.rpow s (-(2 + γ)) := by
  obtain ⟨s0, C, γ, hs0, hγ, hC, hbound⟩ := h
  refine ⟨s0, C, γ, hs0, hγ, hC, ?_⟩
  intro s hs
  obtain ⟨hderiv, herr⟩ := hbound s hs
  have hρ : HasDerivAt (fun s : ℝ => s * u s) (u s + s * deriv u s) s := by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
    have hρ' := h1.mul hderiv
    convert hρ' using 1
    ring
  have hderiv' : HasDerivAt (fun s : ℝ => s * u s)
      (((s * u s) - 4 * (s * u s) ^ 2) / s +
        s * (deriv u s + 4 * (u s) ^ 2)) s := by
    have hsne : s ≠ 0 := by linarith
    convert hρ using 1
    field_simp [hsne]
    ring
  refine ⟨hderiv', ?_⟩
  have hsnonneg : 0 ≤ s := le_trans (le_of_lt hs0) hs
  calc |s * (deriv u s + 4 * (u s) ^ 2)|
      = s * |deriv u s + 4 * (u s) ^ 2| := by
        rw [abs_mul, abs_of_nonneg hsnonneg]
    _ ≤ s * (C * Real.rpow s (-(2 + γ))) := by
        exact mul_le_mul_of_nonneg_left herr hsnonneg
    _ = C * s * Real.rpow s (-(2 + γ)) := by ring

/-! ## Unconditional perturbed Riccati barriers, trichotomy, and rates -/

/-- First-exit upper barrier: if `f` is differentiable on `[a, b]` with `f a < M` and
`deriv f t < 0` whenever `f t = M` on `[a, b]`, then `f b < M`. -/
lemma sec08_barrier_upper {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t : ℝ, t ∈ Set.Icc a b → HasDerivAt f (deriv f t) t)
    (ha : f a < M)
    (hbar : ∀ t : ℝ, t ∈ Set.Icc a b → f t = M → deriv f t < 0) :
    f b < M := by
  by_contra hge
  push Not at hge
  let S : Set ℝ := Set.Icc a b ∩ f ⁻¹' Set.Ici M
  have hS_ne : S.Nonempty := ⟨b, Set.right_mem_Icc.mpr hab, hge⟩
  have hcont : ContinuousOn f (Set.Icc a b) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M))
  have hS_bdd : BddBelow S := ⟨a, fun _ ht => ht.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_icc : t₀ ∈ Set.Icc a b := ht₀_mem.1
  have ht₀_ge : M ≤ f t₀ := ht₀_mem.2
  have ha_lt : a < t₀ := lt_of_le_of_ne ht₀_icc.1 (fun h => by
    rw [← h] at ht₀_ge
    linarith)
  have hlt_left : ∀ t : ℝ, t ∈ Set.Ico a t₀ → f t < M := by
    intro t ht
    by_contra ht_ge
    push Not at ht_ge
    have ht_S : t ∈ S := ⟨⟨ht.1, le_trans ht.2.le ht₀_icc.2⟩, ht_ge⟩
    exact absurd (csInf_le hS_bdd ht_S) (not_le_of_gt ht.2)
  have ht₀_le : f t₀ ≤ M := by
    have hlim : Tendsto f (𝓝[<] t₀) (𝓝 (f t₀)) :=
      (hderiv t₀ ht₀_icc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with t ht
    exact (hlt_left t ⟨ht.1.le, ht.2⟩).le
  have ht₀_eq : f t₀ = M := le_antisymm ht₀_le ht₀_ge
  have hd_neg : deriv f t₀ < 0 := hbar t₀ ht₀_icc ht₀_eq
  have hslope : Tendsto (fun t : ℝ => (f t - f t₀) / (t - t₀)) (𝓝[<] t₀)
      (𝓝 (deriv f t₀)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp (hderiv t₀ ht₀_icc)).mono_left
      (nhdsWithin_mono t₀ (fun _ ht => ne_of_lt ht))
    rw [show slope f t₀ = fun t => (f t - f t₀) / (t - t₀) from
      funext (fun t => slope_def_field f t₀ t)] at h0
    exact h0
  have hev : ∀ᶠ t : ℝ in 𝓝[<] t₀, (f t - f t₀) / (t - t₀) < 0 :=
    hslope.eventually (gt_mem_nhds hd_neg)
  have hev_mem := (hev.and (Ioo_mem_nhdsLT ha_lt)).exists
  obtain ⟨t, hdiv, ht_ioo⟩ := hev_mem
  have hnum : 0 < f t - f t₀ := by
    have h := mul_pos_of_neg_of_neg hdiv (sub_neg.mpr ht_ioo.2)
    rwa [div_mul_cancel₀ _ (sub_neg.mpr ht_ioo.2).ne] at h
  have hft_lt : f t < M := hlt_left t ⟨ht_ioo.1.le, ht_ioo.2⟩
  linarith

/-- Same-threshold upper barrier starting from `f a ≤ M` on `a < b`: if `deriv f t < 0`
whenever `f t = M` on `[a, b]`, then `f b < M`. -/
lemma sec08_barrier_upper_le {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hderiv : ∀ t : ℝ, t ∈ Set.Icc a b → HasDerivAt f (deriv f t) t)
    (ha : f a ≤ M)
    (hbar : ∀ t : ℝ, t ∈ Set.Icc a b → f t = M → deriv f t < 0) :
    f b < M := by
  rcases lt_or_eq_of_le ha with ha_lt | ha_eq
  · exact sec08_barrier_upper hab.le hderiv ha_lt hbar
  · have hd_neg : deriv f a < 0 := hbar a (Set.left_mem_Icc.mpr hab.le) ha_eq
    have hslope : Tendsto (fun t : ℝ => (f t - f a) / (t - a)) (𝓝[>] a)
        (𝓝 (deriv f a)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope.mp
        (hderiv a (Set.left_mem_Icc.mpr hab.le))).mono_left
        (nhdsWithin_mono a (fun _ ht => ne_of_gt ht))
      rw [show slope f a = fun t => (f t - f a) / (t - a) from
        funext (fun t => slope_def_field f a t)] at h0
      exact h0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] a, (f t - f a) / (t - a) < 0 :=
      hslope.eventually (gt_mem_nhds hd_neg)
    obtain ⟨t₁, hdiv, ht₁_ioo⟩ := (hev.and (Ioo_mem_nhdsGT hab)).exists
    have hft₁ : f t₁ < M := by
      have hneg : f t₁ - f a < 0 := by
        have h := mul_neg_of_neg_of_pos hdiv (sub_pos.mpr ht₁_ioo.1)
        rwa [div_mul_cancel₀ _ (sub_pos.mpr ht₁_ioo.1).ne'] at h
      linarith
    exact sec08_barrier_upper ht₁_ioo.2.le
      (fun t ht => hderiv t ⟨le_trans ht₁_ioo.1.le ht.1, ht.2⟩)
      hft₁
      (fun t ht hft => hbar t ⟨le_trans ht₁_ioo.1.le ht.1, ht.2⟩ hft)

/-- Lower barrier starting from `m ≤ f a` on `a < b`: if `0 < deriv f t` whenever `f t = m`
on `[a, b]`, then `m < f b`. -/
lemma sec08_barrier_lower_ge {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hderiv : ∀ t : ℝ, t ∈ Set.Icc a b → HasDerivAt f (deriv f t) t)
    (ha : m ≤ f a)
    (hbar : ∀ t : ℝ, t ∈ Set.Icc a b → f t = m → 0 < deriv f t) :
    m < f b := by
  have hneg := sec08_barrier_upper_le (f := fun t => -f t) (a := a) (b := b) (M := -m) hab
    (fun t ht => by
      have hd : HasDerivAt (fun x => -f x) (-deriv f t) t := (hderiv t ht).neg
      convert hd using 1
      exact hd.deriv)
    (by linarith)
    (fun t ht hft => by
      have hd : HasDerivAt (fun x => -f x) (-deriv f t) t := (hderiv t ht).neg
      rw [hd.deriv]
      have hpos := hbar t ht (by linarith)
      linarith)
  linarith

lemma sec08_rpow_mul_neg_two_add {s : ℝ} (hs : 0 < s) (γ : ℝ) :
    s * Real.rpow s (-(2 + γ)) = Real.rpow s (-γ) / s := by
  have hsum : -(2 + γ) = (-γ) + (-2) := by ring
  change s * s ^ (-(2 + γ)) = s ^ (-γ) / s
  rw [hsum, Real.rpow_add hs]
  have hm2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [hm2]
  field_simp [hs.ne']

lemma sec08_rpow_sq_mul_neg_two_add {s : ℝ} (hs : 0 < s) (γ : ℝ) :
    s ^ 2 * Real.rpow s (-(2 + γ)) = Real.rpow s (-γ) := by
  have h := congrArg (fun x => s * x) (sec08_rpow_mul_neg_two_add hs γ)
  have hl : s * (s * Real.rpow s (-(2 + γ))) = s ^ 2 * Real.rpow s (-(2 + γ)) := by ring
  have hr : s * (Real.rpow s (-γ) / s) = Real.rpow s (-γ) := by field_simp [hs.ne']
  exact hl.symm.trans (h.trans hr)

lemma sec08_rho_deriv_eq {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : HasDerivAt u (deriv u s) s) :
    HasDerivAt (fun t : ℝ => t * u t)
      (((s * u s) - 4 * (s * u s) ^ 2) / s + s * (deriv u s + 4 * (u s) ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
  have hρ := h1.mul hu
  have hsne : s ≠ 0 := hs.ne'
  convert hρ using 1
  field_simp [hsne]
  ring

lemma sec08_rho_deriv_eq_val {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : HasDerivAt u (deriv u s) s) :
    deriv (fun t : ℝ => t * u t) s =
      ((s * u s) - 4 * (s * u s) ^ 2) / s + s * (deriv u s + 4 * (u s) ^ 2) :=
  (sec08_rho_deriv_eq hs hu).deriv

/-- Lower barrier for `ρ = s u` under `Sec08MomentRiccatiInput u`: for every `η > 0`,
eventually `-η < s * u s` (manuscript line 4425). -/
theorem sec08_riccati_lower_barrier {u : ℝ → ℝ} (hu : Sec08MomentRiccatiInput u)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, -η < s * u s := by
  obtain ⟨s0, C, γ, hs0, hγ, hC, hbound⟩ := hu
  let ρ : ℝ → ℝ := fun s => s * u s
  have hmax_pos : 0 < max s0 1 := lt_max_of_lt_right zero_lt_one
  have hex_s1 : ∃ s1 : ℝ, max s0 1 ≤ s1 ∧
      ∀ s : ℝ, s1 ≤ s → C * Real.rpow s (-γ) ≤ 2 * η ^ 2 := by
    have htend : Tendsto (fun s : ℝ => C * Real.rpow s (-γ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hγ).const_mul C
    obtain ⟨s1', hs1'⟩ := eventually_atTop.1
      (htend.eventually (gt_mem_nhds (by positivity : 0 < 2 * η ^ 2)))
    exact ⟨max (max s0 1) s1', le_max_left _ _, fun s hs =>
      (hs1' s (le_trans (le_max_right _ _) hs)).le⟩
  obtain ⟨s1, hs1_ge, hs1_err⟩ := hex_s1
  have hs1_pos : 0 < s1 := lt_of_lt_of_le hmax_pos hs1_ge
  have hderiv_ρ : ∀ s : ℝ, s1 ≤ s → HasDerivAt ρ (deriv ρ s) s := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans (le_trans (le_max_left _ _) hs1_ge) hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0 hs_ge
    have hd := sec08_rho_deriv_eq hs_pos (hbound s hs_ge).1
    rwa [← hd.deriv] at hd
  have herr_ρ : ∀ s : ℝ, s1 ≤ s → ρ s ≤ -η →
      deriv ρ s ≤ (-2 * (ρ s) ^ 2 - η) / s := by
    intro s hs hρle
    have hs_ge : s0 ≤ s := le_trans (le_trans (le_max_left _ _) hs1_ge) hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0 hs_ge
    rw [sec08_rho_deriv_eq_val hs_pos (hbound s hs_ge).1]
    have hse : s * (deriv u s + 4 * (u s) ^ 2) ≤ C * s * Real.rpow s (-(2 + γ)) := by
      have h1 := (abs_le.mp (hbound s hs_ge).2).2
      nlinarith [hs_pos]
    have hpow := sec08_rpow_mul_neg_two_add hs_pos γ
    have hse' : s * (deriv u s + 4 * (u s) ^ 2) ≤ (2 * η ^ 2) / s := by
      calc s * (deriv u s + 4 * (u s) ^ 2)
          ≤ C * (s * Real.rpow s (-(2 + γ))) := by linarith
        _ = (C * Real.rpow s (-γ)) / s := by rw [hpow]; ring
        _ ≤ (2 * η ^ 2) / s :=
          div_le_div_of_nonneg_right (hs1_err s hs) hs_pos.le
    have hsq : η ^ 2 ≤ (ρ s) ^ 2 := by nlinarith
    have hnum : ρ s - 4 * (ρ s) ^ 2 + 2 * η ^ 2 ≤ -2 * (ρ s) ^ 2 - η := by nlinarith
    calc (ρ s - 4 * (ρ s) ^ 2) / s + s * (deriv u s + 4 * (u s) ^ 2)
        ≤ (ρ s - 4 * (ρ s) ^ 2) / s + (2 * η ^ 2) / s := by linarith
      _ = (ρ s - 4 * (ρ s) ^ 2 + 2 * η ^ 2) / s := by ring
      _ ≤ (-2 * (ρ s) ^ 2 - η) / s :=
        div_le_div_of_nonneg_right hnum hs_pos.le
  refine eventually_atTop.2 ⟨s1, fun s hs => ?_⟩
  by_contra hle
  push Not at hle
  have hpersist : ∀ t : ℝ, s < t → ρ t < -η := by
    intro t ht
    refine sec08_barrier_upper_le (f := ρ) ht
      (fun x hx => hderiv_ρ x (le_trans hs hx.1)) hle ?_
    intro x hx hxeq
    have hx_ge : s1 ≤ x := le_trans hs hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le hs1_pos hx_ge
    have hdle := herr_ρ x hx_ge hxeq.le
    have hneg : (-2 * (ρ x) ^ 2 - η) / x < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (ρ x)]) hx_pos
    exact lt_of_le_of_lt hdle hneg
  let s2 := s + 1
  have hinv_mono : MonotoneOn (fun t : ℝ => (ρ t)⁻¹ - 2 * Real.log t) (Set.Ici s2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s2)
    · intro t ht
      have hts : s < t := lt_of_lt_of_le (by linarith : s < s2) ht
      have ht_ge : s1 ≤ t := le_trans hs hts.le
      have hρ_neg : ρ t ≠ 0 := by linarith [hpersist t hts]
      have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs1_pos ht_ge).ne'
      exact (((hderiv_ρ t ht_ge).inv hρ_neg).sub
        ((Real.hasDerivAt_log ht_pos).const_mul 2)).continuousAt.continuousWithinAt
    · intro t ht
      have hts : s < t := lt_of_lt_of_le (by linarith : s < s2) (interior_subset ht)
      have ht_ge : s1 ≤ t := le_trans hs hts.le
      have hρ_neg : ρ t ≠ 0 := by linarith [hpersist t hts]
      have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs1_pos ht_ge).ne'
      exact (((hderiv_ρ t ht_ge).inv hρ_neg).sub
        ((Real.hasDerivAt_log ht_pos).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts : s < t := lt_of_lt_of_le (by linarith : s < s2) (interior_subset ht)
      have ht_ge : s1 ≤ t := le_trans hs hts.le
      have hρ_lt : ρ t < -η := hpersist t hts
      have hρ_neg : ρ t ≠ 0 := by linarith
      have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos ht_ge
      have hdt : HasDerivAt (fun x : ℝ => (ρ x)⁻¹ - 2 * Real.log x)
          (-deriv ρ t / (ρ t) ^ 2 - 2 * t⁻¹) t :=
        ((hderiv_ρ t ht_ge).inv hρ_neg).sub ((Real.hasDerivAt_log ht_pos.ne').const_mul 2)
      rw [hdt.deriv]
      have hdρ := herr_ρ t ht_ge hρ_lt.le
      have hρsq : 0 < (ρ t) ^ 2 := sq_pos_of_ne_zero hρ_neg
      have h1 : 2 / t ≤ -deriv ρ t / (ρ t) ^ 2 := by
        rw [div_le_div_iff₀ ht_pos hρsq]
        have hmul : deriv ρ t * t ≤ -2 * (ρ t) ^ 2 - η := by
          have := mul_le_mul_of_nonneg_right hdρ ht_pos.le
          rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
        nlinarith
      have h2t : 2 * t⁻¹ = 2 / t := (div_eq_mul_inv 2 t).symm
      linarith
  have hlog_top : Tendsto (fun t : ℝ => (ρ s2)⁻¹ - 2 * Real.log s2 + 2 * Real.log t)
      atTop atTop := by
    have h2 : Tendsto (fun t : ℝ => 2 * Real.log t) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.add_atTop h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlog_top.eventually_ge_atTop 1)
  let t := max s2 M
  have ht_ge : s2 ≤ t := le_max_left _ _
  have ht_pos_inv : 1 ≤ (ρ s2)⁻¹ - 2 * Real.log s2 + 2 * Real.log t := hM t (le_max_right _ _)
  have hmono := hinv_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_ge) ht_ge
  have hts : s < t := lt_of_lt_of_le (by linarith : s < s2) ht_ge
  have hρ_neg_inv : (ρ t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hpersist t hts])
  linarith

/-- Upper barrier for `ρ = s u` under `Sec08MomentRiccatiInput u`: for every `η > 0`,
eventually `s * u s < 1/4 + η` (manuscript line 4425). -/
theorem sec08_riccati_upper_barrier {u : ℝ → ℝ} (hu : Sec08MomentRiccatiInput u)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, s * u s < 1 / 4 + η := by
  obtain ⟨s0, C, γ, hs0, hγ, hC, hbound⟩ := hu
  let ρ : ℝ → ℝ := fun s => s * u s
  have hmax_pos : 0 < max s0 1 := lt_max_of_lt_right zero_lt_one
  have hex_s1 : ∃ s1 : ℝ, max s0 1 ≤ s1 ∧
      ∀ s : ℝ, s1 ≤ s → C * Real.rpow s (-γ) ≤ η / 2 := by
    have htend : Tendsto (fun s : ℝ => C * Real.rpow s (-γ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hγ).const_mul C
    obtain ⟨s1', hs1'⟩ := eventually_atTop.1
      (htend.eventually (gt_mem_nhds (by positivity : 0 < η / 2)))
    exact ⟨max (max s0 1) s1', le_max_left _ _, fun s hs =>
      (hs1' s (le_trans (le_max_right _ _) hs)).le⟩
  obtain ⟨s1, hs1_ge, hs1_err⟩ := hex_s1
  have hs1_pos : 0 < s1 := lt_of_lt_of_le hmax_pos hs1_ge
  have hderiv_ρ : ∀ s : ℝ, s1 ≤ s → HasDerivAt ρ (deriv ρ s) s := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans (le_trans (le_max_left _ _) hs1_ge) hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0 hs_ge
    have hd := sec08_rho_deriv_eq hs_pos (hbound s hs_ge).1
    rwa [← hd.deriv] at hd
  have herr_ρ : ∀ s : ℝ, s1 ≤ s → 1 / 4 + η ≤ ρ s →
      deriv ρ s ≤ (-η / 2) / s := by
    intro s hs hρge
    have hs_ge : s0 ≤ s := le_trans (le_trans (le_max_left _ _) hs1_ge) hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0 hs_ge
    rw [sec08_rho_deriv_eq_val hs_pos (hbound s hs_ge).1]
    have hse : s * (deriv u s + 4 * (u s) ^ 2) ≤ C * s * Real.rpow s (-(2 + γ)) := by
      have h1 := (abs_le.mp (hbound s hs_ge).2).2
      nlinarith [hs_pos]
    have hpow := sec08_rpow_mul_neg_two_add hs_pos γ
    have hse' : s * (deriv u s + 4 * (u s) ^ 2) ≤ (η / 2) / s := by
      calc s * (deriv u s + 4 * (u s) ^ 2)
          ≤ C * (s * Real.rpow s (-(2 + γ))) := by linarith
        _ = (C * Real.rpow s (-γ)) / s := by rw [hpow]; ring
        _ ≤ (η / 2) / s := div_le_div_of_nonneg_right (hs1_err s hs) hs_pos.le
    have hmain : ρ s - 4 * (ρ s) ^ 2 ≤ -η := by
      have hfact : ρ s - 4 * (ρ s) ^ 2 = -4 * ρ s * (ρ s - 1 / 4) := by ring
      nlinarith
    calc (ρ s - 4 * (ρ s) ^ 2) / s + s * (deriv u s + 4 * (u s) ^ 2)
        ≤ (-η) / s + (η / 2) / s :=
          add_le_add (div_le_div_of_nonneg_right hmain hs_pos.le) hse'
      _ = (-η / 2) / s := by ring
  have hex_cross : ∃ s2 : ℝ, s1 ≤ s2 ∧ ρ s2 < 1 / 4 + η := by
    by_contra hall
    push Not at hall
    have hmono : MonotoneOn (fun t : ℝ => -(ρ t + (η / 2) * Real.log t)) (Set.Ici s1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s1)
      · intro t ht
        have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs1_pos ht).ne'
        have hd := ((hderiv_ρ t ht).add ((Real.hasDerivAt_log ht_pos).const_mul (η / 2))).neg
        exact hd.continuousAt.continuousWithinAt
      · intro t ht
        have ht_ge : s1 ≤ t := interior_subset ht
        have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs1_pos ht_ge).ne'
        have hd := ((hderiv_ρ t ht_ge).add ((Real.hasDerivAt_log ht_pos).const_mul (η / 2))).neg
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_ge : s1 ≤ t := interior_subset ht
        have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos ht_ge
        have hdt : HasDerivAt (fun x : ℝ => -(ρ x + (η / 2) * Real.log x))
            (-(deriv ρ t + (η / 2) * t⁻¹)) t :=
          ((hderiv_ρ t ht_ge).add ((Real.hasDerivAt_log ht_pos.ne').const_mul (η / 2))).neg
        rw [hdt.deriv]
        have hdle := herr_ρ t ht_ge (hall t ht_ge)
        have h1 : (η / 2) * t⁻¹ = (η / 2) / t := (div_eq_mul_inv (η / 2) t).symm
        have h2 : (-η / 2) / t = -((η / 2) / t) := by ring
        linarith
    have hlog_top : Tendsto (fun t : ℝ => (η / 2) * Real.log t) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (hlog_top.eventually_ge_atTop (ρ s1 + (η / 2) * Real.log s1 - (1 / 4 + η) + 1))
    let t := max s1 M
    have ht_ge : s1 ≤ t := le_max_left _ _
    have hm := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_ge) ht_ge
    have hM_le := hM t (le_max_right _ _)
    have hge := hall t ht_ge
    linarith
  obtain ⟨s2, hs2_ge, hs2_lt⟩ := hex_cross
  refine eventually_atTop.2 ⟨s2, fun s hs => ?_⟩
  refine sec08_barrier_upper (f := ρ) hs (fun t ht => hderiv_ρ t (le_trans hs2_ge ht.1)) hs2_lt ?_
  intro t ht hteq
  have ht_ge : s1 ≤ t := le_trans hs2_ge ht.1
  have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos ht_ge
  have hdle := herr_ρ t ht_ge hteq.ge
  exact lt_of_le_of_lt hdle (div_neg_of_neg_of_pos (by linarith) ht_pos)

/-- Unconditional perturbed Riccati trichotomy (manuscript line 4425): any solution `u` on a tail
to `|u' + 4u²| ≤ C s^{-(2+γ)}` (`γ > 0`) satisfies either `s u(s) → 0` (fast/neutral branch)
or `s u(s) → 1/4` (slow branch). -/
theorem sec08_riccati_trichotomy {u : ℝ → ℝ} (hu : Sec08MomentRiccatiInput u) :
    Tendsto (fun s : ℝ => s * u s) atTop (𝓝 0) ∨
      Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4)) := by
  obtain ⟨s0, C, γ, hs0, hγ, hC, hbound⟩ := hu
  let ρ : ℝ → ℝ := fun s => s * u s
  have hmax_pos : 0 < max s0 1 := lt_max_of_lt_right zero_lt_one
  have hu_input : Sec08MomentRiccatiInput u := ⟨s0, C, γ, hs0, hγ, hC, hbound⟩
  have herr_band : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ s_d : ℝ, max s0 1 ≤ s_d ∧
      ∀ s : ℝ, s_d ≤ s →
        HasDerivAt ρ (deriv ρ s) s ∧
        (δ ≤ ρ s → ρ s ≤ 1 / 4 - δ → (2 * δ ^ 2) / s ≤ deriv ρ s) := by
    intro δ hδ0 hδ8
    have htend : Tendsto (fun s : ℝ => C * Real.rpow s (-γ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hγ).const_mul C
    obtain ⟨s1', hs1'⟩ := eventually_atTop.1
      (htend.eventually (gt_mem_nhds (by positivity : 0 < 2 * δ ^ 2)))
    refine ⟨max (max s0 1) s1', le_max_left _ _, fun s hs => ?_⟩
    have hs_ge : s0 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0 hs_ge
    have hd := sec08_rho_deriv_eq hs_pos (hbound s hs_ge).1
    have hd' : HasDerivAt ρ (deriv ρ s) s := by rwa [← hd.deriv] at hd
    refine ⟨hd', fun hlo hhi => ?_⟩
    rw [sec08_rho_deriv_eq_val hs_pos (hbound s hs_ge).1]
    have hse : -(C * s * Real.rpow s (-(2 + γ))) ≤ s * (deriv u s + 4 * (u s) ^ 2) := by
      have h1 := (abs_le.mp (hbound s hs_ge).2).1
      nlinarith [hs_pos]
    have hpow := sec08_rpow_mul_neg_two_add hs_pos γ
    have hse' : -(2 * δ ^ 2) / s ≤ s * (deriv u s + 4 * (u s) ^ 2) := by
      have hC_le := (hs1' s (le_trans (le_max_right _ _) hs)).le
      have h1 : C * s * Real.rpow s (-(2 + γ)) ≤ (2 * δ ^ 2) / s := by
        calc C * s * Real.rpow s (-(2 + γ))
            = C * (s * Real.rpow s (-(2 + γ))) := by ring
          _ = (C * Real.rpow s (-γ)) / s := by rw [hpow]; ring
          _ ≤ (2 * δ ^ 2) / s := div_le_div_of_nonneg_right hC_le hs_pos.le
      linarith [hse, h1, show -(2 * δ ^ 2) / s = -((2 * δ ^ 2) / s) by ring]
    have hmain : 4 * δ ^ 2 ≤ ρ s - 4 * (ρ s) ^ 2 := by
      have hfact : ρ s - 4 * (ρ s) ^ 2 = 4 * ρ s * (1 / 4 - ρ s) := by ring
      nlinarith
    calc (2 * δ ^ 2) / s = (4 * δ ^ 2) / s + -(2 * δ ^ 2) / s := by ring
      _ ≤ (ρ s - 4 * (ρ s) ^ 2) / s + s * (deriv u s + 4 * (u s) ^ 2) :=
        add_le_add (div_le_div_of_nonneg_right hmain hs_pos.le) hse'
  obtain ⟨s_band, hs_band_ge, hband⟩ := herr_band (1 / 16) (by norm_num) (by norm_num)
  have hs_band_pos : 0 < s_band := lt_of_lt_of_le hmax_pos hs_band_ge
  by_cases hhit : ∃ s_hit : ℝ, s_band ≤ s_hit ∧ 1 / 16 ≤ ρ s_hit
  · right
    obtain ⟨s_hit, hs_hit_ge, hρ_hit⟩ := hhit
    have hpersist1 : ∀ s : ℝ, s_hit < s → 1 / 16 < ρ s := by
      intro s hs
      refine sec08_barrier_lower_ge (f := ρ) hs
        (fun t ht => (hband t (le_trans hs_hit_ge ht.1)).1) hρ_hit ?_
      intro t ht hteq
      have ht_ge : s_band ≤ t := le_trans hs_hit_ge ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le hs_band_pos ht_ge
      have hd := (hband t ht_ge).2 (by linarith) (by linarith)
      exact lt_of_lt_of_le (by positivity) hd
    have hcross : ∃ s_hi : ℝ, s_hit < s_hi ∧ 3 / 16 < ρ s_hi := by
      by_contra hno
      push Not at hno
      have hmono : MonotoneOn (fun t : ℝ => ρ t - 2 * (1 / 16 : ℝ) ^ 2 * Real.log t)
          (Set.Ici (s_hit + 1)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici (s_hit + 1))
        · intro t ht
          have ht_ge : s_band ≤ t := le_trans hs_hit_ge (by linarith [Set.mem_Ici.mp ht])
          have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs_band_pos ht_ge).ne'
          exact ((hband t ht_ge).1.sub
            ((Real.hasDerivAt_log ht_pos).const_mul _)).continuousAt.continuousWithinAt
        · intro t ht
          have ht_ge : s_band ≤ t :=
            le_trans hs_hit_ge (by linarith [Set.mem_Ici.mp (interior_subset ht)])
          have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs_band_pos ht_ge).ne'
          exact ((hband t ht_ge).1.sub
            ((Real.hasDerivAt_log ht_pos).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_gt : s_hit < t := by linarith [Set.mem_Ici.mp (interior_subset ht)]
          have ht_ge : s_band ≤ t := le_trans hs_hit_ge ht_gt.le
          have ht_pos : 0 < t := lt_of_lt_of_le hs_band_pos ht_ge
          have hdt : HasDerivAt (fun x : ℝ => ρ x - 2 * (1 / 16 : ℝ) ^ 2 * Real.log x)
              (deriv ρ t - 2 * (1 / 16 : ℝ) ^ 2 * t⁻¹) t :=
            (hband t ht_ge).1.sub ((Real.hasDerivAt_log ht_pos.ne').const_mul _)
          rw [hdt.deriv]
          have h16 := (hpersist1 t ht_gt).le
          have h316 : ρ t ≤ 1 / 4 - 1 / 16 := by linarith [hno t ht_gt]
          have hdρ := (hband t ht_ge).2 h16 h316
          have hdiv : 2 * (1 / 16 : ℝ) ^ 2 * t⁻¹ = 2 * (1 / 16 : ℝ) ^ 2 / t :=
            (div_eq_mul_inv _ _).symm
          linarith
      have hlog_top : Tendsto (fun t : ℝ =>
          (ρ (s_hit + 1) - 2 * (1 / 16 : ℝ) ^ 2 * Real.log (s_hit + 1)) +
            2 * (1 / 16 : ℝ) ^ 2 * Real.log t) atTop atTop := by
        have h2 : Tendsto (fun t : ℝ => 2 * (1 / 16 : ℝ) ^ 2 * Real.log t) atTop atTop :=
          Real.tendsto_log_atTop.const_mul_atTop (by positivity)
        exact tendsto_const_nhds.add_atTop h2
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hlog_top.eventually_ge_atTop 1)
      let t := max (s_hit + 1) M
      have ht_ge : s_hit + 1 ≤ t := le_max_left _ _
      have ht_gt : 1 ≤ (ρ (s_hit + 1) - 2 * (1 / 16 : ℝ) ^ 2 * Real.log (s_hit + 1)) +
          2 * (1 / 16 : ℝ) ^ 2 * Real.log t := hM t (le_max_right _ _)
      have hm := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_ge) ht_ge
      have hle := hno t (by linarith)
      linarith
    obtain ⟨s_hi, hs_hi_gt, hρ_hi⟩ := hcross
    have hpersist316 : ∀ s : ℝ, s_hi ≤ s → 3 / 16 ≤ ρ s := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hs_lt
      · exact hρ_hi.le
      · refine (sec08_barrier_lower_ge (f := ρ) hs_lt
          (fun t ht => (hband t (le_trans (le_trans hs_hit_ge hs_hi_gt.le) ht.1)).1)
          hρ_hi.le ?_).le
        intro t ht hteq
        have ht_ge : s_band ≤ t := le_trans (le_trans hs_hit_ge hs_hi_gt.le) ht.1
        have ht_pos : 0 < t := lt_of_lt_of_le hs_band_pos ht_ge
        have hd := (hband t ht_ge).2 (by linarith) (by linarith)
        exact lt_of_lt_of_le (by positivity) hd
    obtain ⟨s_up, hs_up⟩ := eventually_atTop.1
      (sec08_riccati_upper_barrier hu_input (η := 1 / 16) (by norm_num))
    let s_v : ℝ := max (max s_hi s_up) (max s0 1)
    have hs_v_hi : s_hi ≤ s_v := le_trans (le_max_left _ _) (le_max_left _ _)
    have hs_v_up : s_up ≤ s_v := le_trans (le_max_right _ _) (le_max_left _ _)
    have hs_v_0 : s0 ≤ s_v := le_trans (le_max_left _ _) (le_max_right _ _)
    have hs_v_1 : 1 ≤ s_v := le_trans (le_max_right _ _) (le_max_right _ _)
    let V : ℝ → ℝ := fun s => (ρ s - 1 / 4) ^ 2
    let δ : ℝ := min (1 / 2) γ
    have hδ0 : 0 < δ := lt_min (by norm_num) hγ
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hs_v_pos : 0 < s_v := lt_of_lt_of_le zero_lt_one hs_v_1
    let b : ℝ → ℝ := fun s => 2 * (ρ s - 1 / 4) * (s * (deriv u s + 4 * (u s) ^ 2))
    have hVderiv : ∀ s : ℝ, s_v ≤ s → HasDerivAt V (deriv V s) s := by
      intro s hs
      have hs_band' : s_band ≤ s :=
        le_trans hs_hit_ge (le_trans hs_hi_gt.le (le_trans hs_v_hi hs))
      have hdρ := (hband s hs_band').1
      have hdV : HasDerivAt V (2 * (ρ s - 1 / 4) * deriv ρ s) s := by
        have h := (hdρ.sub_const (1 / 4 : ℝ)).pow 2
        convert h using 1
        ring
      rwa [← hdV.deriv] at hdV
    have hVineq : ∀ s : ℝ, s_v ≤ s → deriv V s ≤ -V s / s + b s := by
      intro s hs
      have hs_band' : s_band ≤ s :=
        le_trans hs_hit_ge (le_trans hs_hi_gt.le (le_trans hs_v_hi hs))
      have hs_hi' : s_hi ≤ s := le_trans hs_v_hi hs
      have hs_ge0 : s0 ≤ s := le_trans hs_v_0 hs
      have hs_pos : 0 < s := lt_of_lt_of_le hs_v_pos hs
      have hdρ := (hband s hs_band').1
      have hdV : HasDerivAt V (2 * (ρ s - 1 / 4) * deriv ρ s) s := by
        have h := (hdρ.sub_const (1 / 4 : ℝ)).pow 2
        convert h using 1
        ring
      rw [hdV.deriv, sec08_rho_deriv_eq_val hs_pos (hbound s hs_ge0).1]
      have hρ_lo : 3 / 16 ≤ ρ s := hpersist316 s hs_hi'
      have h1 : 8 * ρ s ≥ 1 := by linarith
      have halg : 2 * (ρ s - 1 / 4) * ((ρ s - 4 * (ρ s) ^ 2) / s +
          s * (deriv u s + 4 * (u s) ^ 2)) =
          -(8 * ρ s) * V s / s + b s := by
        dsimp only [V, b, ρ]
        ring
      rw [halg]
      have hV0 : 0 ≤ V s := sq_nonneg _
      have hle : -V s / s ≥ -(8 * ρ s) * V s / s := by
        have : V s ≤ 8 * ρ s * V s := le_mul_of_one_le_left hV0 h1
        exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
      linarith
    have hb_bound : ∀ s : ℝ, s_v ≤ s → s * b s ≤ (C / 4) * Real.rpow s (-δ) := by
      intro s hs
      have hs_hi' : s_hi ≤ s := le_trans hs_v_hi hs
      have hs_up' : s_up ≤ s := le_trans hs_v_up hs
      have hs_ge0 : s0 ≤ s := le_trans hs_v_0 hs
      have hs_1 : 1 ≤ s := le_trans hs_v_1 hs
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_1
      have hρ_lo : 3 / 16 ≤ ρ s := hpersist316 s hs_hi'
      have hρ_hi' : ρ s < 1 / 4 + 1 / 16 := hs_up s hs_up'
      have hdiff : |ρ s - 1 / 4| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have herr := (hbound s hs_ge0).2
      have hpow := sec08_rpow_sq_mul_neg_two_add hs_pos γ
      have hsb : |s * b s| ≤ (C / 4) * Real.rpow s (-γ) := by
        calc |s * b s|
            = 2 * |ρ s - 1 / 4| * (s ^ 2 * |deriv u s + 4 * (u s) ^ 2|) := by
              simp only [b, ρ, abs_mul, abs_of_pos hs_pos,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              ring
          _ ≤ 2 * (1 / 8) * (s ^ 2 * (C * Real.rpow s (-(2 + γ)))) := by gcongr
          _ = (C / 4) * (s ^ 2 * Real.rpow s (-(2 + γ))) := by ring
          _ = (C / 4) * Real.rpow s (-γ) := by rw [hpow]
      have hrpow : Real.rpow s (-γ) ≤ Real.rpow s (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hs_1 (by linarith [min_le_right (1 / 2) γ])
      have hC4 : 0 ≤ C / 4 := by positivity
      exact (le_abs_self _).trans (hsb.trans (mul_le_mul_of_nonneg_left hrpow hC4))
    have hV_tend := sec08_tendsto_zero_of_deriv_le hs_v_pos hδ0 hδ1
      (fun s _ => sq_nonneg _) hVderiv hVineq hb_bound
    have hdiff_tend : Tendsto (fun s : ℝ => ρ s - 1 / 4) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hV_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hV_tend (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun s hs => ?_⟩
      have hlt : (ρ s - 1 / 4) ^ 2 < ε ^ 2 := by
        have h := hN s hs
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (ρ s - 1 / 4))] at h
        exact h
      rw [Real.dist_eq, sub_zero]
      exact (sq_lt_sq.mp hlt).trans_eq (abs_of_pos hε)
    simpa using hdiff_tend.const_add (1 / 4 : ℝ)
  · left
    push Not at hhit
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 32)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ8 : δ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨s_d, hs_d_ge, hband_d⟩ := herr_band δ hδ0 hδ8
    have hs_d_pos : 0 < s_d := lt_of_lt_of_le hmax_pos hs_d_ge
    obtain ⟨s_lo, hs_lo⟩ := eventually_atTop.1
      (sec08_riccati_lower_barrier hu_input hδ0)
    let s_start : ℝ := max (max s_d s_lo) s_band
    have hs_start_d : s_d ≤ s_start := le_trans (le_max_left _ _) (le_max_left _ _)
    have hs_start_lo : s_lo ≤ s_start := le_trans (le_max_right _ _) (le_max_left _ _)
    have hs_start_band : s_band ≤ s_start := le_max_right _ _
    have hupper : ∀ s : ℝ, s_start ≤ s → ρ s < δ := by
      intro s hs
      by_contra hge
      push Not at hge
      have hpersist_d : ∀ t : ℝ, s < t → δ < ρ t := by
        intro t ht
        refine sec08_barrier_lower_ge (f := ρ) ht
          (fun x hx => (hband_d x (le_trans hs_start_d (le_trans hs hx.1))).1)
          hge ?_
        intro x hx hxeq
        have hx_ge : s_d ≤ x := le_trans hs_start_d (le_trans hs hx.1)
        have hx_pos : 0 < x := lt_of_lt_of_le hs_d_pos hx_ge
        have hd := (hband_d x hx_ge).2 (by linarith) (by linarith)
        exact lt_of_lt_of_le (by positivity) hd
      have hmono : MonotoneOn (fun t : ℝ => ρ t - 2 * δ ^ 2 * Real.log t)
          (Set.Ici (s + 1)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici (s + 1))
        · intro t ht
          have ht_ge : s_d ≤ t := le_trans hs_start_d (by linarith [Set.mem_Ici.mp ht])
          have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs_d_pos ht_ge).ne'
          exact ((hband_d t ht_ge).1.sub
            ((Real.hasDerivAt_log ht_pos).const_mul _)).continuousAt.continuousWithinAt
        · intro t ht
          have ht_ge : s_d ≤ t :=
            le_trans hs_start_d (by linarith [Set.mem_Ici.mp (interior_subset ht)])
          have ht_pos : t ≠ 0 := (lt_of_lt_of_le hs_d_pos ht_ge).ne'
          exact ((hband_d t ht_ge).1.sub
            ((Real.hasDerivAt_log ht_pos).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_gt : s < t := by
            have hmem := Set.mem_Ici.mp (interior_subset ht)
            linarith
          have ht_ge : s_d ≤ t := le_trans hs_start_d (le_trans hs ht_gt.le)
          have ht_band : s_band ≤ t := le_trans hs_start_band (le_trans hs ht_gt.le)
          have hlo' := (hpersist_d t ht_gt).le
          have hhi' : ρ t ≤ 1 / 4 - δ := by
            have := hhit t ht_band
            linarith [min_le_right (ε / 2) (1 / 32)]
          have hdρ := (hband_d t ht_ge).2 hlo' hhi'
          have ht_pos : 0 < t := lt_of_lt_of_le hs_d_pos ht_ge
          have hdt : HasDerivAt (fun x : ℝ => ρ x - 2 * δ ^ 2 * Real.log x)
              (deriv ρ t - 2 * δ ^ 2 * t⁻¹) t :=
            (hband_d t ht_ge).1.sub ((Real.hasDerivAt_log ht_pos.ne').const_mul _)
          rw [hdt.deriv]
          have hdiv : 2 * δ ^ 2 * t⁻¹ = 2 * δ ^ 2 / t := (div_eq_mul_inv _ _).symm
          linarith
      have hlog_top : Tendsto (fun t : ℝ =>
          (ρ (s + 1) - 2 * δ ^ 2 * Real.log (s + 1)) + 2 * δ ^ 2 * Real.log t)
          atTop atTop := by
        have h2 : Tendsto (fun t : ℝ => 2 * δ ^ 2 * Real.log t) atTop atTop :=
          Real.tendsto_log_atTop.const_mul_atTop (by positivity)
        exact tendsto_const_nhds.add_atTop h2
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hlog_top.eventually_ge_atTop 1)
      let t := max (s + 1) M
      have ht_ge : s + 1 ≤ t := le_max_left _ _
      have ht_gt : 1 ≤ (ρ (s + 1) - 2 * δ ^ 2 * Real.log (s + 1)) + 2 * δ ^ 2 * Real.log t :=
        hM t (le_max_right _ _)
      have hm := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_ge) ht_ge
      have ht_band : s_band ≤ t := le_trans hs_start_band (by linarith)
      have hlt := hhit t ht_band
      linarith
    refine ⟨s_start, fun s hs => ?_⟩
    have hlo' : -δ < ρ s := hs_lo s (le_trans hs_start_lo hs)
    have hhi' : ρ s < δ := hupper s hs
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- The Riccati input with an explicit decay exponent `γ > 0`:
`|u'(s) + 4 u(s)²| ≤ C s^{-(2+γ)}` on a tail. -/
def Sec08MomentRiccatiInputWith (u : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ (s0 C : ℝ), 0 < s0 ∧ 0 < γ ∧ 0 ≤ C ∧ ∀ s : ℝ, s0 ≤ s →
    HasDerivAt u (deriv u s) s ∧
      |deriv u s + 4 * (u s) ^ 2| ≤ C * Real.rpow s (-(2 + γ))

lemma sec08MomentRiccatiInput_of_with {u : ℝ → ℝ} {γ : ℝ}
    (hu : Sec08MomentRiccatiInputWith u γ) : Sec08MomentRiccatiInput u := by
  obtain ⟨s0, C, hs0, hγ, hC, hbound⟩ := hu
  exact ⟨s0, C, γ, hs0, hγ, hC, hbound⟩

lemma sec08_rpow_anti_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    Real.rpow y z ≤ Real.rpow x z := by
  have hz' : 0 ≤ -z := neg_nonneg.mpr hz
  have hpow : Real.rpow x (-z) ≤ Real.rpow y (-z) := Real.rpow_le_rpow hx.le hxy hz'
  change y ^ z ≤ x ^ z
  rw [← neg_neg z, Real.rpow_neg (lt_of_lt_of_le hx hxy).le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx (-z)) hpow

/-- Fast-branch rate from `Sec08MomentRiccatiInputWith u γ` when `s * u s → 0`
(manuscript line 4425): `u(s) = O(s^{-(1+γ)})`. -/
theorem sec08_riccati_fast_rate {u : ℝ → ℝ} {γ : ℝ}
    (hu : Sec08MomentRiccatiInputWith u γ)
    (htend : Tendsto (fun s : ℝ => s * u s) atTop (𝓝 0)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop, |u s| ≤ C' * Real.rpow s (-(1 + γ)) := by
  obtain ⟨s0, C, hs0, hγ, hC, hbound⟩ := hu
  let ρ : ℝ → ℝ := fun s => s * u s
  obtain ⟨s_sm, hs_sm⟩ := eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)))
  let s1 : ℝ := max (max s0 1) s_sm
  have hs1_ge0 : s0 ≤ s1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1_1 : 1 ≤ s1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1_pos : 0 < s1 := lt_of_lt_of_le zero_lt_one hs1_1
  have hrho_le : ∀ s : ℝ, s1 ≤ s → |ρ s| ≤ 1 / 8 := by
    intro s hs
    have h := hs_sm s (le_trans (le_max_right _ _) hs)
    simpa [ρ, Real.dist_eq] using h.le
  refine ⟨2 * C / (1 + γ), by positivity, eventually_atTop.2 ⟨s1, fun s hs => ?_⟩⟩
  let S : Set ℝ := {v : ℝ | s ≤ v}
  let M : ℝ := sSup ((fun v => |ρ v|) '' S)
  have hs_S : s ∈ S := Set.mem_ofPred.mpr le_rfl
  have hS_ne : ((fun v => |ρ v|) '' S).Nonempty := ⟨|ρ s|, Set.mem_image_of_mem _ hs_S⟩
  have hS_bdd : BddAbove ((fun v => |ρ v|) '' S) :=
    ⟨1 / 8, fun y ⟨v, hv, hy⟩ => hy ▸ hrho_le v (le_trans hs hv)⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (ρ s)) (le_csSup hS_bdd ⟨s, hs_S, rfl⟩)
  have hM_le : M ≤ 1 / 8 := csSup_le hS_ne (fun y ⟨v, hv, hy⟩ => hy ▸ hrho_le v (le_trans hs hv))
  have hrho_M : ∀ v : ℝ, s ≤ v → |ρ v| ≤ M := fun v hv =>
    le_csSup hS_bdd ⟨v, hv, rfl⟩
  let g : ℝ → ℝ := fun v => -4 * M ^ 2 / v - C / (1 + γ) * Real.rpow v (-(1 + γ))
  have hg_deriv : ∀ v : ℝ, s ≤ v →
      HasDerivAt g (4 * M ^ 2 / v ^ 2 + C * Real.rpow v (-(2 + γ))) v := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le hs1_pos (le_trans hs hv)
    have h1 : HasDerivAt (fun t : ℝ => -4 * M ^ 2 / t) (4 * M ^ 2 / v ^ 2) v := by
      have hi := (hasDerivAt_id v).inv hv_pos.ne'
      convert hi.const_mul (-4 * M ^ 2) using 1
      · funext t
        rw [div_eq_mul_inv]
        rfl
      · simp only [id_eq]
        ring
    have h2 : HasDerivAt (fun t : ℝ => C / (1 + γ) * Real.rpow t (-(1 + γ)))
        (-C * Real.rpow v (-(2 + γ))) v := by
      have hr := Real.hasDerivAt_rpow_const (p := -(1 + γ)) (x := v) (Or.inl hv_pos.ne')
      convert hr.const_mul (C / (1 + γ)) using 1
      have hexp : -(1 + γ) - 1 = -(2 + γ) := by ring
      rw [hexp]
      have hne : 1 + γ ≠ 0 := by linarith
      change -C * v ^ (-(2 + γ)) = (C / (1 + γ)) * (-(1 + γ) * v ^ (-(2 + γ)))
      field_simp [hne]
    convert h1.sub h2 using 1
    ring
  have hu_bound_R : ∀ v R : ℝ, s ≤ v → v ≤ R →
      |u v - u R| ≤ g R - g v := by
    intro v R hv hvR
    have hmono_pos : MonotoneOn (fun t : ℝ => g t - u t) (Set.Ici s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s)
      · intro t ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs ht)
        exact ((hg_deriv t ht).sub (hbound t ht_ge).1).continuousAt.continuousWithinAt
      · intro t ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs (interior_subset ht))
        exact ((hg_deriv t (interior_subset ht)).sub
          (hbound t ht_ge).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_s : s ≤ t := interior_subset ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs ht_s)
        have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos (le_trans hs ht_s)
        have hdt := (hg_deriv t ht_s).sub (hbound t ht_ge).1
        rw [show (fun t : ℝ => g t - u t) = g - u from rfl, hdt.deriv]
        have herr := (hbound t ht_ge).2
        have hu2_nn : 0 ≤ 4 * (u t) ^ 2 := by positivity
        have hm2_nn : 0 ≤ 4 * M ^ 2 / t ^ 2 := by positivity
        have hdu : deriv u t ≤ C * Real.rpow t (-(2 + γ)) := by
          have h1 := (abs_le.mp herr).2
          linarith
        linarith
    have hmono_neg : MonotoneOn (fun t : ℝ => g t + u t) (Set.Ici s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s)
      · intro t ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs ht)
        exact ((hg_deriv t ht).add (hbound t ht_ge).1).continuousAt.continuousWithinAt
      · intro t ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs (interior_subset ht))
        exact ((hg_deriv t (interior_subset ht)).add
          (hbound t ht_ge).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_s : s ≤ t := interior_subset ht
        have ht_ge : s0 ≤ t := le_trans hs1_ge0 (le_trans hs ht_s)
        have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos (le_trans hs ht_s)
        have hdt := (hg_deriv t ht_s).add (hbound t ht_ge).1
        rw [show (fun t : ℝ => g t + u t) = g + u from rfl, hdt.deriv]
        have herr := (hbound t ht_ge).2
        have hM' : |u t| ≤ M / t := by
          have h := hrho_M t ht_s
          rw [show ρ t = t * u t from rfl, abs_mul, abs_of_pos ht_pos] at h
          exact (le_div_iff₀ ht_pos).mpr (by linarith)
        have hu2 : 4 * (u t) ^ 2 ≤ 4 * M ^ 2 / t ^ 2 := by
          have hsq : (u t) ^ 2 ≤ (M / t) ^ 2 := by
            rw [← sq_abs (u t)]
            exact pow_le_pow_left₀ (abs_nonneg _) hM' 2
          calc 4 * (u t) ^ 2 ≤ 4 * (M / t) ^ 2 := by linarith
            _ = 4 * M ^ 2 / t ^ 2 := by ring
        have hdu : -(4 * (u t) ^ 2 + C * Real.rpow t (-(2 + γ))) ≤ deriv u t := by
          have h1 := (abs_le.mp herr).1
          linarith
        linarith
    have hm1 := hmono_pos (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr (le_trans hv hvR)) hvR
    have hm2 := hmono_neg (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr (le_trans hv hvR)) hvR
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hu_tend_zero : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 / 8 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop s1] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs1_pos ht
    have h := hrho_le t ht
    rw [show ρ t = t * u t from rfl, abs_mul, abs_of_pos ht_pos] at h
    simpa [Real.norm_eq_abs, abs_of_pos ht_pos] using (le_div_iff₀ ht_pos).mpr (by linarith)
  have hg_tend_zero : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -4 * M ^ 2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => C / (1 + γ) * Real.rpow t (-(1 + γ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 + γ)).const_mul (C / (1 + γ))
    simpa only [sub_zero] using h1.sub h2
  have hu_le_neg_g : ∀ v : ℝ, s ≤ v → |u v| ≤ -g v := by
    intro v hv
    have hlim : Tendsto (fun R : ℝ => |u v - u R|) atTop (𝓝 |u v - 0|) :=
      (tendsto_const_nhds.sub hu_tend_zero).abs
    have hlim_g : Tendsto (fun R : ℝ => g R - g v) atTop (𝓝 (0 - g v)) :=
      hg_tend_zero.sub tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto hlim hlim_g
      (eventually_ge_atTop v |>.mono fun R hR => hu_bound_R v R hv hR)
    simpa only [sub_zero, zero_sub] using hle
  have hM_bound : M ≤ 4 * M ^ 2 + C / (1 + γ) * Real.rpow s (-γ) := by
    refine csSup_le hS_ne ?_
    rintro y ⟨v, hv, rfl⟩
    have hv_pos : 0 < v := lt_of_lt_of_le hs1_pos (le_trans hs hv)
    have h1 := hu_le_neg_g v hv
    have h2 : |ρ v| ≤ v * (-g v) := by
      rw [show ρ v = v * u v from rfl, abs_mul, abs_of_pos hv_pos]
      exact mul_le_mul_of_nonneg_left h1 hv_pos.le
    have hpow : v * Real.rpow v (-(1 + γ)) = Real.rpow v (-γ) := by
      have hsum : -(1 + γ) = (-γ) + (-1) := by ring
      change v * v ^ (-(1 + γ)) = v ^ (-γ)
      rw [hsum, Real.rpow_add hv_pos, Real.rpow_neg_one]
      field_simp [hv_pos.ne']
    have hvg : v * (-g v) = 4 * M ^ 2 + C / (1 + γ) * Real.rpow v (-γ) := by
      dsimp only [g]
      calc v * -(-4 * M ^ 2 / v - C / (1 + γ) * Real.rpow v (-(1 + γ)))
          = 4 * M ^ 2 * (v / v) + C / (1 + γ) * (v * Real.rpow v (-(1 + γ))) := by ring
        _ = 4 * M ^ 2 + C / (1 + γ) * Real.rpow v (-γ) := by
          rw [div_self hv_pos.ne', mul_one, hpow]
    have hmon : Real.rpow v (-γ) ≤ Real.rpow s (-γ) :=
      sec08_rpow_anti_of_nonpos (lt_of_lt_of_le zero_lt_one (le_trans hs1_1 hs)) hv (by linarith)
    have hC1 : 0 ≤ C / (1 + γ) := by positivity
    calc |ρ v| ≤ v * (-g v) := h2
      _ = 4 * M ^ 2 + C / (1 + γ) * Real.rpow v (-γ) := hvg
      _ ≤ 4 * M ^ 2 + C / (1 + γ) * Real.rpow s (-γ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hmon hC1) _
  have hM_half : 4 * M ^ 2 ≤ (1 / 2) * M := by nlinarith
  have hM_final : M ≤ (2 * C / (1 + γ)) * Real.rpow s (-γ) := by
    have hM2 : M ≤ 2 * (C / (1 + γ) * Real.rpow s (-γ)) := by linarith
    calc M ≤ 2 * (C / (1 + γ) * Real.rpow s (-γ)) := hM2
      _ = (2 * C / (1 + γ)) * Real.rpow s (-γ) := by ring
  have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
  have hρs : |ρ s| ≤ M := hrho_M s le_rfl
  rw [show ρ s = s * u s from rfl, abs_mul, abs_of_pos hs_pos] at hρs
  have hus : |u s| ≤ ((2 * C / (1 + γ)) * Real.rpow s (-γ)) / s :=
    (le_div_iff₀ hs_pos).mpr (by linarith)
  have hpow_s : Real.rpow s (-γ) / s = Real.rpow s (-(1 + γ)) := by
    have hsum : -(1 + γ) = (-γ) + (-1) := by ring
    change s ^ (-γ) / s = s ^ (-(1 + γ))
    rw [hsum, Real.rpow_add hs_pos, Real.rpow_neg_one, div_eq_mul_inv]
  calc |u s| ≤ ((2 * C / (1 + γ)) * Real.rpow s (-γ)) / s := hus
    _ = (2 * C / (1 + γ)) * (Real.rpow s (-γ) / s) := by ring
    _ = (2 * C / (1 + γ)) * Real.rpow s (-(1 + γ)) := by rw [hpow_s]

/-- Slow-branch rate from `Sec08MomentRiccatiInputWith u γ` when `s * u s → 1/4`
(manuscript lines 4425--4432): for any `0 < δ < 1` with `δ ≤ γ`,
`|u(s) - 1/(4s)| ≤ C' s^{-(1+δ)}` eventually. -/
theorem sec08_riccati_slow_rate {u : ℝ → ℝ} {γ : ℝ}
    (hu : Sec08MomentRiccatiInputWith u γ)
    (htend : Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4)))
    {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 1) (hδγ : δ ≤ γ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop,
      |u s - 1 / (4 * s)| ≤ C' * Real.rpow s (-(1 + δ)) := by
  obtain ⟨s0, C, hs0, hγ, hC, hbound⟩ := hu
  obtain ⟨s_band, hs_band⟩ := eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds (1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)))
  let s1 : ℝ := max (max s0 1) s_band
  have hs1_ge0 : s0 ≤ s1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1_1 : 1 ≤ s1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1_pos : 0 < s1 := lt_of_lt_of_le zero_lt_one hs1_1
  have hu_band : ∀ s : ℝ, s1 ≤ s → 1 / (8 * s) ≤ u s ∧ u s ≤ 3 / (8 * s) := by
    intro s hs
    have h := hs_band s (le_trans (le_max_right _ _) hs)
    rw [Real.dist_eq, abs_lt] at h
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 8 * s)]; linarith
    · rw [le_div_iff₀ (by positivity : 0 < 8 * s)]; linarith
  let w : ℝ → ℝ := fun s => (u s)⁻¹ - 4 * s
  have hw_deriv : ∀ s : ℝ, s1 ≤ s →
      HasDerivAt w (-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2) s := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans hs1_ge0 hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have hus_pos : 0 < u s := lt_of_lt_of_le (by positivity) (hu_band s hs).1
    have hinv := (hbound s hs_ge).1.inv hus_pos.ne'
    have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    convert hinv.sub h4 using 1
    field_simp [hus_pos.ne']
    ring
  let K : ℝ := 64 * C / (1 - δ)
  have hK0 : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  let Φ : ℝ → ℝ := fun s => K * Real.rpow s (1 - δ)
  have hΦ_deriv : ∀ s : ℝ, s1 ≤ s → HasDerivAt Φ (64 * C * Real.rpow s (-δ)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have hr := Real.hasDerivAt_rpow_const (p := 1 - δ) (x := s) (Or.inl hs_pos.ne')
    convert hr.const_mul K using 1
    have hexp : (1 - δ) - 1 = -δ := by ring
    rw [hexp]
    have hne : 1 - δ ≠ 0 := by linarith
    dsimp only [K]
    change 64 * C * s.rpow (-δ) = 64 * C / (1 - δ) * ((1 - δ) * s.rpow (-δ))
    field_simp [hne]
  have hw_deriv_le : ∀ s : ℝ, s1 ≤ s →
      |-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2| ≤ 64 * C * Real.rpow s (-δ) := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans hs1_ge0 hs
    have hs_1 : 1 ≤ s := le_trans hs1_1 hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_1
    have hu_lo : 1 / (8 * s) ≤ u s := (hu_band s hs).1
    have hu_pos : 0 < u s := lt_of_lt_of_le (by positivity) hu_lo
    have husq : 1 / (64 * s ^ 2) ≤ (u s) ^ 2 := by
      calc 1 / (64 * s ^ 2) = (1 / (8 * s)) ^ 2 := by ring
        _ ≤ (u s) ^ 2 := pow_le_pow_left₀ (by positivity) hu_lo 2
    have hinv_le : ((u s) ^ 2)⁻¹ ≤ 64 * s ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_ne_zero hu_pos.ne')]
      have := mul_le_mul_of_nonneg_right husq (by positivity : 0 ≤ 64 * s ^ 2)
      simpa [mul_comm, mul_left_comm, mul_assoc, hs_pos.ne'] using this
    have herr := (hbound s hs_ge).2
    have hpow := sec08_rpow_sq_mul_neg_two_add hs_pos γ
    have hrpow : Real.rpow s (-γ) ≤ Real.rpow s (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hs_1 (by linarith)
    calc |-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2|
        = |deriv u s + 4 * (u s) ^ 2| * ((u s) ^ 2)⁻¹ := by
          rw [abs_div, abs_neg, div_eq_mul_inv, abs_of_pos (sq_pos_of_ne_zero hu_pos.ne')]
      _ ≤ (C * Real.rpow s (-(2 + γ))) * (64 * s ^ 2) :=
          mul_le_mul herr hinv_le (inv_nonneg.mpr (sq_nonneg _))
            (mul_nonneg hC (Real.rpow_nonneg hs_pos.le _))
      _ = 64 * C * (s ^ 2 * Real.rpow s (-(2 + γ))) := by ring
      _ = 64 * C * Real.rpow s (-γ) := by rw [hpow]
      _ ≤ 64 * C * Real.rpow s (-δ) := by gcongr
  have hmono_pos : MonotoneOn (fun s : ℝ => Φ s - w s) (Set.Ici s1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s1)
    · intro s hs
      exact ((hΦ_deriv s hs).sub (hw_deriv s hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hΦ_deriv s (interior_subset hs)).sub
        (hw_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_ge : s1 ≤ s := interior_subset hs
      have hdt := (hΦ_deriv s hs_ge).sub (hw_deriv s hs_ge)
      rw [show (fun x => Φ x - w x) = Φ - w from rfl, hdt.deriv]
      linarith [(abs_le.mp (hw_deriv_le s hs_ge)).2]
  have hmono_neg : MonotoneOn (fun s : ℝ => Φ s + w s) (Set.Ici s1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s1)
    · intro s hs
      exact ((hΦ_deriv s hs).add (hw_deriv s hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hΦ_deriv s (interior_subset hs)).add
        (hw_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_ge : s1 ≤ s := interior_subset hs
      have hdt := (hΦ_deriv s hs_ge).add (hw_deriv s hs_ge)
      rw [show (fun x => Φ x + w x) = Φ + w from rfl, hdt.deriv]
      linarith [(abs_le.mp (hw_deriv_le s hs_ge)).1]
  have hw_bound : ∀ s : ℝ, s1 ≤ s → |w s| ≤ (|w s1| + K) * Real.rpow s (1 - δ) := by
    intro s hs
    have hs_1 : 1 ≤ s := le_trans hs1_1 hs
    have h1 := hmono_pos (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have h2 := hmono_neg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hΦ_s1 : 0 ≤ Φ s1 := by
      dsimp only [Φ]
      exact mul_nonneg hK0 (Real.rpow_nonneg hs1_pos.le _)
    have hw_abs : |w s| ≤ |w s1| + Φ s := by
      rw [abs_le]
      have hws1 := abs_le.mp (le_refl |w s1|)
      exact ⟨by linarith, by linarith⟩
    have hrpow1 : 1 ≤ Real.rpow s (1 - δ) :=
      Real.one_le_rpow hs_1 (by linarith)
    calc |w s| ≤ |w s1| + K * Real.rpow s (1 - δ) := hw_abs
      _ ≤ |w s1| * Real.rpow s (1 - δ) + K * Real.rpow s (1 - δ) := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hrpow1
      _ = (|w s1| + K) * Real.rpow s (1 - δ) := by ring
  refine ⟨(|w s1| + K) * 3 / 32, by positivity, eventually_atTop.2 ⟨s1, fun s hs => ?_⟩⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
  have hu_pos : 0 < u s := lt_of_lt_of_le (by positivity) (hu_band s hs).1
  have hu_hi : u s ≤ 3 / (8 * s) := (hu_band s hs).2
  have hid : u s - 1 / (4 * s) = -u s * w s / (4 * s) := by
    dsimp only [w]
    field_simp [hu_pos.ne', hs_pos.ne']
    ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos hu_pos, abs_of_pos (by positivity : 0 < 4 * s)]
  have hpow_s : Real.rpow s (1 - δ) / s ^ 2 = Real.rpow s (-(1 + δ)) := by
    have hsum : -(1 + δ) = (1 - δ) + (-2) := by ring
    change s ^ (1 - δ) / s ^ 2 = s ^ (-(1 + δ))
    rw [hsum, Real.rpow_add hs_pos]
    have hm2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
    rw [hm2, div_eq_mul_inv]
  calc u s * |w s| / (4 * s)
      ≤ (3 / (8 * s)) * ((|w s1| + K) * Real.rpow s (1 - δ)) / (4 * s) := by
        gcongr
        exact hw_bound s hs
    _ = ((|w s1| + K) * 3 / 32) * (Real.rpow s (1 - δ) / s ^ 2) := by ring
    _ = ((|w s1| + K) * 3 / 32) * Real.rpow s (-(1 + δ)) := by rw [hpow_s]

/-- When `1 < γ` in `Sec08MomentRiccatiInputWith u γ` on the slow branch `s * u s → 1/4`, the
rate improves to `|u(s) - 1/(4s)| ≤ C' s^{-2}`. -/
theorem sec08_riccati_slow_rate_gt_one {u : ℝ → ℝ} {γ : ℝ}
    (hu : Sec08MomentRiccatiInputWith u γ)
    (htend : Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4)))
    (hγ1 : 1 < γ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop,
      |u s - 1 / (4 * s)| ≤ C' * Real.rpow s (-2) := by
  obtain ⟨s0, C, hs0, hγ, hC, hbound⟩ := hu
  obtain ⟨s_band, hs_band⟩ := eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds (1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)))
  let s1 : ℝ := max (max s0 1) s_band
  have hs1_ge0 : s0 ≤ s1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1_1 : 1 ≤ s1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1_pos : 0 < s1 := lt_of_lt_of_le zero_lt_one hs1_1
  have hu_band : ∀ s : ℝ, s1 ≤ s → 1 / (8 * s) ≤ u s ∧ u s ≤ 3 / (8 * s) := by
    intro s hs
    have h := hs_band s (le_trans (le_max_right _ _) hs)
    rw [Real.dist_eq, abs_lt] at h
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 8 * s)]; linarith
    · rw [le_div_iff₀ (by positivity : 0 < 8 * s)]; linarith
  let w : ℝ → ℝ := fun s => (u s)⁻¹ - 4 * s
  have hw_deriv : ∀ s : ℝ, s1 ≤ s →
      HasDerivAt w (-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2) s := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans hs1_ge0 hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have hus_pos : 0 < u s := lt_of_lt_of_le (by positivity) (hu_band s hs).1
    have hinv := (hbound s hs_ge).1.inv hus_pos.ne'
    have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    convert hinv.sub h4 using 1
    field_simp [hus_pos.ne']
    ring
  let K : ℝ := 64 * C / (γ - 1)
  have hK0 : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  let Φ : ℝ → ℝ := fun s => -K * Real.rpow s (1 - γ)
  have hΦ_deriv : ∀ s : ℝ, s1 ≤ s → HasDerivAt Φ (64 * C * Real.rpow s (-γ)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have hr := Real.hasDerivAt_rpow_const (p := 1 - γ) (x := s) (Or.inl hs_pos.ne')
    convert hr.const_mul (-K) using 1
    have hexp : (1 - γ) - 1 = -γ := by ring
    rw [hexp]
    have hne : γ - 1 ≠ 0 := by linarith
    dsimp only [K]
    change 64 * C * s.rpow (-γ) = -(64 * C / (γ - 1)) * ((1 - γ) * s.rpow (-γ))
    field_simp [hne]
    ring
  have hw_deriv_le : ∀ s : ℝ, s1 ≤ s →
      |-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2| ≤ 64 * C * Real.rpow s (-γ) := by
    intro s hs
    have hs_ge : s0 ≤ s := le_trans hs1_ge0 hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have hu_lo : 1 / (8 * s) ≤ u s := (hu_band s hs).1
    have hu_pos : 0 < u s := lt_of_lt_of_le (by positivity) hu_lo
    have husq : 1 / (64 * s ^ 2) ≤ (u s) ^ 2 := by
      calc 1 / (64 * s ^ 2) = (1 / (8 * s)) ^ 2 := by ring
        _ ≤ (u s) ^ 2 := pow_le_pow_left₀ (by positivity) hu_lo 2
    have hinv_le : ((u s) ^ 2)⁻¹ ≤ 64 * s ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_ne_zero hu_pos.ne')]
      have := mul_le_mul_of_nonneg_right husq (by positivity : 0 ≤ 64 * s ^ 2)
      simpa [mul_comm, mul_left_comm, mul_assoc, hs_pos.ne'] using this
    have herr := (hbound s hs_ge).2
    have hpow := sec08_rpow_sq_mul_neg_two_add hs_pos γ
    calc |-(deriv u s + 4 * (u s) ^ 2) / (u s) ^ 2|
        = |deriv u s + 4 * (u s) ^ 2| * ((u s) ^ 2)⁻¹ := by
          rw [abs_div, abs_neg, div_eq_mul_inv, abs_of_pos (sq_pos_of_ne_zero hu_pos.ne')]
      _ ≤ (C * Real.rpow s (-(2 + γ))) * (64 * s ^ 2) :=
          mul_le_mul herr hinv_le (inv_nonneg.mpr (sq_nonneg _))
            (mul_nonneg hC (Real.rpow_nonneg hs_pos.le _))
      _ = 64 * C * Real.rpow s (-γ) := by rw [← hpow]; ring
  have hmono_pos : MonotoneOn (fun s : ℝ => Φ s - w s) (Set.Ici s1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s1)
    · intro s hs
      exact ((hΦ_deriv s hs).sub (hw_deriv s hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hΦ_deriv s (interior_subset hs)).sub
        (hw_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_ge : s1 ≤ s := interior_subset hs
      have hdt := (hΦ_deriv s hs_ge).sub (hw_deriv s hs_ge)
      rw [show (fun x => Φ x - w x) = Φ - w from rfl, hdt.deriv]
      linarith [(abs_le.mp (hw_deriv_le s hs_ge)).2]
  have hmono_neg : MonotoneOn (fun s : ℝ => Φ s + w s) (Set.Ici s1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s1)
    · intro s hs
      exact ((hΦ_deriv s hs).add (hw_deriv s hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hΦ_deriv s (interior_subset hs)).add
        (hw_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_ge : s1 ≤ s := interior_subset hs
      have hdt := (hΦ_deriv s hs_ge).add (hw_deriv s hs_ge)
      rw [show (fun x => Φ x + w x) = Φ + w from rfl, hdt.deriv]
      linarith [(abs_le.mp (hw_deriv_le s hs_ge)).1]
  let M : ℝ := |w s1| + K * Real.rpow s1 (1 - γ)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ K * Real.rpow s1 (1 - γ) := mul_nonneg hK0 (Real.rpow_nonneg hs1_pos.le _)
    linarith [abs_nonneg (w s1)]
  have hw_bound : ∀ s : ℝ, s1 ≤ s → |w s| ≤ M := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
    have h1 := hmono_pos (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have h2 := hmono_neg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hΦ_le : Φ s ≤ 0 := by
      dsimp only [Φ]
      have : 0 ≤ K * Real.rpow s (1 - γ) := mul_nonneg hK0 (Real.rpow_nonneg hs_pos.le _)
      linarith
    have hΦ_s1 : Φ s1 = -K * Real.rpow s1 (1 - γ) := rfl
    rw [abs_le]
    have hw1 := abs_le.mp (le_refl |w s1|)
    exact ⟨by dsimp only [M]; linarith, by dsimp only [M]; linarith⟩
  refine ⟨M * 3 / 32, by positivity, eventually_atTop.2 ⟨s1, fun s hs => ?_⟩⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs
  have hu_pos : 0 < u s := lt_of_lt_of_le (by positivity) (hu_band s hs).1
  have hu_hi : u s ≤ 3 / (8 * s) := (hu_band s hs).2
  have hid : u s - 1 / (4 * s) = -u s * w s / (4 * s) := by
    dsimp only [w]
    field_simp [hu_pos.ne', hs_pos.ne']
    ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos hu_pos, abs_of_pos (by positivity : 0 < 4 * s)]
  have hm2 : s⁻¹ * s⁻¹ = Real.rpow s (-2 : ℝ) := by
    change s⁻¹ * s⁻¹ = s ^ (-2 : ℝ)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
      Real.rpow_natCast]
    ring
  calc u s * |w s| / (4 * s)
      ≤ (3 / (8 * s)) * M / (4 * s) := by
        gcongr
        exact hw_bound s hs
    _ = (M * 3 / 32) * (s⁻¹ * s⁻¹) := by ring
    _ = (M * 3 / 32) * Real.rpow s (-2) := by rw [hm2]

/-! ## Unconditional entropy-drop grid iteration and logarithmic bounds -/

/-- Exact telescoping identity for step-2 differences on an integer interval `Icc a b`. -/
lemma sec08_telescoping_diff (d : ℕ → ℝ) {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (d (j - 1) - d (j + 1)) =
      d (a - 1) + d a - d b - d (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      ring
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
      ring

/-- Upper bound for the telescoping sum of step-2 differences of a nonnegative antitone
sequence. -/
lemma sec08_telescoping_diff_le (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb0 : 0 ≤ d b) (hb1 : 0 ≤ d (b + 1)) (ha_anti : d a ≤ d (a - 1)) :
    ∑ j ∈ Finset.Icc a b, (d (j - 1) - d (j + 1)) ≤ 2 * d (a - 1) := by
  rw [sec08_telescoping_diff d ha hab]
  linarith

/-- One-step grid improvement for a nonnegative antitone function satisfying
`D s ≤ C_B s^{-B} + C_q (D (s - h) - D (s + h))^q` (`0 < q < 1`): an `O(s^{-b})` bound
improves to `O(s^{-min B (q (b + 1))})`. -/
lemma sec08_grid_step_upper {D : ℝ → ℝ} {h s0 C_B C_q B q C_b b : ℝ}
    (hh : 0 < h) (hq0 : 0 < q) (hq1 : q < 1)
    (hCB : 0 ≤ C_B) (hCq : 0 ≤ C_q) (hB : 0 < B) (hCb : 0 ≤ C_b) (hb : 0 ≤ b)
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hbud : ∀ s : ℝ, s0 + h ≤ s →
      D s ≤ C_B * Real.rpow s (-B) +
        C_q * Real.rpow (max 0 (D (s - h) - D (s + h))) q)
    (hprev : ∀ᶠ s : ℝ in atTop, D s ≤ C_b * Real.rpow s (-b)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop,
      D s ≤ C' * Real.rpow s (-min B (q * (b + 1))) := by
  let b' : ℝ := min B (q * (b + 1))
  have hb'0 : 0 ≤ b' := le_min hB.le (by positivity)
  obtain ⟨s_prev, hs_prev⟩ := eventually_atTop.1 hprev
  let S₀ : ℝ := max (max s0 s_prev) (max 1 h)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (S₀ / h + 4)
  have hN₀_ge4 : 4 ≤ N₀ := by
    have : 4 ≤ S₀ / h + 4 := by
      have : 0 ≤ S₀ / h := div_nonneg
        (le_trans (le_max_left 1 h |>.trans' (by norm_num)) (le_max_right _ _)) hh.le
      linarith
    exact_mod_cast (by linarith : (4 : ℝ) ≤ (N₀ : ℝ))
  have hS₀_le : ∀ n : ℕ, N₀ ≤ n → S₀ + 2 * h ≤ (n : ℝ) * h := by
    intro n hn
    have h1 : S₀ / h + 4 < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
    have h2 : S₀ + 4 * h < (n : ℝ) * h := by
      have := mul_lt_mul_of_pos_right h1 hh
      rwa [add_mul, div_mul_cancel₀ _ hh.ne'] at this
    linarith
  let d : ℕ → ℝ := fun n => D ((n : ℝ) * h)
  let C_2 : ℝ := 2 * C_q * Real.rpow (2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
    Real.rpow (2 * h) (b + 1)) q
  have hC2_base_nn : 0 ≤ 2 * Real.rpow 2 b * C_b * Real.rpow h (-b) * Real.rpow (2 * h) (b + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      hCb) (Real.rpow_nonneg hh.le _)) (Real.rpow_nonneg (by positivity) _)
  have hC2_0 : 0 ≤ C_2 := mul_nonneg (by positivity) (Real.rpow_nonneg hC2_base_nn q)
  let C_max : ℝ := max (Real.rpow 2 (B + 1) * C_B) C_2
  have hCmax_0 : 0 ≤ C_max := le_max_of_le_right hC2_0
  have hgrid : ∀ m : ℕ, N₀ + 1 ≤ m →
      d (2 * m) ≤ C_max * Real.rpow ((2 * m : ℝ) * h) (-b') := by
    intro m hm
    have hm4 : 4 ≤ m := by omega
    have hm1_ge : N₀ ≤ m - 1 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2mh_ge : S₀ + 2 * h ≤ (2 * m : ℝ) * h := by
      have := hS₀_le m (by omega)
      nlinarith
    have h2mh_ge1 : 1 ≤ (2 * m : ℝ) * h := by
      have : S₀ ≥ 1 := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    by_cases hcase : d (2 * m) ≤ Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B)
    · have hrpow : Real.rpow ((2 * m : ℝ) * h) (-B) ≤ Real.rpow ((2 * m : ℝ) * h) (-b') :=
        Real.rpow_le_rpow_of_exponent_le h2mh_ge1 (by linarith [min_le_left B (q * (b + 1))])
      have hC_le : Real.rpow 2 (B + 1) * C_B ≤ C_max := le_max_left _ _
      calc d (2 * m)
          ≤ Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) := hcase
        _ ≤ C_max * Real.rpow ((2 * m : ℝ) * h) (-B) :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (by positivity) _)
        _ ≤ C_max * Real.rpow ((2 * m : ℝ) * h) (-b') :=
            mul_le_mul_of_nonneg_left hrpow hCmax_0
    · push Not at hcase
      have hB2_nn : 0 ≤ Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCB)
          (Real.rpow_nonneg (by positivity) _)
      have hd2m_pos : 0 < d (2 * m) := lt_of_le_of_lt hB2_nn hcase
      have hCq_pos : 0 < C_q := by
        by_contra hCq0
        have hCq_eq : C_q = 0 := le_antisymm (le_of_not_gt hCq0) hCq
        have hm_ge : s0 + h ≤ (2 * m : ℝ) * h := by
          have : s0 ≤ S₀ := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        have hbm := hbud ((2 * m : ℝ) * h) hm_ge
        rw [hCq_eq, zero_mul, add_zero] at hbm
        have hbm' : d (2 * m) ≤ C_B * Real.rpow ((2 * m : ℝ) * h) (-B) := by
          dsimp only [d]
          rwa [show ((2 * m : ℕ) : ℝ) * h = (2 * (m : ℝ)) * h by push_cast; ring]
        have h1 : 1 ≤ Real.rpow 2 (B + 1) := Real.one_le_rpow (by norm_num) (by linarith)
        have hCB_le : C_B * Real.rpow ((2 * m : ℝ) * h) (-B) ≤
            Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) := by
          have : 0 ≤ C_B * Real.rpow ((2 * m : ℝ) * h) (-B) :=
            mul_nonneg hCB (Real.rpow_nonneg (by positivity) _)
          nlinarith
        have : d (2 * m) ≤ Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) :=
          le_trans hbm' hCB_le
        linarith
      have hterm : ∀ j ∈ Finset.Icc m (2 * m),
          Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) ≤ d (j - 1) - d (j + 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj_ge_s0h : s0 + h ≤ (j : ℝ) * h := by
          have h1 : S₀ + 2 * h ≤ (m : ℝ) * h := hS₀_le m (by omega)
          have h2 : (m : ℝ) * h ≤ (j : ℝ) * h := by gcongr; exact_mod_cast hj.1
          have h3 : s0 ≤ S₀ := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        have hj_sub_ge : s0 ≤ ((j - 1 : ℕ) : ℝ) * h := by
          have hcast : ((j - 1 : ℕ) : ℝ) * h = (j : ℝ) * h - h := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            ring
          linarith
        have hj_add_ge : s0 ≤ ((j + 1 : ℕ) : ℝ) * h := by
          have hcast : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by
            push_cast
            ring
          linarith
        have hdiff_nn : 0 ≤ d (j - 1) - d (j + 1) := by
          have hcast1 : ((j - 1 : ℕ) : ℝ) * h = (j : ℝ) * h - h := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
          have hcast2 : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
          have hle : d (j + 1) ≤ d (j - 1) := by
            dsimp only [d]
            rw [hcast1, hcast2]
            exact hDanti ((j : ℝ) * h - h) ((j : ℝ) * h + h) (by linarith) (by linarith)
          linarith
        have hmax_eq : max 0 (D ((j : ℝ) * h - h) - D ((j : ℝ) * h + h)) =
            d (j - 1) - d (j + 1) := by
          have hcast1 : ((j - 1 : ℕ) : ℝ) * h = (j : ℝ) * h - h := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
          have hcast2 : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
          have hdiff_nn' : 0 ≤ D ((j : ℝ) * h - h) - D ((j : ℝ) * h + h) := by
            dsimp only [d] at hdiff_nn
            rwa [hcast1, hcast2] at hdiff_nn
          have hmax' : max 0 (D ((j : ℝ) * h - h) - D ((j : ℝ) * h + h)) =
              D ((j : ℝ) * h - h) - D ((j : ℝ) * h + h) := max_eq_right hdiff_nn'
          rw [hmax']
          dsimp only [d]
          rw [hcast1, hcast2]
        have hbj := hbud ((j : ℝ) * h) hj_ge_s0h
        rw [hmax_eq] at hbj
        have hd_j_ge : d (2 * m) ≤ d j := by
          dsimp only [d]
          rw [show ((2 * m : ℕ) : ℝ) * h = (2 * (m : ℝ)) * h by push_cast; ring]
          apply hDanti ((j : ℝ) * h) ((2 * m : ℝ) * h) (by linarith)
          gcongr
          exact_mod_cast hj.2
        have hm_pos' : 0 < (m : ℝ) * h := mul_pos hm_pos hh
        have hCB_half : C_B * Real.rpow ((j : ℝ) * h) (-B) ≤ d (2 * m) / 2 := by
          have hr1 : Real.rpow ((j : ℝ) * h) (-B) ≤ Real.rpow ((m : ℝ) * h) (-B) :=
            sec08_rpow_anti_of_nonpos hm_pos' (by gcongr; exact_mod_cast hj.1)
              (by linarith)
          have hr2 : Real.rpow ((m : ℝ) * h) (-B) =
              Real.rpow 2 B * Real.rpow ((2 * m : ℝ) * h) (-B) := by
            have h2m : (2 * m : ℝ) * h = 2 * ((m : ℝ) * h) := by ring
            have hmul2 : Real.rpow ((2 * m : ℝ) * h) (-B) =
                Real.rpow 2 (-B) * Real.rpow ((m : ℝ) * h) (-B) := by
              rw [h2m]
              exact Real.mul_rpow (by norm_num) hm_pos'.le
            have hinv2 : Real.rpow 2 (-B) = (Real.rpow 2 B)⁻¹ :=
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) B
            have h2B : Real.rpow 2 B * (Real.rpow 2 B)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) B).ne'
            rw [hmul2, hinv2, ← mul_assoc, h2B, one_mul]
          have h2B_le : Real.rpow 2 B ≤ Real.rpow 2 (B + 1) / 2 := by
            have hadd : Real.rpow 2 (B + 1) = Real.rpow 2 B * 2 := by
              change (2 : ℝ) ^ (B + 1) = (2 : ℝ) ^ B * 2
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            linarith
          have h2m_rpow_nn : 0 ≤ Real.rpow ((2 * m : ℝ) * h) (-B) :=
            Real.rpow_nonneg (by positivity) _
          calc C_B * Real.rpow ((j : ℝ) * h) (-B)
              ≤ C_B * Real.rpow ((m : ℝ) * h) (-B) :=
                mul_le_mul_of_nonneg_left hr1 hCB
            _ = Real.rpow 2 B * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) := by rw [hr2]; ring
            _ ≤ (Real.rpow 2 (B + 1) / 2) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2B_le hCB) h2m_rpow_nn
            _ = (Real.rpow 2 (B + 1) * C_B * Real.rpow ((2 * m : ℝ) * h) (-B)) / 2 := by ring
            _ ≤ d (2 * m) / 2 := by linarith
        have hCq_ge : d (2 * m) / (2 * C_q) ≤ Real.rpow (d (j - 1) - d (j + 1)) q := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hpow_le := Real.rpow_le_rpow (by positivity) hCq_ge (by positivity : 0 ≤ 1 / q)
        change (d (2 * m) / (2 * C_q)) ^ (1 / q) ≤ ((d (j - 1) - d (j + 1)) ^ q) ^ (1 / q)
          at hpow_le
        rw [← Real.rpow_mul hdiff_nn, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow_le
        exact hpow_le
      have hsum_lo : (m : ℝ) * Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) ≤
          ∑ j ∈ Finset.Icc m (2 * m), (d (j - 1) - d (j + 1)) := by
        have hcard : (m : ℝ) ≤ (Finset.Icc m (2 * m)).card := by
          rw [Nat.card_Icc]
          have : m ≤ 2 * m + 1 - m := by omega
          exact_mod_cast this
        have hqpow_nn : 0 ≤ Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) :=
          Real.rpow_nonneg (by positivity) _
        calc (m : ℝ) * Real.rpow (d (2 * m) / (2 * C_q)) (1 / q)
            ≤ ((Finset.Icc m (2 * m)).card : ℝ) * Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) :=
              mul_le_mul_of_nonneg_right hcard hqpow_nn
          _ = ∑ _j ∈ Finset.Icc m (2 * m), Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Icc m (2 * m), (d (j - 1) - d (j + 1)) :=
              Finset.sum_le_sum hterm
      have hsum_hi : ∑ j ∈ Finset.Icc m (2 * m), (d (j - 1) - d (j + 1)) ≤ 2 * d (m - 1) := by
        have hs0_le : s0 ≤ S₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        have hm1_ge_s0 : s0 ≤ ((m - 1 : ℕ) : ℝ) * h := by
          have := hS₀_le (m - 1) hm1_ge
          linarith
        have h2m_ge_s0 : s0 ≤ ((2 * m : ℕ) : ℝ) * h := by
          have : ((m - 1 : ℕ) : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : m - 1 ≤ 2 * m)
          have := mul_le_mul_of_nonneg_right this hh.le
          linarith
        have h2m1_ge_s0 : s0 ≤ ((2 * m + 1 : ℕ) : ℝ) * h := by
          have : ((m - 1 : ℕ) : ℝ) ≤ (2 * m + 1 : ℕ) := by
            exact_mod_cast (by omega : m - 1 ≤ 2 * m + 1)
          have := mul_le_mul_of_nonneg_right this hh.le
          linarith
        refine sec08_telescoping_diff_le d (by omega) (by omega)
          (hD0 _ h2m_ge_s0) (hD0 _ h2m1_ge_s0) ?_
        dsimp only [d]
        apply hDanti _ _ hm1_ge_s0
        have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
        exact mul_le_mul_of_nonneg_right this hh.le
      have hm1_ge_sprev : s_prev ≤ ((m - 1 : ℕ) : ℝ) * h := by
        have hsp_le : s_prev ≤ S₀ := le_trans (le_max_right _ _) (le_max_left _ _)
        have := hS₀_le (m - 1) hm1_ge
        linarith
      have hd_prev : d (m - 1) ≤ C_b * Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-b) :=
        hs_prev _ hm1_ge_sprev
      have hm1_cast : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith
      have hm1_pos : 0 < ((m - 1 : ℕ) : ℝ) * h := by
        have : (0 : ℝ) < (m : ℝ) / 2 := by positivity
        nlinarith
      have hm1_rpow : Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-b) ≤
          Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b) := by
        have hle1 : ((m : ℝ) / 2) * h ≤ ((m - 1 : ℕ) : ℝ) * h := by nlinarith
        have h1 : Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-b) ≤
            Real.rpow (((m : ℝ) / 2) * h) (-b) :=
          sec08_rpow_anti_of_nonpos (by positivity) hle1 (by linarith)
        have hsplit : ((m : ℝ) / 2) * h = ((m : ℝ) * h) * (2 : ℝ)⁻¹ := by ring
        have h2 : Real.rpow (((m : ℝ) / 2) * h) (-b) =
            Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b) := by
          rw [hsplit]
          change (((m : ℝ) * h) * (2 : ℝ)⁻¹) ^ (-b) = (2 : ℝ) ^ b * h ^ (-b) * (m : ℝ) ^ (-b)
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hh.le,
            Real.inv_rpow (by norm_num),
            show ((2 : ℝ) ^ (-b))⁻¹ = (2 : ℝ) ^ b by rw [Real.rpow_neg (by norm_num), inv_inv]]
          ring
        exact h1.trans_eq h2
      have hpow_m : Real.rpow (m : ℝ) (-b) / (m : ℝ) = Real.rpow (m : ℝ) (-(b + 1)) := by
        have hsum : -(b + 1) = (-b) + (-1) := by ring
        change (m : ℝ) ^ (-b) / (m : ℝ) = (m : ℝ) ^ (-(b + 1))
        rw [hsum, Real.rpow_add hm_pos, Real.rpow_neg_one, div_eq_mul_inv]
      have hm_eq : (m : ℝ) = ((2 * m : ℝ) * h) / (2 * h) := by field_simp [hh.ne']
      have hpow_2mh : Real.rpow (m : ℝ) (-(b + 1)) =
          Real.rpow (2 * h) (b + 1) * Real.rpow ((2 * m : ℝ) * h) (-(b + 1)) := by
        change (m : ℝ) ^ (-(b + 1)) = (2 * h) ^ (b + 1) * ((2 * m : ℝ) * h) ^ (-(b + 1))
        conv_lhs =>
          rw [hm_eq, div_eq_mul_inv,
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            show ((2 * h) ^ (-(b + 1)))⁻¹ = (2 * h) ^ (b + 1) by
              rw [Real.rpow_neg (by positivity), inv_inv]]
        ring
      have hq_base : Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) ≤
          (2 * Real.rpow 2 b * C_b * Real.rpow h (-b) * Real.rpow (2 * h) (b + 1)) *
            Real.rpow ((2 * m : ℝ) * h) (-(b + 1)) := by
        have h1 : (m : ℝ) * Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) ≤
            2 * C_b * (Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b)) := by
          calc (m : ℝ) * Real.rpow (d (2 * m) / (2 * C_q)) (1 / q)
              ≤ 2 * d (m - 1) := le_trans hsum_lo hsum_hi
            _ ≤ 2 * (C_b * Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-b)) := by gcongr
            _ ≤ 2 * (C_b * (Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b))) := by
                gcongr
            _ = 2 * C_b * (Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b)) := by ring
        have h2 : Real.rpow (d (2 * m) / (2 * C_q)) (1 / q) ≤
            (2 * C_b * (Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b))) / (m : ℝ) :=
          (le_div_iff₀ hm_pos).mpr (by linarith [h1])
        have h3 : (2 * C_b * (Real.rpow 2 b * Real.rpow h (-b) * Real.rpow (m : ℝ) (-b))) /
            (m : ℝ) = 2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
              (Real.rpow (m : ℝ) (-b) / (m : ℝ)) := by ring
        rw [h3, hpow_m, hpow_2mh] at h2
        linarith
      have hq_base_nn : 0 ≤ (2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
          Real.rpow (2 * h) (b + 1)) * Real.rpow ((2 * m : ℝ) * h) (-(b + 1)) :=
        mul_nonneg hC2_base_nn (Real.rpow_nonneg (by positivity) _)
      have hq_raise_0 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hq_base hq0.le
      have hq_lhs : Real.rpow (Real.rpow (d (2 * m) / (2 * C_q)) (1 / q)) q =
          d (2 * m) / (2 * C_q) := by
        change ((d (2 * m) / (2 * C_q)) ^ (1 / q)) ^ q = d (2 * m) / (2 * C_q)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hprod : Real.rpow ((2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
          Real.rpow (2 * h) (b + 1)) * Real.rpow ((2 * m : ℝ) * h) (-(b + 1))) q =
          Real.rpow (2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
            Real.rpow (2 * h) (b + 1)) q *
            Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) := by
        let A : ℝ := 2 * Real.rpow 2 b * C_b * Real.rpow h (-b) * Real.rpow (2 * h) (b + 1)
        have hA : 0 ≤ A := hC2_base_nn
        change (A * ((2 * m : ℝ) * h) ^ (-(b + 1))) ^ q =
          A ^ q * ((2 * m : ℝ) * h) ^ (-(q * (b + 1)))
        rw [Real.mul_rpow hA (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      have hq_raise : d (2 * m) / (2 * C_q) ≤
          Real.rpow (2 * Real.rpow 2 b * C_b * Real.rpow h (-b) *
            Real.rpow (2 * h) (b + 1)) q *
            Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) := by
        rw [← hprod, ← hq_lhs]
        exact hq_raise_0
      have hd_le_C2 : d (2 * m) ≤ C_2 * Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) := by
        have h1 := mul_le_mul_of_nonneg_left hq_raise (by positivity : 0 ≤ 2 * C_q)
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        simpa [C_2, mul_assoc] using h1
      have hrpow_b' : Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) ≤
          Real.rpow ((2 * m : ℝ) * h) (-b') :=
        Real.rpow_le_rpow_of_exponent_le h2mh_ge1 (by linarith [min_le_right B (q * (b + 1))])
      have hC2_le : C_2 ≤ C_max := le_max_right _ _
      calc d (2 * m)
          ≤ C_2 * Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) := hd_le_C2
        _ ≤ C_max * Real.rpow ((2 * m : ℝ) * h) (-(q * (b + 1))) :=
            mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg (by positivity) _)
        _ ≤ C_max * Real.rpow ((2 * m : ℝ) * h) (-b') :=
            mul_le_mul_of_nonneg_left hrpow_b' hCmax_0
  refine ⟨C_max * Real.rpow 2 b', mul_nonneg hCmax_0 (Real.rpow_nonneg (by norm_num) _), ?_⟩
  refine eventually_atTop.2 ⟨((2 * (N₀ + 2) : ℕ) : ℝ) * h, fun s hs => ?_⟩
  have hs0_le : s0 ≤ s := by
    have h1 : s0 ≤ S₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : S₀ + 2 * h ≤ ((2 * (N₀ + 2) : ℕ) : ℝ) * h := by
      have := hS₀_le N₀ le_rfl
      have hcast : ((2 * (N₀ + 2) : ℕ) : ℝ) = 2 * (N₀ : ℝ) + 4 := by push_cast; ring
      nlinarith
    linarith
  let k : ℕ := Nat.floor (s / h)
  have hk_ge : 2 * (N₀ + 2) ≤ k := by
    apply Nat.le_floor
    rw [le_div_iff₀ hh]
    exact hs
  have hk_le_s : (k : ℝ) * h ≤ s := by
    have h1 : (k : ℝ) ≤ s / h := Nat.floor_le (by
      have hs_pos : 0 ≤ s := by
        have h1 : (1 : ℝ) ≤ S₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        have := hS₀_le N₀ le_rfl
        have hcast : ((2 * (N₀ + 2) : ℕ) : ℝ) ≥ (N₀ : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      exact div_nonneg hs_pos hh.le)
    exact (le_div_iff₀ hh).mp h1
  have hs_lt_k1 : s < ((k + 1 : ℕ) : ℝ) * h := by
    have h1 : s / h < (k + 1 : ℝ) := Nat.lt_floor_add_one (s / h)
    have h2 : s < (k + 1 : ℝ) * h := (div_lt_iff₀ hh).mp h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  let m : ℕ := k / 2
  have hm_ge : N₀ + 1 ≤ m := by omega
  have h2m_le_k : 2 * m ≤ k := by omega
  have hk1_le_4m : k + 1 ≤ 4 * m := by omega
  have h2mh_le_s : ((2 * m : ℕ) : ℝ) * h ≤ s := by
    have : ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2m_le_k
    nlinarith
  have h2mh_ge_s0 : s0 ≤ ((2 * m : ℕ) : ℝ) * h := by
    have hs0_le' : s0 ≤ S₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 := hS₀_le m (by omega)
    have h2 : (m : ℝ) * h ≤ ((2 * m : ℕ) : ℝ) * h := by
      have : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m)
      exact mul_le_mul_of_nonneg_right this hh.le
    linarith
  have hs_le_4mh : s ≤ 2 * (((2 * m : ℕ) : ℝ) * h) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast hk1_le_4m
    have hcast2 : ((4 * m : ℕ) : ℝ) * h = 2 * (((2 * m : ℕ) : ℝ) * h) := by push_cast; ring
    nlinarith
  have hD_le_d : D s ≤ d (2 * m) := hDanti _ s h2mh_ge_s0 h2mh_le_s
  have hd_le := hgrid m hm_ge
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) * h := by
      have hm_pos : 0 < m := by omega
      positivity
    linarith
  have hrpow_s : Real.rpow (((2 * m : ℕ) : ℝ) * h) (-b') ≤
      Real.rpow 2 b' * Real.rpow s (-b') := by
    have h2mh_pos : 0 < ((2 * m : ℕ) : ℝ) * h := by
      have hm_pos : 0 < m := by omega
      positivity
    have hle1 : s / 2 ≤ ((2 * m : ℕ) : ℝ) * h := by linarith
    have h1 : Real.rpow (((2 * m : ℕ) : ℝ) * h) (-b') ≤ Real.rpow (s / 2) (-b') :=
      sec08_rpow_anti_of_nonpos (by positivity) hle1 (by linarith)
    have hsplit : Real.rpow (s / 2) (-b') = Real.rpow 2 b' * Real.rpow s (-b') := by
      change (s / 2) ^ (-b') = (2 : ℝ) ^ b' * s ^ (-b')
      rw [div_eq_mul_inv, Real.mul_rpow hs_pos.le (by positivity), Real.inv_rpow (by norm_num),
        show ((2 : ℝ) ^ (-b'))⁻¹ = (2 : ℝ) ^ b' by rw [Real.rpow_neg (by norm_num), inv_inv]]
      ring
    exact h1.trans_eq hsplit
  have hgrid' : d (2 * m) ≤ C_max * Real.rpow (((2 * m : ℕ) : ℝ) * h) (-b') := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hd_le
  calc D s ≤ d (2 * m) := hD_le_d
    _ ≤ C_max * Real.rpow (((2 * m : ℕ) : ℝ) * h) (-b') := hgrid'
    _ ≤ C_max * (Real.rpow 2 b' * Real.rpow s (-b')) :=
        mul_le_mul_of_nonneg_left hrpow_s hCmax_0
    _ = (C_max * Real.rpow 2 b') * Real.rpow s (-b') := by ring

/-- Coarse entropy decay from `D(s) ≤ C_β (D(s - h) - D(s + h))^β` (`0 < β < 1`, manuscript
lines 3888--3897): for every `ε > 0`, `D(s) = O_ε(s^{-(β/(1-β)) + ε})`. -/
theorem sec08_coarse_entropy_decay {D : ℝ → ℝ} {h s0 Cβ β : ℝ}
    (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) (hCβ : 0 ≤ Cβ)
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hbud : ∀ s : ℝ, s0 + h ≤ s →
      D s ≤ Cβ * Real.rpow (max 0 (D (s - h) - D (s + h))) β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
      D s ≤ C * Real.rpow s (-(β / (1 - β)) + ε) := by
  let B : ℝ := β / (1 - β) + 1
  have hB : 0 < B := by positivity
  let b : ℕ → ℝ := fun k => Nat.rec 0 (fun _ acc => β * (acc + 1)) k
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact mul_nonneg hβ0.le (by linarith)
  have hb_le_B : ∀ k : ℕ, b k ≤ β / (1 - β) := by
    intro k
    induction k with
    | zero => positivity
    | succ k ih =>
        have h1 : β * (b k + 1) ≤ β * (β / (1 - β) + 1) := by gcongr
        have h2 : β * (β / (1 - β) + 1) = β / (1 - β) := by
          have hne : 1 - β ≠ 0 := by linarith
          field_simp [hne]
          ring
        exact h1.trans_eq h2
  have hgap : ∀ k : ℕ, β / (1 - β) - b k = (β / (1 - β)) * β ^ k := by
    intro k
    induction k with
    | zero => simp [b]
    | succ k ih =>
        have h2 : β / (1 - β) = β * (β / (1 - β) + 1) := by
          have hne : 1 - β ≠ 0 := by linarith
          field_simp [hne]
          ring
        calc β / (1 - β) - b (k + 1)
            = β * (β / (1 - β) + 1) - β * (b k + 1) := by rw [← h2]
          _ = β * (β / (1 - β) - b k) := by ring
          _ = β * ((β / (1 - β)) * β ^ k) := by rw [ih]
          _ = (β / (1 - β)) * β ^ (k + 1) := by rw [pow_succ']; ring
  have hstep : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ᶠ s : ℝ in atTop,
      D s ≤ Ck * Real.rpow s (-(b k)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨max (D s0) 0, le_max_right _ _, eventually_atTop.2 ⟨max s0 1, fun s hs => ?_⟩⟩
        have hs0' : s0 ≤ s := le_trans (le_max_left _ _) hs
        have h1 : D s ≤ D s0 := hDanti s0 s le_rfl hs0'
        simpa [b] using le_trans h1 (le_max_left _ _)
    | succ k ih =>
        obtain ⟨Ck, hCk, hk⟩ := ih
        have hbud' : ∀ s : ℝ, s0 + h ≤ s →
            D s ≤ 0 * Real.rpow s (-B) +
              Cβ * Real.rpow (max 0 (D (s - h) - D (s + h))) β := by
          intro s hs
          simpa only [zero_mul, zero_add] using hbud s hs
        obtain ⟨Ck1, hCk1, hk1⟩ := sec08_grid_step_upper hh hβ0 hβ1 le_rfl hCβ hB hCk
          (hb_nonneg k) hD0 hDanti hbud' hk
        have hmin : min B (β * (b k + 1)) = b (k + 1) := by
          apply min_eq_right
          have hle : b (k + 1) ≤ β / (1 - β) := hb_le_B (k + 1)
          change β * (b k + 1) ≤ B
          change β * (b k + 1) ≤ β / (1 - β) at hle
          linarith
        rw [hmin] at hk1
        exact ⟨Ck1, hCk1, hk1⟩
  have htend : Tendsto (fun k : ℕ => (β / (1 - β)) * β ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (β / (1 - β))
  obtain ⟨k, hk_lt⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  obtain ⟨Ck, hCk, hDk⟩ := hstep k
  refine ⟨Ck, hCk, ?_⟩
  filter_upwards [hDk, eventually_ge_atTop (1 : ℝ)] with s hs h1
  have hexp : -(b k) ≤ -(β / (1 - β)) + ε := by linarith [hgap k]
  calc D s ≤ Ck * Real.rpow s (-(b k)) := hs
    _ ≤ Ck * Real.rpow s (-(β / (1 - β)) + ε) := by
        gcongr
        exact Real.rpow_le_rpow_of_exponent_le h1 hexp

/-- Finite iteration of the fast-branch entropy bootstrap (`paper/generic-type-i.tex:4436`):
from `D ≤ C s^{-B} + C Δ^{q₀}` and `D = O(s^{-b₀})`, any target exponent `B_t ≤ B` with
`B_t < q₀ / (1 - q₀)` is reached: `D = O(s^{-B_t})`. -/
theorem sec08_fast_entropy_bootstrap {D : ℝ → ℝ} {h s0 C_B C_q B q₀ B_t C0 b0 : ℝ}
    (hh : 0 < h) (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hCB : 0 ≤ C_B) (hCq : 0 ≤ C_q) (hB : 0 < B) (hC0 : 0 ≤ C0) (hb0 : 0 ≤ b0)
    (hBt_B : B_t ≤ B) (hBt_q : B_t < q₀ / (1 - q₀))
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hbud : ∀ s : ℝ, s0 + h ≤ s →
      D s ≤ C_B * Real.rpow s (-B) +
        C_q * Real.rpow (max 0 (D (s - h) - D (s + h))) q₀)
    (hinit : ∀ᶠ s : ℝ in atTop, D s ≤ C0 * Real.rpow s (-b0)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop, D s ≤ C' * Real.rpow s (-B_t) := by
  let b : ℕ → ℝ := fun k => Nat.rec b0 (fun _ acc => min B (q₀ * (acc + 1))) k
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := by
    intro k
    induction k with
    | zero => exact hb0
    | succ k ih => exact le_min hB.le (by positivity)
  have hstep : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ᶠ s : ℝ in atTop,
      D s ≤ Ck * Real.rpow s (-(b k)) := by
    intro k
    induction k with
    | zero => exact ⟨C0, hC0, hinit⟩
    | succ k ih =>
        obtain ⟨Ck, hCk, hk⟩ := ih
        exact sec08_grid_step_upper hh hq0 hq1 hCB hCq hB hCk (hb_nonneg k)
          hD0 hDanti hbud hk
  let u : ℕ → ℝ := fun k => Nat.rec b0 (fun _ acc => q₀ * (acc + 1)) k
  have hu_le : ∀ k : ℕ, min B_t (u k) ≤ b k := by
    intro k
    induction k with
    | zero => exact min_le_right _ _
    | succ k ih =>
        rcases le_total B_t (u k) with hBu | huB
        · have hbk : B_t ≤ b k := le_trans (le_min le_rfl hBu) ih
          have h2 : B_t < q₀ * (B_t + 1) := by
            have hne : 0 < 1 - q₀ := by linarith
            rw [lt_div_iff₀ hne] at hBt_q
            linarith
          have h3 : q₀ * (B_t + 1) ≤ q₀ * (b k + 1) := by gcongr
          have hBt_le_bk1 : B_t ≤ b (k + 1) := le_min hBt_B (by linarith)
          exact le_trans (min_le_left _ _) hBt_le_bk1
        · have hub : u k ≤ b k := by simpa [min_eq_right huB] using ih
          have hBt_q1 : B_t ≤ B := hBt_B
          rcases le_total B (q₀ * (b k + 1)) with hBb | hqB
          · have h1 : min B_t (u (k + 1)) ≤ B_t := min_le_left _ _
            have hbk1 : b (k + 1) = B := min_eq_left hBb
            rw [hbk1]
            exact le_trans h1 hBt_q1
          · have h1 : min B_t (u (k + 1)) ≤ u (k + 1) := min_le_right _ _
            have hbk1 : b (k + 1) = q₀ * (b k + 1) := min_eq_right hqB
            rw [hbk1]
            have h_u : u (k + 1) = q₀ * (u k + 1) := rfl
            rw [h_u] at h1
            exact le_trans h1 (by gcongr)
  have hu_tend : Tendsto u atTop (𝓝 (q₀ / (1 - q₀))) := by
    have hdiff : ∀ k : ℕ, u k - q₀ / (1 - q₀) = (b0 - q₀ / (1 - q₀)) * q₀ ^ k := by
      intro k
      induction k with
      | zero => simp [u]
      | succ k ih =>
          have h2 : q₀ / (1 - q₀) = q₀ * (q₀ / (1 - q₀) + 1) := by
            have hne : 1 - q₀ ≠ 0 := by linarith
            field_simp [hne]
            ring
          calc u (k + 1) - q₀ / (1 - q₀)
              = q₀ * (u k + 1) - q₀ * (q₀ / (1 - q₀) + 1) := by rw [← h2]
            _ = q₀ * (u k - q₀ / (1 - q₀)) := by ring
            _ = q₀ * ((b0 - q₀ / (1 - q₀)) * q₀ ^ k) := by rw [ih]
            _ = (b0 - q₀ / (1 - q₀)) * q₀ ^ (k + 1) := by rw [pow_succ']; ring
    have ht0 : Tendsto (fun k : ℕ => (b0 - q₀ / (1 - q₀)) * q₀ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul _
    have ht1 : Tendsto (fun k : ℕ => u k - q₀ / (1 - q₀)) atTop (𝓝 0) := by
      simpa [hdiff] using ht0
    simpa using ht1.const_add (q₀ / (1 - q₀))
  obtain ⟨k, hk_gt⟩ := (hu_tend.eventually (lt_mem_nhds hBt_q)).exists
  have hBt_le_bk : B_t ≤ b k := le_trans (le_min le_rfl hk_gt.le) (hu_le k)
  obtain ⟨Ck, hCk, hDk⟩ := hstep k
  refine ⟨Ck, hCk, ?_⟩
  filter_upwards [hDk, eventually_ge_atTop (1 : ℝ)] with s hs h1
  calc D s ≤ Ck * Real.rpow s (-(b k)) := hs
    _ ≤ Ck * Real.rpow s (-B_t) := by
        gcongr
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- Slow-branch lower bound on `Δ(s) = D(s - log 2) - D(s + log 2)` from
`-D'(v) = 2 I(v)` and `I(v) ≥ c_low * v^{-4}` eventually (`paper/generic-type-i.tex:4482-4488`). -/
lemma sec08_slow_delta_lower_of_defect_lower {D I : ℝ → ℝ} {h cI : ℝ}
    (hh : 0 < h) (hcI : 0 < cI)
    (hD : ∀ᶠ v : ℝ in atTop, HasDerivAt D (-2 * I v) v ∧ cI * Real.rpow v (-4) ≤ I v) :
    ∀ᶠ s : ℝ in atTop, (2 * h * cI) * Real.rpow s (-4) ≤ D (s - h) - D (s + h) := by
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 hD
  let s1 : ℝ := max (max s0 1 + h) (6 * h)
  refine eventually_atTop.2 ⟨s1, fun s hs => ?_⟩
  have hs_sub : max s0 1 ≤ s - h := by
    have : max s0 1 + h ≤ s := le_trans (le_max_left _ _) hs
    linarith
  have hs_6h : 6 * h ≤ s := le_trans (le_max_right _ _) hs
  have hs_add : s - h ≤ s + h := by linarith
  have hs_pos : 0 < s := by linarith
  have hsh_pos : 0 < s + h := by linarith
  let c : ℝ := 2 * cI * Real.rpow (s + h) (-4)
  have hmono : MonotoneOn (fun v : ℝ => -D v - c * v) (Set.Icc (s - h) (s + h)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (s - h) (s + h))
    · intro v hv
      have hv_ge : s0 ≤ v := le_trans (le_max_left _ _) (le_trans hs_sub hv.1)
      have hdv := (hs0 v hv_ge).1.neg.sub ((hasDerivAt_id v).const_mul c)
      exact hdv.continuousAt.continuousWithinAt
    · intro v hv
      have hv_ge : s0 ≤ v := le_trans (le_max_left _ _) (le_trans hs_sub (interior_subset hv).1)
      have hdv := (hs0 v hv_ge).1.neg.sub ((hasDerivAt_id v).const_mul c)
      exact hdv.differentiableAt.differentiableWithinAt
    · intro v hv
      have hv_icc := interior_subset hv
      have hv_ge : s0 ≤ v := le_trans (le_max_left _ _) (le_trans hs_sub hv_icc.1)
      have hv_pos : 0 < v := by
        have : (1 : ℝ) ≤ v := le_trans (le_max_right _ _) (le_trans hs_sub hv_icc.1)
        linarith
      have hdv := (hs0 v hv_ge).1.neg.sub ((hasDerivAt_id v).const_mul c)
      have hdt : HasDerivAt (fun x : ℝ => -D x - c * x) (2 * I v - c) v := by
        rw [show (fun x : ℝ => -D x - c * x) = -D - fun y : ℝ => c * id y from rfl]
        convert hdv using 1
        ring
      rw [hdt.deriv]
      have hIv := (hs0 v hv_ge).2
      have hrpow : Real.rpow (s + h) (-4) ≤ Real.rpow v (-4) :=
        sec08_rpow_anti_of_nonpos hv_pos hv_icc.2 (by norm_num)
      have hc_le : c ≤ 2 * I v := by
        dsimp only [c]
        have h1 : cI * Real.rpow (s + h) (-4) ≤ cI * Real.rpow v (-4) := by gcongr
        linarith
      linarith
  have hm := hmono (Set.left_mem_Icc.mpr hs_add) (Set.right_mem_Icc.mpr hs_add) hs_add
  have h1 : 4 * h * cI * Real.rpow (s + h) (-4) ≤ D (s - h) - D (s + h) := by
    have hmul : c * (s + h) - c * (s - h) = 4 * h * cI * Real.rpow (s + h) (-4) := by
      dsimp only [c]
      ring
    linarith [hm, hmul]
  have hpow4 : (s + h) ^ (4 : ℕ) ≤ 2 * s ^ (4 : ℕ) := by
    have hle : s + h ≤ (7 / 6 : ℝ) * s := by linarith
    have hle4 : (s + h) ^ (4 : ℕ) ≤ ((7 / 6 : ℝ) * s) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hsh_pos.le hle 4
    have h76 : ((7 / 6 : ℝ) * s) ^ (4 : ℕ) ≤ 2 * s ^ (4 : ℕ) := by
      rw [mul_pow]
      have hnum : (7 / 6 : ℝ) ^ (4 : ℕ) ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (pow_nonneg hs_pos.le 4)
    exact le_trans hle4 h76
  have hrpow_half : (1 / 2 : ℝ) * Real.rpow s (-4) ≤ Real.rpow (s + h) (-4) := by
    have hs4_pos : 0 < s ^ (4 : ℕ) := pow_pos hs_pos 4
    have hsh4_pos : 0 < (s + h) ^ (4 : ℕ) := pow_pos hsh_pos 4
    change (1 / 2 : ℝ) * s ^ (-((4 : ℕ) : ℝ)) ≤ (s + h) ^ (-((4 : ℕ) : ℝ))
    rw [Real.rpow_neg hs_pos.le, Real.rpow_neg hsh_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [show (1 / 2 : ℝ) * (s ^ (4 : ℕ))⁻¹ = (2 * s ^ (4 : ℕ))⁻¹ by ring]
    exact inv_anti₀ hsh4_pos hpow4
  have h2 : (2 * h * cI) * Real.rpow s (-4) ≤ 4 * h * cI * Real.rpow (s + h) (-4) := by
    have h4hc : 0 ≤ 4 * h * cI := by positivity
    calc (2 * h * cI) * Real.rpow s (-4)
        = (4 * h * cI) * ((1 / 2 : ℝ) * Real.rpow s (-4)) := by ring
      _ ≤ (4 * h * cI) * Real.rpow (s + h) (-4) := mul_le_mul_of_nonneg_left hrpow_half h4hc
  exact le_trans h2 h1

/-- On the slow branch, if `c_low s^{-4} ≤ Δ(s)` and `∀ ε > 0, Δ(s) ≤ C_ε s^{-4+ε}`,
then `E(s)² / log s → 16` (`paper/generic-type-i.tex:4482-4488`). -/
theorem sec08_slow_E_sq_div_log {Delta : ℝ → ℝ} {c_low : ℝ} (hc : 0 < c_low)
    (hlo : ∀ᶠ s : ℝ in atTop, c_low * Real.rpow s (-4) ≤ Delta s)
    (hhi : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ᶠ s : ℝ in atTop,
      Delta s ≤ Cε * Real.rpow s (-4 + ε)) :
    Tendsto (fun s : ℝ => (2 * Real.sqrt (Real.log (1 / Delta s))) ^ 2 / Real.log s)
      atTop (𝓝 16) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (δ / 8) (1 / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Cε, hCε, hhi_ε⟩ := hhi ε hε0
  let C1 : ℝ := max Cε 1
  have hC1 : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  obtain ⟨s_lo, hs_lo⟩ := eventually_atTop.1 hlo
  obtain ⟨s_hi, hs_hi⟩ := eventually_atTop.1 hhi_ε
  obtain ⟨s_log1, hs_log1⟩ := eventually_atTop.1
    (htop.eventually_ge_atTop (max 1 (8 * (|Real.log c_low| + |Real.log C1| + 1) / δ)))
  let s_C : ℝ := max (C1 ^ (1 / (4 - ε)) + 1) 2
  let s_start : ℝ := max (max s_lo s_hi) (max s_log1 s_C)
  refine ⟨s_start, fun s hs => ?_⟩
  have hs_lo' := hs_lo s (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs))
  have hs_hi' := hs_hi s (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs))
  have hs_log' := hs_log1 s (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs))
  have hs_C' : s_C ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hs_pos : 0 < s := by linarith [le_max_right (C1 ^ (1 / (4 - ε)) + 1) 2]
  have hs_1 : 1 ≤ s := by linarith [le_max_right (C1 ^ (1 / (4 - ε)) + 1) 2]
  have hlog_pos : 1 ≤ Real.log s := le_trans (le_max_left _ _) hs_log'
  have hΔ_pos : 0 < Delta s :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hs_pos (-4))) hs_lo'
  have hΔ_le_one : Delta s ≤ 1 := by
    have h1 : C1 * Real.rpow s (-4 + ε) ≤ 1 := by
      have h4ε : 0 < 4 - ε := by linarith
      have hpow_gt : C1 ^ (1 / (4 - ε)) < s := by
        linarith [le_max_left (C1 ^ (1 / (4 - ε)) + 1) 2]
      have hpow_ge : C1 ≤ Real.rpow s (4 - ε) := by
        have h := Real.rpow_le_rpow (by positivity) hpow_gt.le h4ε.le
        change (C1 ^ (1 / (4 - ε))) ^ (4 - ε) ≤ s ^ (4 - ε) at h
        rw [← Real.rpow_mul hC1.le, one_div_mul_cancel h4ε.ne', Real.rpow_one] at h
        exact h
      rw [show -4 + ε = -(4 - ε) by ring]
      change C1 * s ^ (-(4 - ε)) ≤ 1
      rw [Real.rpow_neg hs_pos.le, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos hs_pos (4 - ε))]
      exact hpow_ge
    have h2 : Delta s ≤ C1 * Real.rpow s (-4 + ε) := by
      calc Delta s ≤ Cε * Real.rpow s (-4 + ε) := hs_hi'
        _ ≤ C1 * Real.rpow s (-4 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _)
    exact le_trans h2 h1
  have hlog_inv_nn : 0 ≤ Real.log (1 / Delta s) :=
    Real.log_nonneg (one_le_one_div hΔ_pos hΔ_le_one)
  have hsq_eq : (2 * Real.sqrt (Real.log (1 / Delta s))) ^ 2 = 4 * Real.log (1 / Delta s) := by
    rw [mul_pow, Real.sq_sqrt hlog_inv_nn]
    norm_num
  have hlog_lo : (4 - ε) * Real.log s - Real.log C1 ≤ Real.log (1 / Delta s) := by
    have h2 : Delta s ≤ C1 * Real.rpow s (-4 + ε) := le_trans hs_hi'
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _))
    have hinv : (C1 * Real.rpow s (-4 + ε))⁻¹ ≤ 1 / Delta s := by
      rw [one_div]
      exact inv_anti₀ hΔ_pos h2
    have hlog := Real.log_le_log (inv_pos.mpr (mul_pos hC1 (Real.rpow_pos_of_pos hs_pos _))) hinv
    change Real.log ((C1 * s ^ (-4 + ε))⁻¹) ≤ Real.log (1 / Delta s) at hlog
    rw [Real.log_inv, Real.log_mul hC1.ne' (Real.rpow_pos_of_pos hs_pos _).ne',
      Real.log_rpow hs_pos] at hlog
    linarith
  have hlog_hi : Real.log (1 / Delta s) ≤ 4 * Real.log s - Real.log c_low := by
    have hinv : 1 / Delta s ≤ (c_low * Real.rpow s (-4))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hs_pos (-4))) hs_lo'
    have hlog := Real.log_le_log (one_div_pos.mpr hΔ_pos) hinv
    change Real.log (1 / Delta s) ≤ Real.log ((c_low * s ^ (-4 : ℝ))⁻¹) at hlog
    rw [Real.log_inv, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hs_pos (-4)).ne',
      Real.log_rpow hs_pos] at hlog
    linarith
  rw [hsq_eq, Real.dist_eq, abs_lt]
  have hlog_bd : 8 * (|Real.log c_low| + |Real.log C1| + 1) / δ ≤ Real.log s :=
    le_trans (le_max_right _ _) hs_log'
  have h1 : 8 * (|Real.log c_low| + |Real.log C1| + 1) ≤ δ * Real.log s := by
    have h1' := (div_le_iff₀ hδ).mp hlog_bd
    linarith [mul_comm (Real.log s) δ]
  have hdiv_hi : 4 * Real.log (1 / Delta s) / Real.log s < 16 + δ := by
    rw [div_lt_iff₀ (by linarith), add_mul]
    have h_abs : -Real.log c_low ≤ |Real.log c_low| := neg_le_abs _
    have h_abs1 : 0 ≤ |Real.log c_low| := abs_nonneg _
    have h_abs2 : 0 ≤ |Real.log C1| := abs_nonneg _
    linarith [hlog_hi, h1, h_abs, h_abs1, h_abs2]
  have hdiv_lo : 16 - δ < 4 * Real.log (1 / Delta s) / Real.log s := by
    rw [lt_div_iff₀ (by linarith), sub_mul]
    have h_abs : Real.log C1 ≤ |Real.log C1| := le_abs_self _
    have h_abs1 : 0 ≤ |Real.log c_low| := abs_nonneg _
    have h_abs2 : 0 ≤ |Real.log C1| := abs_nonneg _
    have hε_le : 4 * ε ≤ δ / 2 := by linarith [min_le_left (δ / 8) (1 / 2)]
    have hε_mul : 4 * ε * Real.log s ≤ (δ / 2) * Real.log s :=
      mul_le_mul_of_nonneg_right hε_le (by linarith)
    have hlog_lo4 : 16 * Real.log s - 4 * ε * Real.log s - 4 * Real.log C1 ≤
        4 * Real.log (1 / Delta s) := by
      have := hlog_lo
      rw [sub_mul] at this
      linarith
    linarith [hlog_lo4, h1, h_abs, h_abs1, h_abs2, hε_mul]
  exact ⟨by linarith, by linarith⟩

/-- Splitting `a^q ≤ M^q + M^(q - 1) * a` for `a ≥ 0`, `M > 0`, and `0 < q ≤ 1`. -/
lemma sec08_rpow_le_split {a M q : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Real.rpow a q ≤ Real.rpow M q + Real.rpow M (q - 1) * a := by
  have hM_nn : 0 ≤ Real.rpow M (q - 1) * a := mul_nonneg (Real.rpow_nonneg hM.le _) ha
  rcases le_total a M with haM | hMa
  · exact le_trans (Real.rpow_le_rpow ha haM hq0.le) (le_add_of_nonneg_right hM_nn)
  · have hdiv1 : 1 ≤ a / M := (one_le_div hM).mpr hMa
    have hpow_le : Real.rpow (a / M) q ≤ a / M := by
      have h := Real.rpow_le_rpow_of_exponent_le hdiv1 hq1
      change Real.rpow (a / M) q ≤ (a / M) ^ (1 : ℝ) at h
      rw [Real.rpow_one] at h
      exact h
    have hmul : Real.rpow a q = Real.rpow M q * Real.rpow (a / M) q := by
      have ha_eq : a = M * (a / M) := by field_simp [hM.ne']
      conv_lhs => rw [ha_eq]
      change (M * (a / M)) ^ q = M ^ q * (a / M) ^ q
      exact Real.mul_rpow hM.le (div_nonneg ha hM.le)
    have hMq_pos : 0 ≤ Real.rpow M q := Real.rpow_nonneg hM.le _
    have hrhs : Real.rpow M q * (a / M) = Real.rpow M (q - 1) * a := by
      change M ^ q * (a / M) = M ^ (q - 1) * a
      rw [show q - 1 = q + (-1) by ring, Real.rpow_add hM, Real.rpow_neg_one]
      ring
    have hstep : Real.rpow a q ≤ Real.rpow M (q - 1) * a := by
      calc Real.rpow a q = Real.rpow M q * Real.rpow (a / M) q := hmul
        _ ≤ Real.rpow M q * (a / M) := mul_le_mul_of_nonneg_left hpow_le hMq_pos
        _ = Real.rpow M (q - 1) * a := hrhs
    exact le_trans hstep (le_add_of_nonneg_left (Real.rpow_nonneg hM.le _))

/-- Step-3 telescoping identity on `Finset.Icc a b` for `1 ≤ a ≤ b`. -/
lemma sec08_telescoping_step3 (d : ℕ → ℝ) {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (d (j - 1) - d (j + 2)) =
      d (a - 1) + d a + d (a + 1) - d b - d (b + 1) - d (b + 2) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      ring
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
      ring

/-- Upper bound for step-3 telescoping sum of a nonnegative antitone sequence. -/
lemma sec08_telescoping_step3_le (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb0 : 0 ≤ d b) (hb1 : 0 ≤ d (b + 1)) (hb2 : 0 ≤ d (b + 2))
    (ha1 : d a ≤ d (a - 1)) (ha2 : d (a + 1) ≤ d (a - 1)) :
    ∑ j ∈ Finset.Icc a b, (d (j - 1) - d (j + 2)) ≤ 3 * d (a - 1) := by
  rw [sec08_telescoping_step3 d ha hab]
  linarith

/-- Dyadic step-doubling decay implies tail decay: if `E v → 0` and
`|E S - E (2 * S)| ≤ C * S^(-r)` for `S ≥ s1` (`r > 0`), then
`|E s| ≤ (C / (1 - 2^(-r))) * s^(-r)` for all `s ≥ s1`. -/
lemma sec08_dyadic_step_tail_bound {E : ℝ → ℝ} {s1 C r : ℝ}
    (hs1 : 0 < s1) (hC : 0 ≤ C) (hr : 0 < r)
    (hlim : Tendsto E atTop (𝓝 0))
    (hdy : ∀ S : ℝ, s1 ≤ S → |E S - E (2 * S)| ≤ C * Real.rpow S (-r)) :
    ∀ s : ℝ, s1 ≤ s → |E s| ≤ (C / (1 - Real.rpow 2 (-r))) * Real.rpow s (-r) := by
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le hs1 hs
  let q2 : ℝ := Real.rpow 2 (-r)
  have hq2_pos : 0 < q2 := Real.rpow_pos_of_pos (by norm_num) (-r)
  have hq2_lt1 : q2 < 1 := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -r < 0)
    simpa [q2, Real.rpow_zero] using hpow
  have h1q2_pos : 0 < 1 - q2 := sub_pos.mpr hq2_lt1
  have hfinite : ∀ N : ℕ, |E s - E ((2 : ℝ) ^ N * s)| ≤
      (C / (1 - q2)) * Real.rpow s (-r) := by
    intro N
    have htele : E s - E ((2 : ℝ) ^ N * s) =
        ∑ k ∈ Finset.range N, (E ((2 : ℝ) ^ k * s) - E ((2 : ℝ) ^ (k + 1) * s)) := by
      induction N with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          ring
    have hpow_ge1 : ∀ k : ℕ, 1 ≤ (2 : ℝ) ^ k := fun k =>
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hstep_le : ∀ k : ℕ, |E ((2 : ℝ) ^ k * s) - E ((2 : ℝ) ^ (k + 1) * s)| ≤
        C * Real.rpow s (-r) * q2 ^ k := by
      intro k
      have hS_ge : s1 ≤ (2 : ℝ) ^ k * s :=
        le_trans hs (le_mul_of_one_le_left hs_pos.le (hpow_ge1 k))
      have h1 := hdy ((2 : ℝ) ^ k * s) hS_ge
      have hmul2 : (2 : ℝ) ^ (k + 1) * s = 2 * ((2 : ℝ) ^ k * s) := by rw [pow_succ']; ring
      have hrpow_k : Real.rpow ((2 : ℝ) ^ k * s) (-r) = Real.rpow s (-r) * q2 ^ k := by
        change ((2 : ℝ) ^ k * s) ^ (-r) = s ^ (-r) * q2 ^ k
        rw [Real.mul_rpow (pow_nonneg (by norm_num) k) hs_pos.le]
        have h2kr : ((2 : ℝ) ^ k) ^ (-r) = q2 ^ k := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            mul_comm (k : ℝ) (-r), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rfl
        rw [h2kr, mul_comm]
      rw [hmul2]
      calc |E ((2 : ℝ) ^ k * s) - E (2 * ((2 : ℝ) ^ k * s))|
          ≤ C * Real.rpow ((2 : ℝ) ^ k * s) (-r) := h1
        _ = C * Real.rpow s (-r) * q2 ^ k := by rw [hrpow_k]; ring
    have hsum_abs : |E s - E ((2 : ℝ) ^ N * s)| ≤
        ∑ k ∈ Finset.range N, (C * Real.rpow s (-r) * q2 ^ k) := by
      rw [htele]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun k _ => hstep_le k)
    have hgeom : ∑ k ∈ Finset.range N, (C * Real.rpow s (-r) * q2 ^ k) ≤
        (C / (1 - q2)) * Real.rpow s (-r) := by
      rw [← Finset.mul_sum]
      have hgs : ∑ k ∈ Finset.range N, q2 ^ k ≤ 1 / (1 - q2) := by
        rw [geom_sum_eq (ne_of_lt hq2_lt1)]
        have hnum : 1 - q2 ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hq2_pos.le N)
        have hneg : -(1 - q2) < 0 := by linarith
        rw [← neg_div_neg_eq (q2 ^ N - 1) (q2 - 1)]
        have heq1 : -(q2 ^ N - 1) = 1 - q2 ^ N := by ring
        have heq2 : -(q2 - 1) = 1 - q2 := by ring
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right hnum h1q2_pos.le
      have hcr_nn : 0 ≤ C * Real.rpow s (-r) := mul_nonneg hC (Real.rpow_nonneg hs_pos.le _)
      calc (C * Real.rpow s (-r)) * ∑ k ∈ Finset.range N, q2 ^ k
          ≤ (C * Real.rpow s (-r)) * (1 / (1 - q2)) := mul_le_mul_of_nonneg_left hgs hcr_nn
        _ = (C / (1 - q2)) * Real.rpow s (-r) := by ring
    exact le_trans hsum_abs hgeom
  have htend_arg : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * s) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hs_pos
  have htend_E : Tendsto (fun N : ℕ => |E s - E ((2 : ℝ) ^ N * s)|) atTop (𝓝 |E s - 0|) :=
    (tendsto_const_nhds.sub (hlim.comp htend_arg)).abs
  have hfinal := le_of_tendsto htend_E (Eventually.of_forall hfinite)
  simpa only [sub_zero] using hfinal

/-- On `[s0, ∞)`, if `|D s - 1 / (6 * s^3)| ≤ C_E * s^(-r)` (`r < 4`) eventually, then
`|D (s - h) - D (s + h)| ≤ C_Δ * s^(-r)` eventually. -/
lemma sec08_slow_delta_upper_of_E_upper {D : ℝ → ℝ} {h C_E r : ℝ}
    (hh : 0 < h) (hCE : 0 ≤ C_E) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hE : ∀ᶠ s : ℝ in atTop, |D s - 1 / (6 * s ^ 3)| ≤ C_E * Real.rpow s (-r)) :
    ∃ C_Delta : ℝ, 0 ≤ C_Delta ∧ ∀ᶠ s : ℝ in atTop,
      |D (s - h) - D (s + h)| ≤ C_Delta * Real.rpow s (-r) := by
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 hE
  let C_Delta : ℝ := 2 * C_E * Real.rpow 2 r + 16 * h
  refine ⟨C_Delta, add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCE)
    (Real.rpow_nonneg (by norm_num) _)) (by positivity), ?_⟩
  refine eventually_atTop.2 ⟨max (max (s0 + h) 1) (2 * h), fun s hs => ?_⟩
  have hs_sub_s0 : s0 ≤ s - h := by
    linarith [le_max_left (s0 + h) 1, le_max_left (max (s0 + h) 1) (2 * h)]
  have hs_1 : 1 ≤ s := by
    linarith [le_max_right (s0 + h) 1, le_max_left (max (s0 + h) 1) (2 * h)]
  have hs_2h : 2 * h ≤ s := le_trans (le_max_right _ _) hs
  have hs_pos : 0 < s := by linarith
  have hsub_pos : 0 < s - h := by linarith
  have hsh_pos : 0 < s + h := by linarith
  have hsub_s0 : s0 ≤ s + h := by linarith
  have hE_sub := hs0 (s - h) hs_sub_s0
  have hE_add := hs0 (s + h) hsub_s0
  have hrpow_sub : Real.rpow (s - h) (-r) ≤ Real.rpow 2 r * Real.rpow s (-r) := by
    have h1 : Real.rpow (s - h) (-r) ≤ Real.rpow (s / 2) (-r) :=
      sec08_rpow_anti_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : Real.rpow (s / 2) (-r) = Real.rpow 2 r * Real.rpow s (-r) := by
      change (s / 2) ^ (-r) = (2 : ℝ) ^ r * s ^ (-r)
      rw [div_eq_mul_inv, Real.mul_rpow hs_pos.le (by positivity), Real.inv_rpow (by norm_num),
        show ((2 : ℝ) ^ (-r))⁻¹ = (2 : ℝ) ^ r by rw [Real.rpow_neg (by norm_num), inv_inv]]
      ring
    exact h1.trans_eq h2
  have hrpow_add : Real.rpow (s + h) (-r) ≤ Real.rpow s (-r) :=
    sec08_rpow_anti_of_nonpos hs_pos (by linarith) (by linarith)
  have h1_le_2r : 1 ≤ Real.rpow 2 r := Real.one_le_rpow (by norm_num) hr0
  have hdiff_cubic :
      |1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3)| ≤ 16 * h * Real.rpow s (-4) := by
    have hsub3 : 0 < (s - h) ^ 3 := pow_pos hsub_pos 3
    have hadd3 : 0 < (s + h) ^ 3 := pow_pos hsh_pos 3
    have hid : 1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3) =
        ((s + h) ^ 3 - (s - h) ^ 3) / (6 * (s - h) ^ 3 * (s + h) ^ 3) := by
      field_simp [hsub3.ne', hadd3.ne']
    have hnum_eq : (s + h) ^ 3 - (s - h) ^ 3 = h * (6 * s ^ 2 + 2 * h ^ 2) := by ring
    have hnum_le : h * (6 * s ^ 2 + 2 * h ^ 2) ≤ 7 * h * s ^ 2 := by
      have hh2 : h ^ 2 ≤ s ^ 2 / 4 := by nlinarith
      nlinarith
    have hden_ge : 3 / 4 * s ^ 6 ≤ 6 * (s - h) ^ 3 * (s + h) ^ 3 := by
      have hlow : (s / 2) ^ 3 ≤ (s - h) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hhi : s ^ 3 ≤ (s + h) ^ 3 := pow_le_pow_left₀ hs_pos.le (by linarith) 3
      have hprod : (s / 2) ^ 3 * s ^ 3 ≤ (s - h) ^ 3 * (s + h) ^ 3 :=
        mul_le_mul hlow hhi (by positivity) (by positivity)
      linarith [show (s / 2) ^ 3 * s ^ 3 = s ^ 6 / 8 by ring]
    have hs6_pos : 0 < 3 / 4 * s ^ 6 := by positivity
    have hfrac_nonneg : 0 ≤ 1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3) := by
      rw [hid, hnum_eq]
      exact div_nonneg (by positivity) (by positivity)
    rw [abs_of_nonneg hfrac_nonneg, hid, hnum_eq]
    have hdiv_le : h * (6 * s ^ 2 + 2 * h ^ 2) / (6 * (s - h) ^ 3 * (s + h) ^ 3) ≤
        (7 * h * s ^ 2) / (3 / 4 * s ^ 6) :=
      div_le_div₀ (by positivity) hnum_le hs6_pos hden_ge
    have hsimp : (7 * h * s ^ 2) / (3 / 4 * s ^ 6) ≤ 16 * h * Real.rpow s (-4) := by
      have hr4_eq : Real.rpow s (-4) = (s ^ 4)⁻¹ := by
        change s ^ (-((4 : ℕ) : ℝ)) = (s ^ (4 : ℕ))⁻¹
        rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      rw [hr4_eq]
      have hlin : (7 * h * s ^ 2) / (3 / 4 * s ^ 6) = (28 / 3 : ℝ) * h * (s ^ 4)⁻¹ := by
        field_simp [hs_pos.ne']
        ring
      rw [hlin]
      have : 0 ≤ h * (s ^ 4)⁻¹ := by positivity
      linarith
    exact le_trans hdiv_le hsimp
  have hs4_le_r : Real.rpow s (-4) ≤ Real.rpow s (-r) :=
    Real.rpow_le_rpow_of_exponent_le hs_1 (by linarith)
  have hsplit_D : D (s - h) - D (s + h) =
      (D (s - h) - 1 / (6 * (s - h) ^ 3)) - (D (s + h) - 1 / (6 * (s + h) ^ 3)) +
        (1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3)) := by ring
  rw [hsplit_D]
  calc |(D (s - h) - 1 / (6 * (s - h) ^ 3)) - (D (s + h) - 1 / (6 * (s + h) ^ 3)) +
        (1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3))|
      ≤ |D (s - h) - 1 / (6 * (s - h) ^ 3)| + |D (s + h) - 1 / (6 * (s + h) ^ 3)| +
          |1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3)| := by
          have := abs_add_le ((D (s - h) - 1 / (6 * (s - h) ^ 3)) -
              (D (s + h) - 1 / (6 * (s + h) ^ 3)))
              (1 / (6 * (s - h) ^ 3) - 1 / (6 * (s + h) ^ 3))
          have := abs_sub_le (D (s - h) - 1 / (6 * (s - h) ^ 3)) 0
              (D (s + h) - 1 / (6 * (s + h) ^ 3))
          simp only [sub_zero, zero_sub, abs_neg] at *
          linarith
    _ ≤ C_E * Real.rpow (s - h) (-r) + C_E * Real.rpow (s + h) (-r) +
          16 * h * Real.rpow s (-4) := add_le_add (add_le_add hE_sub hE_add) hdiff_cubic
    _ ≤ C_E * (Real.rpow 2 r * Real.rpow s (-r)) + C_E * (Real.rpow 2 r * Real.rpow s (-r)) +
          16 * h * Real.rpow s (-r) := by
          have h1 : Real.rpow (s + h) (-r) ≤ Real.rpow 2 r * Real.rpow s (-r) :=
            le_trans hrpow_add (le_mul_of_one_le_left (Real.rpow_nonneg hs_pos.le _) h1_le_2r)
          gcongr
    _ = C_Delta * Real.rpow s (-r) := by
          dsimp only [C_Delta]
          ring

/-- Slow-branch entropy bootstrap (`paper/generic-type-i.tex:4457-4463`):
If `D` is nonnegative, antitone, `D s ≤ C_D s^(-3)` eventually, and `D` satisfies the slow
differential error bound `|D'(v) + 1 / (2 v^4)| ≤ C_B v^(-(1+r)) + C_q v^(-1) Δ(v)^q` with
`0 < q ≤ 1`, `3 < r < 4`, and `r < 4 q`, then `|D s - 1 / (6 s^3)| ≤ C' s^(-r)` and
`|D (s - h) - D (s + h)| ≤ C'' s^(-r)` eventually. -/
theorem sec08_slow_entropy_bootstrap {D : ℝ → ℝ} {h s0 C_D C_B C_q r q : ℝ}
    (hh : 0 < h) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hCD : 0 ≤ C_D) (hCB : 0 ≤ C_B) (hCq : 0 ≤ C_q)
    (_hr3 : 3 < r) (hr4 : r < 4) (hrq : r < 4 * q)
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hD3 : ∀ᶠ s : ℝ in atTop, D s ≤ C_D * Real.rpow s (-3))
    (hderiv : ∀ᶠ v : ℝ in atTop, HasDerivAt D (deriv D v) v ∧
      |deriv D v + 1 / (2 * v ^ 4)| ≤
        C_B * Real.rpow v (-(1 + r)) +
          C_q * Real.rpow v (-1) * Real.rpow (max 0 (D (v - h) - D (v + h))) q) :
    (∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ᶠ s : ℝ in atTop,
      |D s - 1 / (6 * s ^ 3)| ≤ C1 * Real.rpow s (-r)) ∧
    (∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ᶠ s : ℝ in atTop,
      |D (s - h) - D (s + h)| ≤ C2 * Real.rpow s (-r)) := by
  let E : ℝ → ℝ := fun v => D v - 1 / (6 * v ^ 3)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hD_lim : Tendsto D atTop (𝓝 0) := by
      have h3 : Tendsto (fun v : ℝ => C_D * Real.rpow v (-3)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).const_mul C_D
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ hD3
      filter_upwards [eventually_ge_atTop s0] with v hv using hD0 v hv
    have hcub : Tendsto (fun v : ℝ => 1 / (6 * v ^ 3)) atTop (𝓝 0) := by
      have hp : Tendsto (fun v : ℝ => 6 * v ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 6)
      exact tendsto_const_nhds.div_atTop hp
    simpa only [E, sub_zero] using hD_lim.sub hcub
  obtain ⟨s_D3, hs_D3⟩ := eventually_atTop.1 hD3
  obtain ⟨s_der, hs_der⟩ := eventually_atTop.1 hderiv
  let S₀ : ℝ := max (max s0 s_D3) (max s_der (max 1 (4 * h)))
  have hS0_1 : 1 ≤ S₀ := le_trans (le_max_left 1 (4 * h))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hS0_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one hS0_1
  let s1 : ℝ := 4 * S₀ + 4 * h
  have hs1_pos : 0 < s1 := by positivity
  let d : ℕ → ℝ := fun n => D ((n : ℝ) * h)
  let C_dy : ℝ := 3 * (C_B * Real.rpow 2 (2 + r) +
    2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ)))
  have hCdy_nn : 0 ≤ C_dy := by
    have h1 : 0 ≤ C_B * Real.rpow 2 (2 + r) :=
      mul_nonneg hCB (Real.rpow_nonneg (by norm_num) _)
    have h2 : 0 ≤ 2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hCq)
        (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le) hCD)
          (Real.rpow_nonneg (by norm_num) _)))
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)
  have hE_deriv : ∀ v : ℝ, S₀ ≤ v →
      HasDerivAt E (deriv D v + 1 / (2 * v ^ 4)) v := by
    intro v hv
    have hv_der : s_der ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hv
    have hv_pos : 0 < v := lt_of_lt_of_le hS0_pos hv
    have hD_der := (hs_der v hv_der).1
    have hcub_der : HasDerivAt (fun t : ℝ => 1 / (6 * t ^ 3)) (-1 / (2 * v ^ 4)) v := by
      have hp : HasDerivAt (fun t : ℝ => (t ^ 3)⁻¹) (-3 * v ^ 2 / (v ^ 3) ^ 2) v := by
        have h3 := hasDerivAt_pow 3 v
        convert h3.inv (pow_ne_zero 3 hv_pos.ne') using 1
        ring
      convert hp.const_mul (1 / 6 : ℝ) using 1
      · funext t
        ring
      · field_simp [hv_pos.ne']
        ring
    convert hD_der.sub hcub_der using 1
    ring
  have hdy : ∀ S : ℝ, s1 ≤ S → |E S - E (2 * S)| ≤ C_dy * Real.rpow S (-r) := by
    intro S hS
    have hS_4h : 4 * h ≤ S := by
      have : 4 * h ≤ S₀ := le_trans (le_max_right 1 (4 * h))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
    have hS_1 : 1 ≤ S := by linarith
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_1
    have hS2_ge_S0 : S₀ ≤ S / 2 := by linarith
    let m : ℕ := Nat.floor (S / h)
    let K : ℕ := Nat.floor (2 * S / h) + 1
    have hm_ge4 : 4 ≤ m := by
      apply Nat.le_floor
      have h4' : ((4 : ℕ) : ℝ) * h ≤ S := by norm_num; exact hS_4h
      exact (le_div_iff₀ hh).mpr h4'
    have hm_le_Sh : (m : ℝ) * h ≤ S :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hS_pos.le hh.le))
    have hS_lt_m1h : S < ((m + 1 : ℕ) : ℝ) * h := by
      have h1 : S / h < (m + 1 : ℝ) := Nat.lt_floor_add_one (S / h)
      simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hh).mp h1
    have hK_ge_2S : 2 * S < (K : ℝ) * h := by
      have h1 : 2 * S / h < (K : ℝ) := by
        simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * S / h)
      exact (div_lt_iff₀ hh).mp h1
    have hKm1_le_2S : ((K - 1 : ℕ) : ℝ) * h ≤ 2 * S := by
      have hK1 : K - 1 = Nat.floor (2 * S / h) := by omega
      rw [hK1]
      exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by positivity) hh.le))
    have hm_le_Km1 : m ≤ K - 1 := by
      have h1 : S / h ≤ 2 * S / h := div_le_div_of_nonneg_right (by linarith) hh.le
      have hK1 : K - 1 = Nat.floor (2 * S / h) := by omega
      rw [hK1]
      exact Nat.floor_mono h1
    have hm_sub_pos : (m - 1 : ℕ) ≥ 3 := by omega
    have hm1h_ge_S2 : S / 2 ≤ ((m - 1 : ℕ) : ℝ) * h := by
      have h1 : S - h < (m : ℝ) * h := by
        have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
        linarith
      have h2 : ((m - 1 : ℕ) : ℝ) * h = (m : ℝ) * h - h := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      linarith
    have hKm1_ge_m : m ∈ Finset.Icc m (K - 1) := Finset.mem_Icc.mpr ⟨le_rfl, hm_le_Km1⟩
    have hK_mem : K - 1 ∈ Finset.Icc m (K - 1) := Finset.mem_Icc.mpr ⟨hm_le_Km1, le_rfl⟩
    let B : ℕ → ℝ := fun j =>
      C_B * Real.rpow (S / 2) (-(1 + r)) +
        C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q
    have hstep_j : ∀ j : ℕ, m ≤ j → j ≤ K - 1 →
        ∀ a b : ℝ, (j : ℝ) * h ≤ a → a ≤ b → b ≤ ((j + 1 : ℕ) : ℝ) * h →
          |E b - E a| ≤ B j * (b - a) := by
      intro j hjm hjK a b hja hab hbj1
      have hj1_ge_S2 : S / 2 ≤ ((j - 1 : ℕ) : ℝ) * h := by
        have : ((m - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ j - 1)
        exact le_trans hm1h_ge_S2 (mul_le_mul_of_nonneg_right this hh.le)
      have hj_ge_S0 : S₀ ≤ (j : ℝ) * h := by
        have h1 : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
        exact le_trans hS2_ge_S0 (le_trans hj1_ge_S2 (mul_le_mul_of_nonneg_right h1 hh.le))
      have hj_ge_s0 : s0 ≤ ((j - 1 : ℕ) : ℝ) * h :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hS2_ge_S0 hj1_ge_S2)
      have hmono_pos : MonotoneOn (fun t : ℝ => B j * t - E t)
          (Set.Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 ht.1
          have hd := ((hasDerivAt_id t).const_mul (B j)).sub (hE_deriv t ht_S0)
          exact hd.continuousAt.continuousWithinAt
        · intro t ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 (interior_subset ht).1
          have hd := ((hasDerivAt_id t).const_mul (B j)).sub (hE_deriv t ht_S0)
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_icc := interior_subset ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 ht_icc.1
          have ht_der : s_der ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_S0
          have ht_S2 : S / 2 ≤ t := by
            have h1 : ((j - 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h := by
              have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
              exact mul_le_mul_of_nonneg_right this hh.le
            linarith [ht_icc.1]
          have hdt := ((hasDerivAt_id t).const_mul (B j)).sub (hE_deriv t ht_S0)
          rw [show (fun x : ℝ => B j * x - E x) = (fun y => B j * id y) - E from rfl, hdt.deriv]
          have herr := (hs_der t ht_der).2
          have ht_sub : ((j - 1 : ℕ) : ℝ) * h ≤ t - h := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            linarith [ht_icc.1]
          have ht_add : t + h ≤ ((j + 2 : ℕ) : ℝ) * h := by
            have h1 : ((j + 1 : ℕ) : ℝ) * h + h = ((j + 2 : ℕ) : ℝ) * h := by push_cast; ring
            linarith [ht_icc.2]
          have hdiff_nn : 0 ≤ D (t - h) - D (t + h) := by
            have h1 : D (t + h) ≤ D (t - h) :=
              hDanti (t - h) (t + h) (le_trans hj_ge_s0 ht_sub) (by linarith)
            linarith
          have hdiff_le : D (t - h) - D (t + h) ≤ d (j - 1) - d (j + 2) := by
            dsimp only [d]
            have h1 : D (t - h) ≤ D (((j - 1 : ℕ) : ℝ) * h) :=
              hDanti _ _ hj_ge_s0 ht_sub
            have h2 : D (((j + 2 : ℕ) : ℝ) * h) ≤ D (t + h) :=
              hDanti _ _ (le_trans hj_ge_s0 (by linarith)) ht_add
            linarith
          have hr1 : Real.rpow t (-(1 + r)) ≤ Real.rpow (S / 2) (-(1 + r)) :=
            sec08_rpow_anti_of_nonpos (by positivity) ht_S2 (by linarith)
          have hr2 : Real.rpow t (-1) ≤ Real.rpow (S / 2) (-1) :=
            sec08_rpow_anti_of_nonpos (by positivity) ht_S2 (by norm_num)
          have hrq_le : Real.rpow (max 0 (D (t - h) - D (t + h))) q ≤
              Real.rpow (d (j - 1) - d (j + 2)) q := by
            rw [max_eq_right hdiff_nn]
            exact Real.rpow_le_rpow hdiff_nn hdiff_le hq0.le
          have hE_abs : |deriv D t + 1 / (2 * t ^ 4)| ≤ B j := by
            calc |deriv D t + 1 / (2 * t ^ 4)|
                ≤ C_B * Real.rpow t (-(1 + r)) +
                    C_q * Real.rpow t (-1) * Real.rpow (max 0 (D (t - h) - D (t + h))) q := herr
              _ ≤ C_B * Real.rpow (S / 2) (-(1 + r)) +
                    C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q := by
                  have hCqr_nn : 0 ≤ C_q * Real.rpow (S / 2) (-1) :=
                    mul_nonneg hCq (Real.rpow_nonneg (by positivity) _)
                  have h1 : C_B * Real.rpow t (-(1 + r)) ≤ C_B * Real.rpow (S / 2) (-(1 + r)) :=
                    mul_le_mul_of_nonneg_left hr1 hCB
                  have h2 : C_q * Real.rpow t (-1) *
                        Real.rpow (max 0 (D (t - h) - D (t + h))) q ≤
                      C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q := by
                    calc C_q * Real.rpow t (-1) * Real.rpow (max 0 (D (t - h) - D (t + h))) q
                        ≤ C_q * Real.rpow (S / 2) (-1) *
                            Real.rpow (max 0 (D (t - h) - D (t + h))) q :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hCq)
                            (Real.rpow_nonneg (le_max_left _ _) _)
                      _ ≤ C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q :=
                          mul_le_mul_of_nonneg_left hrq_le hCqr_nn
                  exact add_le_add h1 h2
          have hle := (abs_le.mp hE_abs).2
          linarith
      have hmono_neg : MonotoneOn (fun t : ℝ => B j * t + E t)
          (Set.Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 ht.1
          have hd := ((hasDerivAt_id t).const_mul (B j)).add (hE_deriv t ht_S0)
          exact hd.continuousAt.continuousWithinAt
        · intro t ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 (interior_subset ht).1
          have hd := ((hasDerivAt_id t).const_mul (B j)).add (hE_deriv t ht_S0)
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_icc := interior_subset ht
          have ht_S0 : S₀ ≤ t := le_trans hj_ge_S0 ht_icc.1
          have ht_der : s_der ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_S0
          have ht_S2 : S / 2 ≤ t := by
            have h1 : ((j - 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h := by
              have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
              exact mul_le_mul_of_nonneg_right this hh.le
            linarith [ht_icc.1]
          have hdt := ((hasDerivAt_id t).const_mul (B j)).add (hE_deriv t ht_S0)
          rw [show (fun x : ℝ => B j * x + E x) = (fun y => B j * id y) + E from rfl, hdt.deriv]
          have herr := (hs_der t ht_der).2
          have ht_sub : ((j - 1 : ℕ) : ℝ) * h ≤ t - h := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            linarith [ht_icc.1]
          have ht_add : t + h ≤ ((j + 2 : ℕ) : ℝ) * h := by
            have h1 : ((j + 1 : ℕ) : ℝ) * h + h = ((j + 2 : ℕ) : ℝ) * h := by push_cast; ring
            linarith [ht_icc.2]
          have hdiff_nn : 0 ≤ D (t - h) - D (t + h) := by
            have h1 : D (t + h) ≤ D (t - h) :=
              hDanti (t - h) (t + h) (le_trans hj_ge_s0 ht_sub) (by linarith)
            linarith
          have hdiff_le : D (t - h) - D (t + h) ≤ d (j - 1) - d (j + 2) := by
            dsimp only [d]
            have h1 : D (t - h) ≤ D (((j - 1 : ℕ) : ℝ) * h) :=
              hDanti _ _ hj_ge_s0 ht_sub
            have h2 : D (((j + 2 : ℕ) : ℝ) * h) ≤ D (t + h) :=
              hDanti _ _ (le_trans hj_ge_s0 (by linarith)) ht_add
            linarith
          have hr1 : Real.rpow t (-(1 + r)) ≤ Real.rpow (S / 2) (-(1 + r)) :=
            sec08_rpow_anti_of_nonpos (by positivity) ht_S2 (by linarith)
          have hr2 : Real.rpow t (-1) ≤ Real.rpow (S / 2) (-1) :=
            sec08_rpow_anti_of_nonpos (by positivity) ht_S2 (by norm_num)
          have hrq_le : Real.rpow (max 0 (D (t - h) - D (t + h))) q ≤
              Real.rpow (d (j - 1) - d (j + 2)) q := by
            rw [max_eq_right hdiff_nn]
            exact Real.rpow_le_rpow hdiff_nn hdiff_le hq0.le
          have hE_abs : |deriv D t + 1 / (2 * t ^ 4)| ≤ B j := by
            calc |deriv D t + 1 / (2 * t ^ 4)|
                ≤ C_B * Real.rpow t (-(1 + r)) +
                    C_q * Real.rpow t (-1) * Real.rpow (max 0 (D (t - h) - D (t + h))) q := herr
              _ ≤ C_B * Real.rpow (S / 2) (-(1 + r)) +
                    C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q := by
                  have hCqr_nn : 0 ≤ C_q * Real.rpow (S / 2) (-1) :=
                    mul_nonneg hCq (Real.rpow_nonneg (by positivity) _)
                  have h1 : C_B * Real.rpow t (-(1 + r)) ≤ C_B * Real.rpow (S / 2) (-(1 + r)) :=
                    mul_le_mul_of_nonneg_left hr1 hCB
                  have h2 : C_q * Real.rpow t (-1) *
                        Real.rpow (max 0 (D (t - h) - D (t + h))) q ≤
                      C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q := by
                    calc C_q * Real.rpow t (-1) * Real.rpow (max 0 (D (t - h) - D (t + h))) q
                        ≤ C_q * Real.rpow (S / 2) (-1) *
                            Real.rpow (max 0 (D (t - h) - D (t + h))) q :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hCq)
                            (Real.rpow_nonneg (le_max_left _ _) _)
                      _ ≤ C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q :=
                          mul_le_mul_of_nonneg_left hrq_le hCqr_nn
                  exact add_le_add h1 h2
          have hle := (abs_le.mp hE_abs).1
          linarith
      have ha_mem : a ∈ Set.Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) := ⟨hja, le_trans hab hbj1⟩
      have hb_mem : b ∈ Set.Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) := ⟨le_trans hja hab, hbj1⟩
      have hm1 := hmono_pos ha_mem hb_mem hab
      have hm2 := hmono_neg ha_mem hb_mem hab
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hE_left : |E S - E ((m : ℝ) * h)| ≤ B m * h := by
      have h1 := hstep_j m le_rfl hm_le_Km1 ((m : ℝ) * h) S le_rfl hm_le_Sh hS_lt_m1h.le
      calc |E S - E ((m : ℝ) * h)| ≤ B m * (S - (m : ℝ) * h) := h1
        _ ≤ B m * h := by
            have hBm_nn : 0 ≤ B m :=
              add_nonneg (mul_nonneg hCB (Real.rpow_nonneg (by positivity) _))
                (mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg (by positivity) _))
                  (Real.rpow_nonneg (sub_nonneg.mpr ?_) _))
            · have : S - (m : ℝ) * h ≤ h := by
                have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
                linarith
              exact mul_le_mul_of_nonneg_left this hBm_nn
            · have hm1_s0 : s0 ≤ ((m - 1 : ℕ) : ℝ) * h :=
                le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
                  (le_trans hS2_ge_S0 hm1h_ge_S2)
              dsimp only [d]
              apply hDanti _ _ hm1_s0
              have : ((m - 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : m - 1 ≤ m + 2)
              exact mul_le_mul_of_nonneg_right this hh.le
    have hE_right : |E ((K : ℝ) * h) - E (2 * S)| ≤ B (K - 1) * h := by
      have hK_eq : ((K - 1 + 1 : ℕ) : ℝ) * h = (K : ℝ) * h := by
        have h1 : K - 1 + 1 = K := by omega
        rw [h1]
      have h1 := hstep_j (K - 1) hm_le_Km1 le_rfl (2 * S) ((K : ℝ) * h)
        hKm1_le_2S hK_ge_2S.le (by rw [hK_eq])
      have hBK_nn : 0 ≤ B (K - 1) := by
        refine add_nonneg (mul_nonneg hCB (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (sub_nonneg.mpr ?_) _))
        have hKm2_s0 : s0 ≤ ((K - 1 - 1 : ℕ) : ℝ) * h := by
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((K - 1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ K - 1 - 1)
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans hS2_ge_S0 (le_trans hm1h_ge_S2 (mul_le_mul_of_nonneg_right h1 hh.le)))
        dsimp only [d]
        apply hDanti _ _ hKm2_s0
        have : ((K - 1 - 1 : ℕ) : ℝ) ≤ ((K - 1 + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K - 1 - 1 ≤ K - 1 + 2)
        exact mul_le_mul_of_nonneg_right this hh.le
      calc |E ((K : ℝ) * h) - E (2 * S)| ≤ B (K - 1) * ((K : ℝ) * h - 2 * S) := h1
        _ ≤ B (K - 1) * h := by
            have h2 : (K : ℝ) * h - 2 * S ≤ h := by
              have hKm1 : ((K - 1 : ℕ) : ℝ) * h = (K : ℝ) * h - h := by
                rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
              linarith
            exact mul_le_mul_of_nonneg_left h2 hBK_nn
    have hE_mid : |E ((K : ℝ) * h) - E ((m : ℝ) * h)| ≤
        ∑ j ∈ Finset.Icc m (K - 1), B j * h := by
      have htele : E ((K : ℝ) * h) - E ((m : ℝ) * h) =
          ∑ j ∈ Finset.Icc m (K - 1), (E (((j + 1 : ℕ) : ℝ) * h) - E ((j : ℝ) * h)) := by
        have hind : ∀ k : ℕ, m ≤ k →
            ∑ j ∈ Finset.Icc m k, (E (((j + 1 : ℕ) : ℝ) * h) - E ((j : ℝ) * h)) =
              E (((k + 1 : ℕ) : ℝ) * h) - E ((m : ℝ) * h) := by
          intro k hmk
          induction k, hmk using Nat.le_induction with
          | base => rw [Finset.Icc_self, Finset.sum_singleton]
          | succ r hr ihr => rw [Finset.sum_Icc_succ_top (by omega : m ≤ r + 1), ihr]; ring
        have hK1 : K - 1 + 1 = K := by omega
        simpa [hK1] using (hind (K - 1) hm_le_Km1).symm
      rw [htele]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      have hsub : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
      have hj_le : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by linarith
      have hstep := hstep_j j hj.1 hj.2 ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) le_rfl hj_le le_rfl
      rwa [hsub] at hstep
    have hBm_le_sum : B m * h ≤ ∑ j ∈ Finset.Icc m (K - 1), B j * h :=
      Finset.single_le_sum (fun j hj => by
        rw [Finset.mem_Icc] at hj
        have : 0 ≤ B j := by
          refine add_nonneg (mul_nonneg hCB (Real.rpow_nonneg (by positivity) _))
            (mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg (by positivity) _))
              (Real.rpow_nonneg (sub_nonneg.mpr ?_) _))
          have hm1_s0 : s0 ≤ ((j - 1 : ℕ) : ℝ) * h := by
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m - 1 ≤ j - 1)
            exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans hS2_ge_S0 (le_trans hm1h_ge_S2 (mul_le_mul_of_nonneg_right h1 hh.le)))
          dsimp only [d]
          apply hDanti _ _ hm1_s0
          have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j - 1 ≤ j + 2)
          exact mul_le_mul_of_nonneg_right this hh.le
        exact mul_nonneg this hh.le) hKm1_ge_m
    have hBK_le_sum : B (K - 1) * h ≤ ∑ j ∈ Finset.Icc m (K - 1), B j * h :=
      Finset.single_le_sum (fun j hj => by
        rw [Finset.mem_Icc] at hj
        have : 0 ≤ B j := by
          refine add_nonneg (mul_nonneg hCB (Real.rpow_nonneg (by positivity) _))
            (mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg (by positivity) _))
              (Real.rpow_nonneg (sub_nonneg.mpr ?_) _))
          have hm1_s0 : s0 ≤ ((j - 1 : ℕ) : ℝ) * h := by
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m - 1 ≤ j - 1)
            exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans hS2_ge_S0 (le_trans hm1h_ge_S2 (mul_le_mul_of_nonneg_right h1 hh.le)))
          dsimp only [d]
          apply hDanti _ _ hm1_s0
          have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j - 1 ≤ j + 2)
          exact mul_le_mul_of_nonneg_right this hh.le
        exact mul_nonneg this hh.le) hK_mem
    have hsum_3 : |E S - E (2 * S)| ≤ 3 * ∑ j ∈ Finset.Icc m (K - 1), B j * h := by
      have htri : |E S - E (2 * S)| ≤
          |E S - E ((m : ℝ) * h)| + |E ((K : ℝ) * h) - E ((m : ℝ) * h)| +
            |E ((K : ℝ) * h) - E (2 * S)| := by
        have h1 : E S - E (2 * S) = (E S - E ((m : ℝ) * h)) -
            (E ((K : ℝ) * h) - E ((m : ℝ) * h)) + (E ((K : ℝ) * h) - E (2 * S)) := by ring
        rw [h1]
        have := abs_add_le ((E S - E ((m : ℝ) * h)) - (E ((K : ℝ) * h) - E ((m : ℝ) * h)))
          (E ((K : ℝ) * h) - E (2 * S))
        have := abs_sub_le (E S - E ((m : ℝ) * h)) 0 (E ((K : ℝ) * h) - E ((m : ℝ) * h))
        simp only [sub_zero, zero_sub, abs_neg] at *
        linarith
      linarith
    have hcard_h : ((Finset.Icc m (K - 1)).card : ℝ) * h ≤ 2 * S := by
      rw [Nat.card_Icc]
      have hcast : ((K - 1 + 1 - m : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ K - 1 + 1), Nat.cast_add, Nat.cast_one]
      rw [hcast, sub_mul, add_mul, one_mul]
      have hmh : S - h ≤ (m : ℝ) * h := by
        have : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
        linarith
      linarith
    have hterm1 : ∑ _j ∈ Finset.Icc m (K - 1), C_B * Real.rpow (S / 2) (-(1 + r)) * h ≤
        C_B * Real.rpow 2 (2 + r) * Real.rpow S (-r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hS2_pow : Real.rpow (S / 2) (-(1 + r)) =
          Real.rpow 2 (1 + r) * Real.rpow S (-(1 + r)) := by
        change (S / 2) ^ (-(1 + r)) = (2 : ℝ) ^ (1 + r) * S ^ (-(1 + r))
        rw [div_eq_mul_inv, Real.mul_rpow hS_pos.le (by positivity), Real.inv_rpow (by norm_num),
          show ((2 : ℝ) ^ (-(1 + r)))⁻¹ = (2 : ℝ) ^ (1 + r) by
            rw [Real.rpow_neg (by norm_num), inv_inv]]
        ring
      have hS_split : S * Real.rpow S (-(1 + r)) = Real.rpow S (-r) := by
        change S * S ^ (-(1 + r)) = S ^ (-r)
        rw [show -(1 + r) = (-r) + (-1) by ring, Real.rpow_add hS_pos, Real.rpow_neg_one]
        field_simp [hS_pos.ne']
      have h2_split : Real.rpow 2 (2 + r) = 2 * Real.rpow 2 (1 + r) := by
        change (2 : ℝ) ^ (2 + r) = 2 * (2 : ℝ) ^ (1 + r)
        rw [show (2 + r : ℝ) = (1 + r) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_one]
        ring
      have hnn : 0 ≤ C_B * Real.rpow (S / 2) (-(1 + r)) :=
        mul_nonneg hCB (Real.rpow_nonneg (by positivity) _)
      calc ((Finset.Icc m (K - 1)).card : ℝ) * (C_B * Real.rpow (S / 2) (-(1 + r)) * h)
          = (((Finset.Icc m (K - 1)).card : ℝ) * h) * (C_B * Real.rpow (S / 2) (-(1 + r))) := by
              ring
        _ ≤ (2 * S) * (C_B * Real.rpow (S / 2) (-(1 + r))) :=
              mul_le_mul_of_nonneg_right hcard_h hnn
        _ = C_B * (2 * Real.rpow 2 (1 + r)) * (S * Real.rpow S (-(1 + r))) := by
              rw [hS2_pow]; ring
        _ = C_B * Real.rpow 2 (2 + r) * Real.rpow S (-r) := by
              rw [h2_split, hS_split]
    have hterm2 : ∑ j ∈ Finset.Icc m (K - 1),
          (C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q * h) ≤
        2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ)) * Real.rpow S (-r) := by
      have hS2_inv : Real.rpow (S / 2) (-1) = 2 / S := by
        change (S / 2) ^ (-1 : ℝ) = 2 / S
        rw [Real.rpow_neg_one, inv_div]
      have ha_nn : ∀ j ∈ Finset.Icc m (K - 1), 0 ≤ d (j - 1) - d (j + 2) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hm1_s0 : s0 ≤ ((j - 1 : ℕ) : ℝ) * h := by
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ j - 1)
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans hS2_ge_S0 (le_trans hm1h_ge_S2 (mul_le_mul_of_nonneg_right h1 hh.le)))
        dsimp only [d]
        have h1 : D (((j + 2 : ℕ) : ℝ) * h) ≤ D (((j - 1 : ℕ) : ℝ) * h) := by
          apply hDanti _ _ hm1_s0
          have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j - 1 ≤ j + 2)
          exact mul_le_mul_of_nonneg_right this hh.le
        linarith
      let M : ℝ := Real.rpow S (-4)
      have hM_pos : 0 < M := Real.rpow_pos_of_pos hS_pos (-4)
      have hsplit_sum : ∑ j ∈ Finset.Icc m (K - 1), Real.rpow (d (j - 1) - d (j + 2)) q ≤
          ((Finset.Icc m (K - 1)).card : ℝ) * Real.rpow M q +
            Real.rpow M (q - 1) * ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2)) := by
        calc ∑ j ∈ Finset.Icc m (K - 1), Real.rpow (d (j - 1) - d (j + 2)) q
            ≤ ∑ j ∈ Finset.Icc m (K - 1),
                (Real.rpow M q + Real.rpow M (q - 1) * (d (j - 1) - d (j + 2))) :=
              Finset.sum_le_sum fun j hj => sec08_rpow_le_split (ha_nn j hj) hM_pos hq0 hq1
          _ = ((Finset.Icc m (K - 1)).card : ℝ) * Real.rpow M q +
                Real.rpow M (q - 1) * ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have htele3 : ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2)) ≤ 3 * d (m - 1) := by
        have hm1_s0 : s0 ≤ ((m - 1 : ℕ) : ℝ) * h :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hS2_ge_S0 hm1h_ge_S2)
        have hK1_s0 : s0 ≤ ((K - 1 : ℕ) : ℝ) * h := by
          have : ((m - 1 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ K - 1)
          exact le_trans hm1_s0 (mul_le_mul_of_nonneg_right this hh.le)
        have hK2_s0 : s0 ≤ ((K - 1 + 1 : ℕ) : ℝ) * h := by
          have : ((m - 1 : ℕ) : ℝ) ≤ ((K - 1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ K - 1 + 1)
          exact le_trans hm1_s0 (mul_le_mul_of_nonneg_right this hh.le)
        have hK3_s0 : s0 ≤ ((K - 1 + 2 : ℕ) : ℝ) * h := by
          have : ((m - 1 : ℕ) : ℝ) ≤ ((K - 1 + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ K - 1 + 2)
          exact le_trans hm1_s0 (mul_le_mul_of_nonneg_right this hh.le)
        refine sec08_telescoping_step3_le d (by omega) hm_le_Km1
          (hD0 _ hK1_s0) (hD0 _ hK2_s0) (hD0 _ hK3_s0) ?_ ?_
        · dsimp only [d]
          apply hDanti _ _ hm1_s0
          have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
          exact mul_le_mul_of_nonneg_right this hh.le
        · dsimp only [d]
          apply hDanti _ _ hm1_s0
          have : ((m - 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - 1 ≤ m + 1)
          exact mul_le_mul_of_nonneg_right this hh.le
      have hd_m1 : d (m - 1) ≤ C_D * Real.rpow 2 (3 : ℝ) * Real.rpow S (-3) := by
        have hm1_sD3 : s_D3 ≤ ((m - 1 : ℕ) : ℝ) * h :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hS2_ge_S0 hm1h_ge_S2)
        have h1 := hs_D3 (((m - 1 : ℕ) : ℝ) * h) hm1_sD3
        have hr1 : Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-3) ≤ Real.rpow (S / 2) (-3) :=
          sec08_rpow_anti_of_nonpos (by positivity) hm1h_ge_S2 (by norm_num)
        have hr2 : Real.rpow (S / 2) (-3) = Real.rpow 2 (3 : ℝ) * Real.rpow S (-3) := by
          change (S / 2) ^ (-3 : ℝ) = (2 : ℝ) ^ (3 : ℝ) * S ^ (-3 : ℝ)
          rw [div_eq_mul_inv, Real.mul_rpow hS_pos.le (by positivity), Real.inv_rpow (by norm_num),
            show ((2 : ℝ) ^ (-3 : ℝ))⁻¹ = (2 : ℝ) ^ (3 : ℝ) by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (3 : ℝ), inv_inv]]
          ring
        calc d (m - 1) ≤ C_D * Real.rpow (((m - 1 : ℕ) : ℝ) * h) (-3) := h1
          _ ≤ C_D * (Real.rpow 2 (3 : ℝ) * Real.rpow S (-3)) :=
              mul_le_mul_of_nonneg_left (hr1.trans_eq hr2) hCD
          _ = C_D * Real.rpow 2 (3 : ℝ) * Real.rpow S (-3) := by ring
      have hMq_eq : Real.rpow M q = Real.rpow S (-(4 * q)) := by
        change (S ^ (-4 : ℝ)) ^ q = S ^ (-(4 * q))
        rw [← Real.rpow_mul hS_pos.le]
        congr 1
        ring
      have hMq1_eq : Real.rpow M (q - 1) * Real.rpow S (-3) = S * Real.rpow S (-(4 * q)) := by
        change (S ^ (-4 : ℝ)) ^ (q - 1) * S ^ (-3 : ℝ) = S * S ^ (-(4 * q))
        rw [← Real.rpow_mul hS_pos.le, ← Real.rpow_add hS_pos]
        conv_rhs =>
          lhs
          rw [← Real.rpow_one S]
        rw [← Real.rpow_add hS_pos]
        congr 1
        ring
      have hsum_q_le : h * ∑ j ∈ Finset.Icc m (K - 1), Real.rpow (d (j - 1) - d (j + 2)) q ≤
          (2 + 3 * h * C_D * Real.rpow 2 (3 : ℝ)) * S * Real.rpow S (-(4 * q)) := by
        have h1 : h * (((Finset.Icc m (K - 1)).card : ℝ) * Real.rpow M q) ≤
            2 * S * Real.rpow S (-(4 * q)) := by
          rw [← mul_assoc, mul_comm h _, hMq_eq]
          exact mul_le_mul_of_nonneg_right hcard_h (Real.rpow_nonneg hS_pos.le _)
        have h2 : h * (Real.rpow M (q - 1) * ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2))) ≤
            3 * h * C_D * Real.rpow 2 (3 : ℝ) * S * Real.rpow S (-(4 * q)) := by
          have h3 : Real.rpow M (q - 1) * ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2)) ≤
              3 * C_D * Real.rpow 2 (3 : ℝ) * (Real.rpow M (q - 1) * Real.rpow S (-3)) := by
            have h3' := mul_le_mul_of_nonneg_left (le_trans htele3 (mul_le_mul_of_nonneg_left hd_m1
              (by norm_num))) (Real.rpow_nonneg hM_pos.le (q - 1))
            calc Real.rpow M (q - 1) * ∑ j ∈ Finset.Icc m (K - 1), (d (j - 1) - d (j + 2))
                ≤ Real.rpow M (q - 1) * (3 * (C_D * Real.rpow 2 (3 : ℝ) * Real.rpow S (-3))) :=
                  h3'
              _ = 3 * C_D * Real.rpow 2 (3 : ℝ) * (Real.rpow M (q - 1) * Real.rpow S (-3)) := by
                  ring
          rw [hMq1_eq] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 hh.le
          linarith [h4]
        have h0 := mul_le_mul_of_nonneg_left hsplit_sum hh.le
        rw [mul_add] at h0
        linarith
      have hrpow_4qr : Real.rpow S (-(4 * q)) ≤ Real.rpow S (-r) :=
        Real.rpow_le_rpow_of_exponent_le hS_1 (by linarith)
      have hfactor : ∀ j : ℕ,
          C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q * h =
            (C_q * (2 / S)) * (h * Real.rpow (d (j - 1) - d (j + 2)) q) := by
        intro j
        rw [hS2_inv]
        ring
      calc ∑ j ∈ Finset.Icc m (K - 1),
              (C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q * h)
          = (C_q * (2 / S)) * (h * ∑ j ∈ Finset.Icc m (K - 1),
              Real.rpow (d (j - 1) - d (j + 2)) q) := by
            simp_rw [hfactor]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (C_q * (2 / S)) *
              ((2 + 3 * h * C_D * Real.rpow 2 (3 : ℝ)) * S * Real.rpow S (-(4 * q))) :=
            mul_le_mul_of_nonneg_left hsum_q_le
              (mul_nonneg hCq (div_nonneg (by norm_num) hS_pos.le))
        _ = 2 * C_q * (2 + 3 * h * C_D * Real.rpow 2 (3 : ℝ)) * Real.rpow S (-(4 * q)) := by
            field_simp [hS_pos.ne']
        _ ≤ 2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ)) * Real.rpow S (-(4 * q)) := by
            have h3_nn : 0 ≤ h * C_D * Real.rpow 2 (3 : ℝ) :=
              mul_nonneg (mul_nonneg hh.le hCD) (Real.rpow_nonneg (by norm_num) _)
            have hlin : 2 + 3 * h * C_D * Real.rpow 2 (3 : ℝ) ≤
                2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlin (mul_nonneg (by norm_num) hCq))
              (Real.rpow_nonneg hS_pos.le _)
        _ ≤ 2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ)) * Real.rpow S (-r) :=
            mul_le_mul_of_nonneg_left hrpow_4qr (mul_nonneg (mul_nonneg (by norm_num) hCq)
              (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le)
                hCD) (Real.rpow_nonneg (by norm_num) _))))
    have hsum_B : ∑ j ∈ Finset.Icc m (K - 1), B j * h ≤
        (C_B * Real.rpow 2 (2 + r) +
          2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ))) * Real.rpow S (-r) := by
      have hsplitB : ∀ j : ℕ, B j * h = C_B * Real.rpow (S / 2) (-(1 + r)) * h +
          C_q * Real.rpow (S / 2) (-1) * Real.rpow (d (j - 1) - d (j + 2)) q * h := by
        intro j
        dsimp only [B]
        ring
      simp_rw [hsplitB, Finset.sum_add_distrib]
      linarith [hterm1, hterm2]
    calc |E S - E (2 * S)| ≤ 3 * ∑ j ∈ Finset.Icc m (K - 1), B j * h := hsum_3
      _ ≤ 3 * ((C_B * Real.rpow 2 (2 + r) +
            2 * C_q * (2 + 192 * h * C_D * Real.rpow 2 (3 : ℝ))) * Real.rpow S (-r)) := by
          linarith
      _ = C_dy * Real.rpow S (-r) := by
          dsimp only [C_dy]
          ring
  have hr_pos : 0 < r := by linarith
  have h1q2_pos : 0 < 1 - Real.rpow 2 (-r) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -r < 0)
    rw [Real.rpow_zero] at hpow
    change 0 < 1 - (2 : ℝ) ^ (-r)
    linarith
  let C1 : ℝ := C_dy / (1 - Real.rpow 2 (-r))
  have hC1_nn : 0 ≤ C1 := div_nonneg hCdy_nn h1q2_pos.le
  have hE_bound : ∀ᶠ s : ℝ in atTop, |D s - 1 / (6 * s ^ 3)| ≤ C1 * Real.rpow s (-r) := by
    refine eventually_atTop.2 ⟨s1, fun s hs => ?_⟩
    exact sec08_dyadic_step_tail_bound hs1_pos hCdy_nn hr_pos hE_lim hdy s hs
  obtain ⟨C2, hC2_nn, hDelta_bound⟩ :=
    sec08_slow_delta_upper_of_E_upper hh hC1_nn hr_pos.le hr4.le hE_bound
  exact ⟨⟨C1, hC1_nn, hE_bound⟩, ⟨C2, hC2_nn, hDelta_bound⟩⟩


/-! ## Step 2: Sharp instant gradient and integrated slow defect ODE cores -/

lemma sec08_nonneg_antitone_of_deriv_nonpos_tendsto {D I : ℝ → ℝ} {s0 : ℝ}
    (hD_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0)) :
    (∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1) ∧
      (∀ v : ℝ, s0 ≤ v → 0 ≤ D v) := by
  have hanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1 := by
    intro s1 s2 hs1 hs12
    have hcont : ContinuousOn (fun v => -D v) (Set.Icc s1 s2) := fun v hv =>
      (hD_deriv v (le_trans hs1 hv.1)).continuousAt.neg.continuousWithinAt
    have hderiv_nn : ∀ v ∈ interior (Set.Icc s1 s2), 0 ≤ deriv (fun t => -D t) v := by
      intro v hv
      rw [interior_Icc] at hv
      have hdv : HasDerivAt (fun t => -D t) (-(-2 * I v)) v :=
        (hD_deriv v (le_trans hs1 hv.1.le)).neg
      rw [hdv.deriv]
      linarith [hI_nn v (le_trans hs1 hv.1.le)]
    have hmono : MonotoneOn (fun v => -D v) (Set.Icc s1 s2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc s1 s2) hcont
        (fun v hv => by
          rw [interior_Icc] at hv
          exact (hD_deriv v (le_trans hs1 hv.1.le)).neg.differentiableAt.differentiableWithinAt)
        hderiv_nn
    have hle := hmono ⟨le_rfl, hs12⟩ ⟨hs12, le_rfl⟩ hs12
    linarith
  have hnn : ∀ v : ℝ, s0 ≤ v → 0 ≤ D v := by
    intro v hv
    by_contra hlt
    push Not at hlt
    obtain ⟨w0, hw0⟩ := eventually_atTop.1
      (hD_tend.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < -D v)))
    let w : ℝ := max v w0
    have hDw := hw0 w (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hDw
    have hanti_vw := hanti v w hv (le_max_left _ _)
    linarith
  exact ⟨hanti, hnn⟩

/-- Unconditional weighted-integral and Cauchy-Schwarz estimate for `∫_{s}^{∞} √(I v) dv`
(`paper/generic-type-i.tex:4305-4345`): if `D' = -2 I ≤ 0`, `D → 0`, and
`D(v) ≤ 1/(6 v³) + C v^{-4+η}` on `v ≥ s1 ≥ 1` with `0 < η < 1`, then for all `s ≥ s1`,
`∫ v in Ioi s, √(I v) ≤ 1/(2s) + (C/2 + C/(2-η)) s^{-2+η}`. -/
theorem sec08_sqrt_defect_integral_of_D_bound {s1 C η : ℝ} (hs1 : 1 ≤ s1) (hC : 0 ≤ C)
    (hη0 : 0 < η) (hη1 : η < 1) {D I : ℝ → ℝ}
    (hD_deriv : ∀ v : ℝ, s1 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s1 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0))
    (hD_bnd : ∀ v : ℝ, s1 ≤ v → D v ≤ 1 / (6 * v ^ 3) + C * Real.rpow v (-4 + η)) :
    ∀ s : ℝ, s1 ≤ s →
      IntegrableOn (fun v : ℝ => Real.sqrt (I v)) (Set.Ioi s) volume ∧
      (∫ v : ℝ in Set.Ioi s, Real.sqrt (I v) ∂volume) ≤
        1 / (2 * s) + (C / 2 + C / (2 - η)) * Real.rpow s (-2 + η) := by
  have ⟨_hanti, hD_nn⟩ := sec08_nonneg_antitone_of_deriv_nonpos_tendsto hD_deriv hI_nn hD_tend
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hs1 hs)
  have hderiv_neg : IntegrableOn (fun v : ℝ => -2 * I v) (Set.Ioi s) volume :=
    integrableOn_Ioi_deriv_of_nonpos' (fun v hv => hD_deriv v (le_trans hs hv))
      (fun v hv => by linarith [hI_nn v (le_trans hs hv.out.le)]) hD_tend
  have hI_int : IntegrableOn I (Set.Ioi s) volume := by
    have hfun : I = fun v : ℝ => (-(1 / 2 : ℝ)) * (-2 * I v) := by funext v; ring
    rw [hfun]
    exact hderiv_neg.const_mul (-(1 / 2 : ℝ))
  have hvD_int : IntegrableOn (fun v : ℝ => v * D v) (Set.Ioi s) volume := by
    have hint1 : IntegrableOn (fun v : ℝ => (1 / 6 : ℝ) * Real.rpow v (-2))
        (Set.Ioi s) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs_pos).const_mul (1 / 6 : ℝ)
    have hint2 : IntegrableOn (fun v : ℝ => C * Real.rpow v (-3 + η)) (Set.Ioi s) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-3 + η : ℝ) < -1) hs_pos).const_mul C
    have h12 : IntegrableOn (fun v : ℝ =>
          (1 / 6 : ℝ) * Real.rpow v (-2) + C * Real.rpow v (-3 + η)) (Set.Ioi s) volume :=
      hint1.add hint2
    refine Integrable.mono' h12 ?_ ?_
    · have hcont : ContinuousOn (fun v : ℝ => v * D v) (Set.Ici s) := fun v hv =>
        (continuousAt_id.mul (hD_deriv v (le_trans hs hv)).continuousAt).continuousWithinAt
      exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_ge : s1 ≤ v := le_trans hs hv.out.le
      have hv_pos : 0 < v := lt_trans hs_pos hv.out
      have hnn := mul_nonneg hv_pos.le (hD_nn v hv_ge)
      have h16 : v * (1 / (6 * v ^ 3)) = (1 / 6 : ℝ) * Real.rpow v (-2) := by
        rw [show Real.rpow v (-2) = v⁻¹ ^ 2 by
          change v ^ (-(2 : ℝ)) = _
          rw [Real.rpow_neg hv_pos.le, Real.rpow_two, inv_pow]]
        field_simp [hv_pos.ne']
      have hrp : v * (C * Real.rpow v (-4 + η)) = C * Real.rpow v (-3 + η) := by
        have h1 : v * v ^ (-4 + η) = v ^ (-3 + η) := by
          nth_rw 1 [← Real.rpow_one v]
          rw [← Real.rpow_add hv_pos]
          congr 1; ring
        change v * (C * v ^ (-4 + η)) = C * v ^ (-3 + η)
        rw [← mul_left_comm, h1]
      have hle := mul_le_mul_of_nonneg_left (hD_bnd v hv_ge) hv_pos.le
      rw [mul_add, h16, hrp] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
  have hvD_integral_le : (∫ v : ℝ in Set.Ioi s, v * D v ∂volume) ≤
      1 / (6 * s) + (C / (2 - η)) * Real.rpow s (-2 + η) := by
    have hi1 : (∫ v : ℝ in Set.Ioi s, (1 / 6 : ℝ) * Real.rpow v (-2) ∂volume) = 1 / (6 * s) := by
      rw [MeasureTheory.integral_const_mul]
      change (1 / 6 : ℝ) * (∫ t : ℝ in Set.Ioi s, t ^ (-2 : ℝ)) = 1 / (6 * s)
      rw [integral_Ioi_rpow_of_lt (by norm_num) hs_pos, show (-2 + 1 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
      field_simp [hs_pos.ne']
    have hi2 : (∫ v : ℝ in Set.Ioi s, C * Real.rpow v (-3 + η) ∂volume) =
        (C / (2 - η)) * Real.rpow s (-2 + η) := by
      rw [MeasureTheory.integral_const_mul]
      change C * (∫ t : ℝ in Set.Ioi s, t ^ (-3 + η)) = (C / (2 - η)) * s ^ (-2 + η)
      rw [integral_Ioi_rpow_of_lt (by linarith : (-3 + η : ℝ) < -1) hs_pos,
        show (-3 + η + 1 : ℝ) = -2 + η by ring]
      field_simp [show (-2 + η : ℝ) ≠ 0 by linarith, show (2 - η : ℝ) ≠ 0 by linarith]
      ring
    have hint1 : IntegrableOn (fun v : ℝ => (1 / 6 : ℝ) * Real.rpow v (-2))
        (Set.Ioi s) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs_pos).const_mul (1 / 6 : ℝ)
    have hint2 : IntegrableOn (fun v : ℝ => C * Real.rpow v (-3 + η)) (Set.Ioi s) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-3 + η : ℝ) < -1) hs_pos).const_mul C
    have hm : (∫ v : ℝ in Set.Ioi s, v * D v ∂volume) ≤
        ∫ v : ℝ in Set.Ioi s,
          ((1 / 6 : ℝ) * Real.rpow v (-2) + C * Real.rpow v (-3 + η)) ∂volume := by
      refine integral_mono_ae hvD_int (hint1.add hint2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_ge : s1 ≤ v := le_trans hs hv.out.le
      have hv_pos : 0 < v := lt_trans hs_pos hv.out
      have hle := mul_le_mul_of_nonneg_left (hD_bnd v hv_ge) hv_pos.le
      have h16 : v * (1 / (6 * v ^ 3)) = (1 / 6 : ℝ) * Real.rpow v (-2) := by
        rw [show Real.rpow v (-2) = v⁻¹ ^ 2 by
          change v ^ (-(2 : ℝ)) = _; rw [Real.rpow_neg hv_pos.le, Real.rpow_two, inv_pow]]
        field_simp [hv_pos.ne']
      have hrp : v * (C * Real.rpow v (-4 + η)) = C * Real.rpow v (-3 + η) := by
        have h1 : v * v ^ (-4 + η) = v ^ (-3 + η) := by
          nth_rw 1 [← Real.rpow_one v]
          rw [← Real.rpow_add hv_pos]; congr 1; ring
        change v * (C * v ^ (-4 + η)) = C * v ^ (-3 + η)
        rw [← mul_left_comm, h1]
      rwa [mul_add, h16, hrp] at hle
    rw [integral_add hint1 hint2, hi1, hi2] at hm
    exact hm
  let Bw : ℝ := 1 / (4 * s) + (C / 2 + C / (2 - η)) * Real.rpow s (-2 + η)
  have hv2I_interval : ∀ T : ℝ, s ≤ T →
      IntegrableOn (fun v : ℝ => v ^ 2 * I v) (Set.Ioc s T) volume ∧
      (∫ v in s..T, ‖v ^ 2 * I v‖) ≤ Bw := by
    intro T hsT
    have hI_oc : IntegrableOn I (Set.Ioc s T) volume :=
      hI_int.mono_set Set.Ioc_subset_Ioi_self
    have hv2I_oc : IntegrableOn (fun v : ℝ => v ^ 2 * I v) (Set.Ioc s T) volume := by
      refine Integrable.mono' (hI_oc.const_mul (T ^ 2)) ?_ ?_
      · exact ((continuous_pow 2).aestronglyMeasurable.mul hI_oc.1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have hv_nn : 0 ≤ v := le_trans hs_pos.le hv.1.le
        have hI_v : 0 ≤ I v := hI_nn v (le_trans hs hv.1.le)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg v) hI_v)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv_nn hv.2 2) hI_v
    have hvD_ii : IntervalIntegrable (fun v : ℝ => 2 * v * D v) volume s T := by
      have hcont : ContinuousOn (fun v : ℝ => 2 * v * D v) (Set.Icc s T) := fun v hv =>
        ((continuousAt_const.mul continuousAt_id).mul
          (hD_deriv v (le_trans hs hv.1)).continuousAt).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc hsT
    have hv2I_ii : IntervalIntegrable (fun v : ℝ => 2 * v ^ 2 * I v) volume s T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsT]
      exact (hv2I_oc.const_mul 2).congr (Filter.Eventually.of_forall fun v => by ring)
    have hftc : (∫ v in s..T, (2 * v * D v - 2 * v ^ 2 * I v)) = T ^ 2 * D T - s ^ 2 * D s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun v : ℝ => v ^ 2 * D v)
        hsT ?_ ?_ (hvD_ii.sub hv2I_ii)
      · intro v hv
        exact ((continuousAt_id.pow 2).mul
          (hD_deriv v (le_trans hs hv.1)).continuousAt).continuousWithinAt
      · intro v hv
        have hd := (hasDerivAt_pow 2 v).mul (hD_deriv v (le_trans hs hv.1.le))
        convert hd using 1; ring
    rw [intervalIntegral.integral_sub hvD_ii hv2I_ii] at hftc
    have hTD_nn : 0 ≤ T ^ 2 * D T :=
      mul_nonneg (sq_nonneg T) (hD_nn T (le_trans hs hsT))
    have hvD_sT_le : (∫ v in s..T, 2 * v * D v) ≤
        2 * (1 / (6 * s) + (C / (2 - η)) * Real.rpow s (-2 + η)) := by
      rw [show (fun v : ℝ => 2 * v * D v) = fun v => 2 * (v * D v) by funext v; ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hsT]
      have hm : (∫ v in Set.Ioc s T, v * D v) ≤ ∫ v in Set.Ioi s, v * D v := by
        refine MeasureTheory.setIntegral_mono_set hvD_int ?_
          (Eventually.of_forall fun _ hx => hx.1)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          exact mul_nonneg (lt_trans hs_pos hv.out).le (hD_nn v (le_trans hs hv.out.le))
      linarith [hm, hvD_integral_le]
    have hsD_le : s ^ 2 * D s ≤ 1 / (6 * s) + C * Real.rpow s (-2 + η) := by
      have h16 : s ^ 2 * (1 / (6 * s ^ 3)) = 1 / (6 * s) := by field_simp [hs_pos.ne']
      have hrp : s ^ 2 * (C * Real.rpow s (-4 + η)) = C * Real.rpow s (-2 + η) := by
        have h1 : s ^ (2 : ℝ) * s ^ (-4 + η) = s ^ (-2 + η) := by
          rw [← Real.rpow_add hs_pos]; congr 1; ring
        change s ^ 2 * (C * s ^ (-4 + η)) = C * s ^ (-2 + η)
        rw [← Real.rpow_two s, ← mul_left_comm, h1]
      have h := mul_le_mul_of_nonneg_left (hD_bnd s hs) (sq_nonneg s)
      rwa [mul_add, h16, hrp] at h
    have hv2I_eq : (∫ v in s..T, 2 * v ^ 2 * I v) = 2 * ∫ v in s..T, v ^ 2 * I v := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext v; ring
    have hnorm_eq : (∫ v in s..T, ‖v ^ 2 * I v‖) = ∫ v in s..T, v ^ 2 * I v := by
      rw [intervalIntegral.integral_of_le hsT, intervalIntegral.integral_of_le hsT]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (hI_nn v (le_trans hs hv.1.le)))]
    refine ⟨hv2I_oc, ?_⟩
    rw [hnorm_eq]
    rw [hv2I_eq] at hftc
    have h16_14 : 1 / (6 * s) + 2 * (1 / (6 * s)) = 2 * (1 / (4 * s)) := by
      field_simp [hs_pos.ne']; ring
    dsimp only [Bw]
    linarith
  have hv2I_int : IntegrableOn (fun v : ℝ => v ^ 2 * I v) (Set.Ioi s) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded Bw s (fun T => ?_) tendsto_id ?_
    · by_cases hsT : s ≤ T
      · exact (hv2I_interval T hsT).1
      · change IntegrableOn (fun v : ℝ => v ^ 2 * I v) (Set.Ioc s T) volume
        rw [Set.Ioc_eq_empty (not_lt.mpr (not_le.mp hsT).le)]
        exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop s] with T hsT
      exact (hv2I_interval T hsT).2
  have hv2I_bd : (∫ v : ℝ in Set.Ioi s, v ^ 2 * I v ∂volume) ≤ Bw := by
    have ht : Tendsto (fun T : ℝ => ∫ x in s..T, x ^ 2 * I x) atTop
        (𝓝 (∫ x in Set.Ioi s, x ^ 2 * I x ∂volume)) :=
      intervalIntegral_tendsto_integral_Ioi s hv2I_int tendsto_id
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop s] with T hsT
    have hnorm_eq : (∫ v in s..T, ‖v ^ 2 * I v‖) = ∫ v in s..T, v ^ 2 * I v := by
      rw [intervalIntegral.integral_of_le hsT, intervalIntegral.integral_of_le hsT]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (hI_nn v (le_trans hs hv.1.le)))]
    linarith [(hv2I_interval T hsT).2]
  let μ : Measure ℝ := volume.restrict (Set.Ioi s)
  let f : ℝ → ℝ := fun v => v * Real.sqrt (I v)
  let g : ℝ → ℝ := fun v => v⁻¹
  have hf_meas : AEStronglyMeasurable f μ :=
    continuous_id.aestronglyMeasurable.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hI_int.1)
  have hg_meas : AEStronglyMeasurable g μ := measurable_id.inv.aestronglyMeasurable
  have hf_sq : Integrable (fun v : ℝ => f v ^ 2) μ := by
    refine hv2I_int.congr_fun ?_ measurableSet_Ioi
    intro v hv
    have hI_v : 0 ≤ I v := hI_nn v (le_trans hs hv.le)
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt hI_v]
  have hg_sq : Integrable (fun v : ℝ => g v ^ 2) μ := by
    have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs_pos
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro v hv
    have hv_pos : 0 < v := lt_trans hs_pos hv
    dsimp only [g]
    change v ^ (-(2 : ℝ)) = v⁻¹ ^ 2
    rw [Real.rpow_neg hv_pos.le, Real.rpow_two, inv_pow]
  have hf_lp2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  have hg_lp2 : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg_meas).mpr hg_sq
  have hf_lp : MemLp f (ENNReal.ofReal 2) μ := by rwa [ENNReal.ofReal_ofNat]
  have hg_lp : MemLp g (ENNReal.ofReal 2) μ := by rwa [ENNReal.ofReal_ofNat]
  have hsqrt_int : IntegrableOn (fun v : ℝ => Real.sqrt (I v)) (Set.Ioi s) volume := by
    have hfg := hf_lp2.integrable_mul hg_lp2
    refine hfg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_ne : v ≠ 0 := (lt_trans hs_pos hv).ne'
    dsimp only [f, g]
    rw [Pi.mul_apply]
    field_simp [hv_ne]
  refine ⟨hsqrt_int, ?_⟩
  have hf_nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (lt_trans hs_pos hv).le (Real.sqrt_nonneg _)
  have hg_nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact inv_nonneg.mpr (lt_trans hs_pos hv).le
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    hf_nn hg_nn hf_lp hg_lp
  have hLHS : (∫ v in Set.Ioi s, Real.sqrt (I v) ∂volume) = ∫ v, f v * g v ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv_ne : v ≠ 0 := (lt_trans hs_pos hv).ne'
    dsimp only [f, g]
    field_simp [hv_ne]
  have hf2_eq : (∫ v, f v ^ (2 : ℝ) ∂μ) = ∫ v in Set.Ioi s, v ^ 2 * I v ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hI_v : 0 ≤ I v := hI_nn v (le_trans hs hv.le)
    dsimp only [f]
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt hI_v]
  have hg2_eq : (∫ v, g v ^ (2 : ℝ) ∂μ) = s⁻¹ := by
    have h1 : (∫ v, g v ^ (2 : ℝ) ∂μ) = ∫ t : ℝ in Set.Ioi s, t ^ (-2 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv_pos : 0 < v := lt_trans hs_pos hv
      dsimp only [g]
      rw [Real.rpow_two]
      change (v⁻¹) ^ 2 = v ^ (-(2 : ℝ))
      rw [Real.rpow_neg hv_pos.le, Real.rpow_two, inv_pow]
    rw [h1, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs_pos,
      show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  rw [← hLHS, hf2_eq, hg2_eq] at hcs
  have hsq_le : ((∫ v in Set.Ioi s, v ^ 2 * I v ∂volume) ^ (1 / (2 : ℝ))) *
      ((s⁻¹) ^ (1 / (2 : ℝ))) ≤ 1 / (2 * s) + (C / 2 + C / (2 - η)) * Real.rpow s (-2 + η) := by
    have hv2I_nn : 0 ≤ ∫ v in Set.Ioi s, v ^ 2 * I v ∂volume :=
      setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (sq_nonneg v) (hI_nn v (le_trans hs hv.le))
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hv2I_nn]
    let K : ℝ := C / 2 + C / (2 - η)
    have hK : 0 ≤ K := add_nonneg (by positivity) (div_nonneg hC (by linarith))
    change Real.sqrt ((∫ v in Set.Ioi s, v ^ 2 * I v ∂volume) * s⁻¹) ≤
      1 / (2 * s) + K * Real.rpow s (-2 + η)
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (by positivity)
      (mul_nonneg hK (Real.rpow_nonneg hs_pos.le _)), ?_⟩
    have hprod_le : (∫ v in Set.Ioi s, v ^ 2 * I v ∂volume) * s⁻¹ ≤ Bw * s⁻¹ :=
      mul_le_mul_of_nonneg_right hv2I_bd (inv_nonneg.mpr hs_pos.le)
    have hBw_eq : Bw * s⁻¹ = (1 / (2 * s)) ^ 2 + K * Real.rpow s (-3 + η) := by
      have hrp : Real.rpow s (-2 + η) * s⁻¹ = Real.rpow s (-3 + η) := by
        change s ^ (-2 + η) * s⁻¹ = s ^ (-3 + η)
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos]; congr 1; ring
      dsimp only [Bw, K]
      rw [add_mul, mul_assoc, hrp]
      ring_nf
    have hK2 : K * Real.rpow s (-3 + η) ≤ 2 * (1 / (2 * s)) * (K * Real.rpow s (-2 + η)) := by
      have h21 : 2 * (1 / (2 * s)) * (K * Real.rpow s (-2 + η)) =
          K * (s⁻¹ * Real.rpow s (-2 + η)) := by field_simp [hs_pos.ne']
      have hrp : s⁻¹ * Real.rpow s (-2 + η) = Real.rpow s (-3 + η) := by
        change s⁻¹ * s ^ (-2 + η) = s ^ (-3 + η)
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos]; congr 1; ring
      rw [h21, hrp]
    have hsq_exp : (1 / (2 * s) + K * Real.rpow s (-2 + η)) ^ 2 =
        (1 / (2 * s)) ^ 2 + 2 * (1 / (2 * s)) * (K * Real.rpow s (-2 + η)) +
          (K * Real.rpow s (-2 + η)) ^ 2 := by ring
    linarith [sq_nonneg (K * Real.rpow s (-2 + η))]
  exact le_trans hcs hsq_le

lemma sec08_inv_one_sub_cube_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((1 - t) ^ 3)⁻¹ ≤ 1 + 24 * t := by
  have hpos3 : 0 < (1 - t) ^ 3 := pow_pos (by linarith) 3
  have hge18 : (1 / 8 : ℝ) ≤ (1 - t) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - t) 3
    linarith
  have hdiff : 1 - (1 - t) ^ 3 ≤ 3 * t := by
    have : 1 - (1 - t) ^ 3 = t * (3 - 3 * t + t ^ 2) := by ring
    have h3tt : 3 - 3 * t + t ^ 2 ≤ 3 := by nlinarith
    rw [this]
    calc t * (3 - 3 * t + t ^ 2) ≤ t * 3 := mul_le_mul_of_nonneg_left h3tt ht0
      _ = 3 * t := by ring
  rw [inv_le_iff_one_le_mul₀ hpos3]
  have hmul : 1 ≤ (1 - t) ^ 3 + 3 * t := by linarith
  have h24 : 3 * t ≤ 24 * t * (1 - t) ^ 3 := by nlinarith
  linarith

lemma sec08_sharp_gradient_D_bound {s0 C0 δ : ℝ} (hs0 : 1 ≤ s0) (hC0 : 0 ≤ C0)
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) {D I : ℝ → ℝ}
    (hD_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0))
    (hD_I : ∀ v : ℝ, s0 ≤ v →
      D v ≤ (Real.sqrt 2 / 3) * Real.rpow (I v) (3 / 4 : ℝ) +
        C0 * Real.rpow (I v) (1 - δ)) :
    ∃ C s3 : ℝ, 0 ≤ C ∧ s0 ≤ s3 ∧ 1 ≤ s3 ∧
      ∀ s : ℝ, s3 ≤ s → D s ≤ 1 / (6 * s ^ 3) + C * Real.rpow s (-4 + 4 * δ) := by
  have ⟨hD_anti, hD_nn⟩ := sec08_nonneg_antitone_of_deriv_nonpos_tendsto hD_deriv hI_nn hD_tend
  let a : ℝ := Real.sqrt 2 / 3
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let γ : ℝ := (1 - 4 * δ) / 3
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  let K2 : ℝ := C0 * Real.rpow (3 / Real.sqrt 2) ((4 / 3 : ℝ) * (1 - δ))
  have hK2_nn : 0 ≤ K2 := mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
  have hconst_id : (2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) = Real.rpow a (4 / 3 : ℝ) := by
    have hL3 : ((2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ))) ^ 3 = 4 / 81 := by
      have hr : (Real.rpow 6 (-(1 / 3 : ℝ))) ^ 3 = 6⁻¹ := by
        change ((6 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 6⁻¹
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num
      rw [mul_pow, hr]; norm_num
    have hR3 : (Real.rpow a (4 / 3 : ℝ)) ^ 3 = 4 / 81 := by
      have ha4 : a ^ (4 : ℝ) = 4 / 81 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only [a]
        rw [div_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num
      change (a ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = 4 / 81
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le,
        show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℝ) by norm_num]
      exact ha4
    exact (pow_left_inj₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg ha_pos.le _) (by norm_num : 3 ≠ 0)).mp (hL3.trans hR3.symm)
  let phi : ℝ → ℝ := fun v => Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D v) (-(1 / 3 : ℝ))
  have hphi_deriv_lb : ∀ v : ℝ, s0 ≤ v → 0 < D v → K2 * Real.rpow (D v) γ ≤ 1 / 2 →
      HasDerivAt phi
          ((2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D v) (-(4 / 3 : ℝ)) * I v) v ∧
        1 - 2 * K2 * Real.rpow (D v) γ ≤
          (2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D v) (-(4 / 3 : ℝ)) * I v := by
    intro v hv hDv hsmall
    have hDrpow := (Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hDv.ne')).comp v
      (hD_deriv v hv)
    have hphi_v : HasDerivAt phi
        ((2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D v) (-(4 / 3 : ℝ)) * I v) v := by
      change HasDerivAt (fun t => Real.rpow 6 (-(1 / 3 : ℝ)) * (D t) ^ (-(1 / 3 : ℝ))) _ v
      change HasDerivAt (fun t => (D t) ^ (-(1 / 3 : ℝ))) _ v at hDrpow
      convert hDrpow.const_mul (Real.rpow 6 (-(1 / 3 : ℝ))) using 1
      change (2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * (D v ^ (-(4 / 3 : ℝ))) * I v =
        Real.rpow 6 (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ) * D v ^ (-(1 / 3 : ℝ) - 1) * (-2 * I v))
      rw [show (-(1 / 3 : ℝ) - 1) = -(4 / 3 : ℝ) by norm_num]
      ring
    refine ⟨hphi_v, ?_⟩
    have hIv_nn := hI_nn v hv
    let y : ℝ := Real.rpow (I v) (3 / 4 : ℝ)
    have hy_nn : 0 ≤ y := Real.rpow_nonneg hIv_nn _
    have hy43 : Real.rpow y (4 / 3 : ℝ) = I v := by
      change (I v ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = I v
      rw [← Real.rpow_mul hIv_nn]; norm_num
    have hy_delta : Real.rpow y ((4 / 3 : ℝ) * (1 - δ)) = Real.rpow (I v) (1 - δ) := by
      change (I v ^ (3 / 4 : ℝ)) ^ ((4 / 3 : ℝ) * (1 - δ)) = I v ^ (1 - δ)
      rw [← Real.rpow_mul hIv_nn]
      congr 1; ring
    have hprod_id : (2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) *
          Real.rpow (D v) (-(4 / 3 : ℝ)) * I v =
        Real.rpow (a * y / D v) (4 / 3 : ℝ) := by
      rw [hconst_id, ← hy43]
      change a ^ (4 / 3 : ℝ) * D v ^ (-(4 / 3 : ℝ)) * y ^ (4 / 3 : ℝ) = (a * y / D v) ^ (4 / 3 : ℝ)
      rw [Real.rpow_neg hDv.le, ← Real.inv_rpow hDv.le]
      rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hDv.le) hy_nn,
        ← Real.mul_rpow ha_pos.le (mul_nonneg (inv_nonneg.mpr hDv.le) hy_nn)]
      congr 1; ring
    rw [hprod_id]
    by_cases hbig : D v ≤ a * y
    · have h1 : 1 ≤ a * y / D v := (one_le_div hDv).mpr hbig
      have hr1 : 1 ≤ Real.rpow (a * y / D v) (4 / 3 : ℝ) :=
        Real.one_le_rpow h1 (by norm_num)
      have hK2_n : 0 ≤ 2 * K2 * Real.rpow (D v) γ :=
        mul_nonneg (mul_nonneg (by norm_num) hK2_nn) (Real.rpow_nonneg hDv.le _)
      linarith
    · push Not at hbig
      have hy_lt : y ≤ (3 / Real.sqrt 2) * D v := by
        have h : y < (3 / Real.sqrt 2) * D v := by
          have : a * (3 / Real.sqrt 2) = 1 := by
            dsimp only [a]
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          nlinarith
        exact h.le
      have hrem_le : C0 * Real.rpow (I v) (1 - δ) ≤ K2 * Real.rpow (D v) (1 + γ) := by
        rw [← hy_delta]
        have heq1 : (4 / 3 : ℝ) * (1 - δ) = 1 + γ := by dsimp only [γ]; ring
        rw [heq1]
        have hrp := Real.rpow_le_rpow hy_nn hy_lt (by dsimp only [γ]; linarith : 0 ≤ 1 + γ)
        change C0 * y ^ (1 + γ) ≤ K2 * D v ^ (1 + γ)
        rw [Real.mul_rpow (by positivity) hDv.le] at hrp
        calc C0 * y ^ (1 + γ) ≤ C0 * ((3 / Real.sqrt 2) ^ (1 + γ) * D v ^ (1 + γ)) :=
              mul_le_mul_of_nonneg_left hrp hC0
          _ = C0 * (3 / Real.sqrt 2) ^ ((4 / 3 : ℝ) * (1 - δ)) * D v ^ (1 + γ) := by
              rw [heq1]; ring
          _ = K2 * D v ^ (1 + γ) := rfl
      have hDv_split : Real.rpow (D v) (1 + γ) = D v * Real.rpow (D v) γ := by
        change D v ^ (1 + γ) = D v * D v ^ γ
        rw [Real.rpow_add hDv, Real.rpow_one]
      have hDI_v := hD_I v hv
      change D v ≤ a * y + C0 * Real.rpow (I v) (1 - δ) at hDI_v
      have hay_lb : D v * (1 - K2 * Real.rpow (D v) γ) ≤ a * y := by
        rw [hDv_split] at hrem_le
        linarith
      have hquot_lb : 1 - K2 * Real.rpow (D v) γ ≤ a * y / D v :=
        (le_div_iff₀ hDv).mpr (by linarith)
      have ht_nn : 0 ≤ K2 * Real.rpow (D v) γ := mul_nonneg hK2_nn (Real.rpow_nonneg hDv.le _)
      have h1mt_pos : 0 < 1 - K2 * Real.rpow (D v) γ := by linarith
      have h1mt_le1 : 1 - K2 * Real.rpow (D v) γ ≤ 1 := by linarith
      have hrp1 : Real.rpow (1 - K2 * Real.rpow (D v) γ) (4 / 3 : ℝ) ≤
          Real.rpow (a * y / D v) (4 / 3 : ℝ) :=
        Real.rpow_le_rpow h1mt_pos.le hquot_lb (by norm_num)
      have hrp2 : (1 - K2 * Real.rpow (D v) γ) ^ 2 ≤
          Real.rpow (1 - K2 * Real.rpow (D v) γ) (4 / 3 : ℝ) := by
        rw [← Real.rpow_two (1 - K2 * Real.rpow (D v) γ)]
        exact Real.rpow_le_rpow_of_exponent_ge h1mt_pos h1mt_le1 (by norm_num)
      have hsq_lb : 1 - 2 * K2 * Real.rpow (D v) γ ≤ (1 - K2 * Real.rpow (D v) γ) ^ 2 := by
        nlinarith [sq_nonneg (K2 * Real.rpow (D v) γ)]
      linarith
  obtain ⟨s_sm, hs_sm⟩ := eventually_atTop.1
    (((hD_tend.rpow tendsto_const_nhds (Or.inr hγ_pos)).const_mul K2).eventually
      (gt_mem_nhds (by simp [Real.zero_rpow hγ_pos.ne'] : K2 * (0 : ℝ) ^ γ < 1 / 4)))
  let s1 : ℝ := max s0 s_sm
  have hs1_ge0 : s0 ≤ s1 := le_max_left _ _
  have hs1_1 : 1 ≤ s1 := le_trans hs0 hs1_ge0
  have hsmall_all : ∀ v : ℝ, s1 ≤ v → K2 * Real.rpow (D v) γ ≤ 1 / 4 := fun v hv =>
    (hs_sm v (le_trans (le_max_right _ _) hv)).le
  let c_shift : ℝ := if h : 0 < D s1 then phi s1 - s1 / 2 else 0
  let s2 : ℝ := max s1 (6 * |c_shift| + 1)
  have hs2_1 : s1 ≤ s2 := le_max_left _ _
  have hD_coarse : ∀ v : ℝ, s2 ≤ v → D v ≤ (9 / 2 : ℝ) * Real.rpow v (-3) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one (le_trans hs1_1 (le_trans hs2_1 hv))
    by_cases hDv : D v = 0
    · rw [hDv]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hv_pos.le _)
    · have hDv_pos : 0 < D v := lt_of_le_of_ne (hD_nn v (le_trans hs1_ge0 (le_trans hs2_1 hv)))
        (Ne.symm hDv)
      have hDs1_pos : 0 < D s1 := lt_of_lt_of_le hDv_pos (hD_anti s1 v hs1_ge0 (le_trans hs2_1 hv))
      have hmono : MonotoneOn (fun w : ℝ => phi w - w / 2) (Set.Icc s1 v) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s1 v) ?_ ?_ ?_
        · intro w hw
          have hDw : 0 < D w := lt_of_lt_of_le hDv_pos (hD_anti w v (le_trans hs1_ge0 hw.1) hw.2)
          have hsmw : K2 * Real.rpow (D w) γ ≤ 1 / 2 := by linarith [hsmall_all w hw.1]
          have hd := (hphi_deriv_lb w (le_trans hs1_ge0 hw.1) hDw hsmw).1.sub
            ((hasDerivAt_id w).div_const 2)
          exact hd.continuousAt.continuousWithinAt
        · intro w hw
          rw [interior_Icc] at hw
          have hDw : 0 < D w :=
            lt_of_lt_of_le hDv_pos (hD_anti w v (le_trans hs1_ge0 hw.1.le) hw.2.le)
          have hsmw : K2 * Real.rpow (D w) γ ≤ 1 / 2 := by linarith [hsmall_all w hw.1.le]
          have hd := (hphi_deriv_lb w (le_trans hs1_ge0 hw.1.le) hDw hsmw).1.sub
            ((hasDerivAt_id w).div_const 2)
          exact hd.differentiableAt.differentiableWithinAt
        · intro w hw
          rw [interior_Icc] at hw
          have hDw : 0 < D w :=
            lt_of_lt_of_le hDv_pos (hD_anti w v (le_trans hs1_ge0 hw.1.le) hw.2.le)
          have hsml := hsmall_all w hw.1.le
          have hpair := hphi_deriv_lb w (le_trans hs1_ge0 hw.1.le) hDw (by linarith)
          have hd : HasDerivAt (fun t => phi t - t / 2)
              ((2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D w) (-(4 / 3 : ℝ)) *
                I w - 1 / 2) w :=
            hpair.1.sub ((hasDerivAt_id w).div_const 2)
          rw [hd.deriv]
          linarith [hpair.2]
      have hle := hmono ⟨le_rfl, le_trans hs2_1 hv⟩ ⟨le_trans hs2_1 hv, le_rfl⟩ (le_trans hs2_1 hv)
      have hc_eq : c_shift = phi s1 - s1 / 2 := by dsimp only [c_shift]; split_ifs; rfl
      have hs2_bd : 6 * |c_shift| ≤ v := by
        have := le_trans (le_max_right s1 (6 * |c_shift| + 1)) hv
        linarith
      have hphi_v : v / 3 ≤ phi v := by
        have h1 : -(v / 6) ≤ c_shift := by linarith [neg_abs_le c_shift]
        linarith
      have hphi_pos : 0 < phi v := lt_of_lt_of_le (by linarith [le_trans hs1_1 (le_trans hs2_1 hv)])
        hphi_v
      have hinv3 : (phi v) ^ (-3 : ℝ) = 6 * D v := by
        change ((6 : ℝ) ^ (-(1 / 3 : ℝ)) * D v ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) = 6 * D v
        rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hDv_pos.le _)]
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hDv_pos.le,
          show (-(1 / 3 : ℝ) * -3) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      have hanti3 := sec08_rpow_anti_of_nonpos (by linarith) hphi_v (by norm_num : (-3 : ℝ) ≤ 0)
      change (phi v) ^ (-3 : ℝ) ≤ (v / 3) ^ (-3 : ℝ) at hanti3
      rw [hinv3] at hanti3
      have hv3_eq : (v / 3) ^ (-3 : ℝ) = 27 * v ^ (-3 : ℝ) := by
        rw [show v / 3 = (1 / 3 : ℝ) * v by ring, Real.mul_rpow (by norm_num) hv_pos.le]
        have h13 : ((1 / 3 : ℝ) ^ (-3 : ℝ)) = 27 := by
          rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          norm_num
        rw [h13]
      rw [hv3_eq] at hanti3
      exact (by linarith : D v ≤ (9 / 2 : ℝ) * v ^ (-3 : ℝ))
  let K3 : ℝ := 2 * K2 * Real.rpow (9 / 2 : ℝ) γ
  have hK3_nn : 0 ≤ K3 :=
    mul_nonneg (mul_nonneg (by norm_num) hK2_nn) (Real.rpow_nonneg (by norm_num) _)
  let c2_shift : ℝ :=
    if h : 0 < D s2 then phi s2 - (s2 - (K3 / (4 * δ)) * Real.rpow s2 (4 * δ)) else 0
  let K4 : ℝ := K3 / (4 * δ) + |c2_shift|
  have hK4_nn : 0 ≤ K4 := add_nonneg (div_nonneg hK3_nn (by linarith)) (abs_nonneg _)
  obtain ⟨s_cut, hs_cut⟩ := eventually_atTop.1
    (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 4 * δ)).const_mul K4).eventually
      (gt_mem_nhds (by simp : K4 * (0 : ℝ) < 1 / 2)))
  let s3 : ℝ := max s2 s_cut
  have hs3_ge2 : s2 ≤ s3 := le_max_left _ _
  have hs3_ge1 : s1 ≤ s3 := le_trans hs2_1 hs3_ge2
  have hs3_ge0 : s0 ≤ s3 := le_trans hs1_ge0 hs3_ge1
  refine ⟨4 * K4, s3, mul_nonneg (by norm_num) hK4_nn, hs3_ge0, le_trans hs1_1 hs3_ge1, ?_⟩
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hs1_1 (le_trans hs3_ge1 hs))
  by_cases hDs : D s = 0
  · rw [hDs]; exact add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) hK4_nn) (Real.rpow_nonneg hs_pos.le _))
  · have hDs_pos : 0 < D s := lt_of_le_of_ne (hD_nn s (le_trans hs3_ge0 hs)) (Ne.symm hDs)
    have hs2_le_s : s2 ≤ s := le_trans hs3_ge2 hs
    have hDs2_pos : 0 < D s2 :=
      lt_of_lt_of_le hDs_pos (hD_anti s2 s (le_trans hs1_ge0 hs2_1) hs2_le_s)
    let rhsfn : ℝ → ℝ := fun w => w - (K3 / (4 * δ)) * Real.rpow w (4 * δ)
    have hd_rhs_fn : ∀ w : ℝ, 0 < w →
        HasDerivAt rhsfn (1 - K3 * Real.rpow w (4 * δ - 1)) w := by
      intro w hw_pos
      have hrp : HasDerivAt (fun t => Real.rpow t (4 * δ))
          ((4 * δ) * Real.rpow w (4 * δ - 1)) w :=
        Real.hasDerivAt_rpow_const (Or.inl hw_pos.ne')
      have h1 : HasDerivAt (fun t : ℝ => t - (K3 / (4 * δ)) * Real.rpow t (4 * δ))
          (1 - (K3 / (4 * δ)) * ((4 * δ) * Real.rpow w (4 * δ - 1))) w :=
        (hasDerivAt_id w).sub (hrp.const_mul (K3 / (4 * δ)))
      change HasDerivAt rhsfn _ w at h1
      convert h1 using 1
      field_simp [hδ0.ne']
    have hmono : MonotoneOn (fun w : ℝ => phi w - rhsfn w) (Set.Icc s2 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s2 s) ?_ ?_ ?_
      · intro w hw
        have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one (le_trans (le_trans hs1_1 hs2_1) hw.1)
        have hDw : 0 < D w := lt_of_lt_of_le hDs_pos
          (hD_anti w s (le_trans (le_trans hs1_ge0 hs2_1) hw.1) hw.2)
        have hsmw : K2 * Real.rpow (D w) γ ≤ 1 / 2 := by
          linarith [hsmall_all w (le_trans hs2_1 hw.1)]
        have hd := (hphi_deriv_lb w (le_trans (le_trans hs1_ge0 hs2_1) hw.1) hDw hsmw).1.sub
          (hd_rhs_fn w hw_pos)
        exact hd.continuousAt.continuousWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        have hw_pos : 0 < w :=
          lt_of_lt_of_le zero_lt_one (le_trans (le_trans hs1_1 hs2_1) hw.1.le)
        have hDw : 0 < D w := lt_of_lt_of_le hDs_pos
          (hD_anti w s (le_trans (le_trans hs1_ge0 hs2_1) hw.1.le) hw.2.le)
        have hsmw : K2 * Real.rpow (D w) γ ≤ 1 / 2 := by
          linarith [hsmall_all w (le_trans hs2_1 hw.1.le)]
        have hd := (hphi_deriv_lb w (le_trans (le_trans hs1_ge0 hs2_1) hw.1.le) hDw hsmw).1.sub
          (hd_rhs_fn w hw_pos)
        exact hd.differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        have hw_pos : 0 < w :=
          lt_of_lt_of_le zero_lt_one (le_trans (le_trans hs1_1 hs2_1) hw.1.le)
        have hDw : 0 < D w := lt_of_lt_of_le hDs_pos
          (hD_anti w s (le_trans (le_trans hs1_ge0 hs2_1) hw.1.le) hw.2.le)
        have hsmw : K2 * Real.rpow (D w) γ ≤ 1 / 2 := by
          linarith [hsmall_all w (le_trans hs2_1 hw.1.le)]
        have hpair := hphi_deriv_lb w (le_trans (le_trans hs1_ge0 hs2_1) hw.1.le) hDw hsmw
        have hd : HasDerivAt (fun t => phi t - rhsfn t)
            ((2 / 3 : ℝ) * Real.rpow 6 (-(1 / 3 : ℝ)) * Real.rpow (D w) (-(4 / 3 : ℝ)) * I w -
              (1 - K3 * Real.rpow w (4 * δ - 1))) w :=
          hpair.1.sub (hd_rhs_fn w hw_pos)
        rw [hd.deriv]
        have hDw_coarse := hD_coarse w hw.1.le
        have hpowγ : 2 * K2 * Real.rpow (D w) γ ≤ K3 * Real.rpow w (4 * δ - 1) := by
          have hr1 := Real.rpow_le_rpow (hD_nn w (le_trans (le_trans hs1_ge0 hs2_1) hw.1.le))
            hDw_coarse hγ_pos.le
          change D w ^ γ ≤ (9 / 2 * w ^ (-3 : ℝ)) ^ γ at hr1
          change 2 * K2 * (D w ^ γ) ≤ K3 * w ^ (4 * δ - 1)
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hw_pos.le _)] at hr1
          have hrw : (w ^ (-3 : ℝ)) ^ γ = w ^ (4 * δ - 1) := by
            rw [← Real.rpow_mul hw_pos.le]
            congr 1; dsimp only [γ]; ring
          rw [hrw] at hr1
          calc 2 * K2 * D w ^ γ ≤ 2 * K2 * ((9 / 2 : ℝ) ^ γ * w ^ (4 * δ - 1)) :=
                mul_le_mul_of_nonneg_left hr1 (mul_nonneg (by norm_num) hK2_nn)
            _ = K3 * w ^ (4 * δ - 1) := by
                change _ = (2 * K2 * (9 / 2 : ℝ) ^ γ) * w ^ (4 * δ - 1)
                ring
        linarith [hpair.2]
    have hle := hmono ⟨le_rfl, hs2_le_s⟩ ⟨hs2_le_s, le_rfl⟩ hs2_le_s
    have hc2_eq : c2_shift = phi s2 - rhsfn s2 := by dsimp only [c2_shift]; split_ifs; rfl
    have hs1_rpow : 1 ≤ Real.rpow s (4 * δ) :=
      Real.one_le_rpow (le_trans (le_trans hs1_1 hs3_ge1) hs) (by positivity)
    have hc2_bd : -(|c2_shift| * Real.rpow s (4 * δ)) ≤ c2_shift := by
      have h1 : |c2_shift| ≤ |c2_shift| * Real.rpow s (4 * δ) := le_mul_of_one_le_right
        (abs_nonneg _) hs1_rpow
      linarith [neg_abs_le c2_shift]
    let t : ℝ := K4 * Real.rpow s (-(1 - 4 * δ))
    have ht_nn : 0 ≤ t := mul_nonneg hK4_nn (Real.rpow_nonneg hs_pos.le _)
    have ht_le : t ≤ 1 / 2 := by
      have h := hs_cut s (le_trans (le_max_right s2 s_cut) hs)
      change t < 1 / 2 at h
      exact h.le
    have hphi_s : s * (1 - t) ≤ phi s := by
      have hsK : s * t = K4 * Real.rpow s (4 * δ) := by
        dsimp only [t]
        change s * (K4 * s ^ (-(1 - 4 * δ))) = K4 * s ^ (4 * δ)
        have h1 : s * s ^ (-(1 - 4 * δ)) = s ^ (4 * δ) := by
          nth_rw 1 [← Real.rpow_one s]
          rw [← Real.rpow_add hs_pos]; congr 1; ring
        rw [mul_left_comm, h1]
      have hphi_lb : rhsfn s + c2_shift ≤ phi s := by linarith
      have hrhs_eq : rhsfn s + c2_shift ≥ s - K4 * Real.rpow s (4 * δ) := by
        dsimp only [rhsfn, K4]
        linarith
      linarith
    have hanti3 := sec08_rpow_anti_of_nonpos (mul_pos hs_pos (by linarith)) hphi_s
      (by norm_num : (-3 : ℝ) ≤ 0)
    change (phi s) ^ (-3 : ℝ) ≤ (s * (1 - t)) ^ (-3 : ℝ) at hanti3
    have hinv3 : (phi s) ^ (-3 : ℝ) = 6 * D s := by
      change ((6 : ℝ) ^ (-(1 / 3 : ℝ)) * D s ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) = 6 * D s
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hDs_pos.le _)]
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hDs_pos.le,
        show (-(1 / 3 : ℝ) * -3) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    rw [hinv3] at hanti3
    have hrhs3 : (s * (1 - t)) ^ (-3 : ℝ) = (s ^ 3)⁻¹ * ((1 - t) ^ 3)⁻¹ := by
      rw [Real.mul_rpow hs_pos.le (by linarith), Real.rpow_neg hs_pos.le,
        Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    have h1mt_cub : ((1 - t) ^ 3)⁻¹ ≤ 1 + 24 * t := sec08_inv_one_sub_cube_le ht_nn ht_le
    rw [hrhs3] at hanti3
    have h6Ds : 6 * D s ≤ (s ^ 3)⁻¹ * (1 + 24 * t) :=
      le_trans hanti3 (mul_le_mul_of_nonneg_left h1mt_cub (by positivity))
    have ht_rpow : (s ^ 3)⁻¹ * t = K4 * Real.rpow s (-4 + 4 * δ) := by
      dsimp only [t]
      change (s ^ 3)⁻¹ * (K4 * s ^ (-(1 - 4 * δ))) = K4 * s ^ (-4 + 4 * δ)
      have h1 : (s ^ (-(3 : ℝ))) * s ^ (-(1 - 4 * δ)) = s ^ (-4 + 4 * δ) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      rw [Real.rpow_neg hs_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] at h1
      calc (s ^ 3)⁻¹ * (K4 * s ^ (-(1 - 4 * δ))) = K4 * ((s ^ 3)⁻¹ * s ^ (-(1 - 4 * δ))) := by
            ring
        _ = K4 * s ^ (-4 + 4 * δ) := by rw [h1]
    have h1 : (s ^ 3)⁻¹ * (1 + 24 * t) = (s ^ 3)⁻¹ + 24 * ((s ^ 3)⁻¹ * t) := by ring
    rw [h1, ht_rpow] at h6Ds
    have h16 : (s ^ 3)⁻¹ / 6 = 1 / (6 * s ^ 3) := by field_simp [hs_pos.ne']
    linarith

/-- Unconditional ODE comparison + integrated defect bound for `prop:sharp-instant-gradient`
(`paper/generic-type-i.tex:4290-4360`). Given `-D' = 2 I`, `I ≥ 0`, `D → 0`, and
`D(v) ≤ (√2/3) I(v)^(3/4) + C₀ I(v)^(1-δ)` for `0 < δ < 1/4`, derives both
`D(s) ≤ 1/(6 s³) + C s^{-4+4δ}` and `∫_s^∞ √(I(v)) dv ≤ 1/(2 s) + C s^{-2+4δ}`. -/
theorem sec08_sharp_instant_gradient_ode {s0 C0 δ : ℝ} (hs0 : 1 ≤ s0) (hC0 : 0 ≤ C0)
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) {D I : ℝ → ℝ}
    (hD_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0))
    (hD_I : ∀ v : ℝ, s0 ≤ v →
      D v ≤ (Real.sqrt 2 / 3) * Real.rpow (I v) (3 / 4 : ℝ) +
        C0 * Real.rpow (I v) (1 - δ)) :
    ∃ C s1 : ℝ, 0 ≤ C ∧ s0 ≤ s1 ∧ ∀ s : ℝ, s1 ≤ s →
      D s ≤ 1 / (6 * s ^ 3) + C * Real.rpow s (-4 + 4 * δ) ∧
      IntegrableOn (fun v : ℝ => Real.sqrt (I v)) (Set.Ioi s) volume ∧
      (∫ v : ℝ in Set.Ioi s, Real.sqrt (I v) ∂volume) ≤
        1 / (2 * s) + C * Real.rpow s (-2 + 4 * δ) := by
  obtain ⟨C1, s3, hC1, hs3_ge0, hs3_1, hD_sharp⟩ :=
    sec08_sharp_gradient_D_bound hs0 hC0 hδ0 hδ4 hD_deriv hI_nn hD_tend hD_I
  have hint_res := sec08_sqrt_defect_integral_of_D_bound hs3_1
    hC1 (by positivity : 0 < 4 * δ) (by linarith : 4 * δ < 1)
    (fun v hv => hD_deriv v (le_trans hs3_ge0 hv))
    (fun v hv => hI_nn v (le_trans hs3_ge0 hv)) hD_tend hD_sharp
  let Cf : ℝ := C1 / 2 + C1 / (2 - 4 * δ)
  have hCf_nn : 0 ≤ Cf := add_nonneg (div_nonneg hC1 (by norm_num))
    (div_nonneg hC1 (by linarith))
  have hC1_le : C1 ≤ Cf := by
    have h1 : C1 / (2 - 4 * δ) ≥ C1 / 2 :=
      div_le_div_of_nonneg_left hC1 (by linarith) (by linarith)
    dsimp only [Cf]; linarith
  refine ⟨Cf, s3, hCf_nn, hs3_ge0, fun s hs => ?_⟩
  have hs_nn : 0 ≤ s := le_trans zero_le_one (le_trans hs3_1 hs)
  refine ⟨le_trans (hD_sharp s hs) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hs_nn _))),
    (hint_res s hs).1, (hint_res s hs).2⟩

/-! ## Step 2: Non-circular reduction of `prop:sharp-instant-gradient` and
`prop:integrated-slow-defect` -/

lemma sec08_rpow_three_halves_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.rpow (u + v) (3 / 2 : ℝ) ≤
      Real.rpow u (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.rpow (u + v) (1 / 2 : ℝ) * v := by
  by_cases hv0 : v = 0
  · subst hv0; simp only [add_zero, mul_zero, le_refl]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hcont : ContinuousOn (fun t : ℝ => Real.rpow t (3 / 2 : ℝ)) (Set.Icc u (u + v)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn
    have hder : ∀ t ∈ Set.Ioo u (u + v),
        HasDerivAt (fun x : ℝ => Real.rpow x (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * Real.rpow t (1 / 2 : ℝ)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hu ht.1
      convert Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (x := t) (Or.inl ht_pos.ne') using 1
      norm_num
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ => Real.rpow t (3 / 2 : ℝ))
        (fun t : ℝ => (3 / 2 : ℝ) * Real.rpow t (1 / 2 : ℝ)) (by linarith : u < u + v) hcont hder
    have hc_le : Real.rpow c (1 / 2 : ℝ) ≤ Real.rpow (u + v) (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (lt_of_le_of_lt hu hc.1).le hc.2.le (by norm_num)
    have hdiff_eq : Real.rpow (u + v) (3 / 2 : ℝ) - Real.rpow u (3 / 2 : ℝ) =
        (3 / 2 : ℝ) * Real.rpow c (1 / 2 : ℝ) * v := by
      rw [hslope]
      have huv : (u + v) - u = v := by ring
      rw [huv, div_mul_cancel₀ _ hv_pos.ne']
    have hmul : (3 / 2 : ℝ) * Real.rpow c (1 / 2 : ℝ) * v ≤
        (3 / 2 : ℝ) * Real.rpow (u + v) (1 / 2 : ℝ) * v := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_le (by norm_num)) hv
    linarith

/-- Unconditional pointwise derivation of the sharp `I^{3/4}` inequality from the
`lem:static-cylinder-projection` quadratic bound `32 a² ≤ 4 √I + C_p I^{3/4 - δ}` and the
`lem:cubic-taylor` expansion `D ≤ (32/3) |a|³ + C_p I^{1 - δ}` (no `I^{3/4}` bound assumed). -/
theorem sec08_instant_gradient_of_projection_bound {δ C_p D I a : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hCp : 0 ≤ C_p) (hI_nn : 0 ≤ I) (hI_le1 : I ≤ 1)
    (hproj_sq : 32 * a ^ 2 ≤ 4 * Real.sqrt I + C_p * Real.rpow I (3 / 4 - δ))
    (hD_cub : D ≤ (32 / 3 : ℝ) * |a| ^ 3 + C_p * Real.rpow I (1 - δ)) :
    D ≤ (Real.sqrt 2 / 3) * Real.rpow I (3 / 4 : ℝ) +
      (C_p + 16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32)) * Real.rpow I (1 - δ) := by
  let U : ℝ := (1 / 8 : ℝ) * Real.sqrt I
  let V : ℝ := (C_p / 32 : ℝ) * Real.rpow I (3 / 4 - δ)
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hV_nn : 0 ≤ V := by
    dsimp only [V]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hI_nn _)
  have ha2_le : a ^ 2 ≤ U + V := by dsimp only [U, V]; linarith
  have ha3_eq : |a| ^ 3 = Real.rpow (a ^ 2) (3 / 2 : ℝ) := by
    change |a| ^ 3 = (a ^ 2) ^ (3 / 2 : ℝ)
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (sq_nonneg a)]
    norm_num
  have ha3_le : Real.rpow (a ^ 2) (3 / 2 : ℝ) ≤ Real.rpow (U + V) (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (sq_nonneg a) ha2_le (by norm_num)
  have hrhs_split := sec08_rpow_three_halves_add_le hU_nn hV_nn
  have hU_cube : (32 / 3 : ℝ) * Real.rpow U (3 / 2 : ℝ) =
      (Real.sqrt 2 / 3) * Real.rpow I (3 / 4 : ℝ) := by
    have hc18 : (1 / 8 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 32 := by
      refine (pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) (by positivity)
        (by norm_num : 2 ≠ 0)).mp ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hIsq : (Real.sqrt I) ^ (3 / 2 : ℝ) = I ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hI_nn]
      norm_num
    dsimp only [U]
    change (32 / 3 : ℝ) * ((1 / 8 : ℝ) * Real.sqrt I) ^ (3 / 2 : ℝ) =
      (Real.sqrt 2 / 3) * I ^ (3 / 4 : ℝ)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) (Real.sqrt_nonneg I), hc18, hIsq]
    ring
  have hI_pow : Real.rpow I (3 / 4 - δ) ≤ Real.rpow I (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hI_nn with rfl | hI_pos
    · change (0 : ℝ) ^ (3 / 4 - δ) ≤ (0 : ℝ) ^ (1 / 2 : ℝ)
      rw [Real.zero_rpow (by linarith : (3 / 4 - δ : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge hI_pos hI_le1 (by linarith)
  have hUV_le : U + V ≤ (1 / 8 + C_p / 32) * Real.sqrt I := by
    have h12 : Real.rpow I (1 / 2 : ℝ) = Real.sqrt I := Real.sqrt_eq_rpow I |>.symm
    dsimp only [U, V]
    have hV1 : (C_p / 32) * Real.rpow I (3 / 4 - δ) ≤ (C_p / 32) * Real.sqrt I :=
      mul_le_mul_of_nonneg_left (hI_pow.trans_eq h12) (by positivity)
    linarith
  have hUV_rt : Real.rpow (U + V) (1 / 2 : ℝ) ≤
      Real.sqrt (1 / 8 + C_p / 32) * Real.rpow I (1 / 4 : ℝ) := by
    have h1 : Real.rpow (U + V) (1 / 2 : ℝ) ≤
        Real.rpow ((1 / 8 + C_p / 32) * Real.sqrt I) (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (add_nonneg hU_nn hV_nn) hUV_le (by norm_num)
    refine h1.trans_eq ?_
    change ((1 / 8 + C_p / 32) * Real.sqrt I) ^ (1 / 2 : ℝ) =
      Real.sqrt (1 / 8 + C_p / 32) * I ^ (1 / 4 : ℝ)
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / 8 + C_p / 32) (Real.sqrt_nonneg I),
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow I]
    rw [← Real.rpow_mul hI_nn]
    norm_num
  have hrem_le : (32 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.rpow (U + V) (1 / 2 : ℝ) * V) ≤
      16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) * Real.rpow I (1 - δ) := by
    have hV_nn' : 0 ≤ 16 * V := mul_nonneg (by norm_num) hV_nn
    have h1 : (32 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.rpow (U + V) (1 / 2 : ℝ) * V) =
        Real.rpow (U + V) (1 / 2 : ℝ) * (16 * V) := by ring
    have h2 : Real.rpow (U + V) (1 / 2 : ℝ) * (16 * V) ≤
        (Real.sqrt (1 / 8 + C_p / 32) * Real.rpow I (1 / 4 : ℝ)) * (16 * V) :=
      mul_le_mul_of_nonneg_right hUV_rt hV_nn'
    have hI_exp : Real.rpow I (1 / 4 : ℝ) * Real.rpow I (3 / 4 - δ) = Real.rpow I (1 - δ) := by
      rcases eq_or_lt_of_le hI_nn with rfl | hI_pos
      · change (0 : ℝ) ^ (1 / 4 : ℝ) * (0 : ℝ) ^ (3 / 4 - δ) = (0 : ℝ) ^ (1 - δ)
        rw [Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by linarith : (1 - δ : ℝ) ≠ 0)]
      · change I ^ (1 / 4 : ℝ) * I ^ (3 / 4 - δ) = I ^ (1 - δ)
        rw [← Real.rpow_add hI_pos]
        congr 1; ring
    have h3 : (Real.sqrt (1 / 8 + C_p / 32) * Real.rpow I (1 / 4 : ℝ)) * (16 * V) =
        16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) * Real.rpow I (1 - δ) := by
      dsimp only [V]
      calc (Real.sqrt (1 / 8 + C_p / 32) * Real.rpow I (1 / 4 : ℝ)) *
            (16 * ((C_p / 32) * Real.rpow I (3 / 4 - δ)))
          = 16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) *
              (Real.rpow I (1 / 4 : ℝ) * Real.rpow I (3 / 4 - δ)) := by ring
        _ = 16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) * Real.rpow I (1 - δ) := by
            rw [hI_exp]
    linarith [h1, h2, h3]
  have hcub_all : (32 / 3 : ℝ) * |a| ^ 3 ≤
      (Real.sqrt 2 / 3) * Real.rpow I (3 / 4 : ℝ) +
        16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) * Real.rpow I (1 - δ) := by
    have hm := mul_le_mul_of_nonneg_left (le_trans ha3_le hrhs_split)
      (by norm_num : (0 : ℝ) ≤ 32 / 3)
    rw [← ha3_eq] at hm
    rw [mul_add, hU_cube] at hm
    linarith [hm, hrem_le]
  linarith [hD_cub, hcub_all, show (C_p + 16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32)) *
      Real.rpow I (1 - δ) =
    C_p * Real.rpow I (1 - δ) +
      16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32) * Real.rpow I (1 - δ) by ring]

/-- Upstream pre-`I^{3/4}` geometric and projection inputs required for
`PropSharpInstantGradientStatement`: nonnegativity, `-D' = 2 I → 0`, `I → 0` at cylindrical
tangents, and the quadratic/cubic bounds `32 a² ≤ 4 √I + O(I^{3/4 - δ})` and
`D ≤ (32/3) |a|³ + O(I^{1 - δ})` (from `LemStaticCylinderProjectionStatement` and
`LemCubicTaylorStatementFixed` plus Sections 5--7 collar gluing). Neither `D ≤ (√2/3) I^{3/4}`
nor any asymptotic `s⁻³` / `s⁻¹` bound is assumed. -/
structure Sec08SharpGradientSlicePDEInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    (S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) : Prop where
  nonneg_defect : ∀ s : ℝ, 0 ≤ solitonDefect (S := S) (K := K) z s
  deriv_D : ∃ s0 : ℝ, ∀ s : ℝ, s0 ≤ s →
    HasDerivAt (properD (S := S) (K := K) G z)
      (-2 * solitonDefect (S := S) (K := K) z s) s
  tendsto_D : Tendsto (properD (S := S) (K := K) G z) atTop (𝓝 0)
  tendsto_defect : Tendsto (solitonDefect (S := S) (K := K) z) atTop (𝓝 0)
  proj_and_cubic : ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
    ∃ (a : ℝ → ℝ) (C_p s0 : ℝ), 0 ≤ C_p ∧ ∀ s : ℝ, s0 ≤ s →
      32 * a s ^ 2 ≤ 4 * Real.sqrt (solitonDefect (S := S) (K := K) z s) +
          C_p * Real.rpow (solitonDefect (S := S) (K := K) z s) (3 / 4 - δ) ∧
        properD (S := S) (K := K) G z s ≤
          (32 / 3 : ℝ) * |a s| ^ 3 +
            C_p * Real.rpow (solitonDefect (S := S) (K := K) z s) (1 - δ)

/-- Unconditional `L²` inner-product expansion of `slowDefectIntegrand G z v`:
`slowDefectIntegrand G z v = solitonDefect z v + (1/(4v²)) ∫ ⟨Φ, ξ_v J⟩ + (1/(64v⁴)) ∫ ‖ξ_v J‖²`.
-/
theorem sec08_slowDefectIntegrand_expand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    (S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) {v : ℝ}
    (hI_int : Integrable (fun y : M =>
        Tensor0SBundle.normSq0S (I := I) (M := M) (sliceMetric (S := S) (T := T) v) y 2
          (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
            (slicePotential (S := S) (K := K) z v) y))
      (sliceMeasure (S := S) (K := K) z v))
    (hIJ_int : Integrable (fun y : M =>
        Tensor0SBundle.inner0S (I := I) (M := M) (sliceMetric (S := S) (T := T) v) y 2
          (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
            (slicePotential (S := S) (K := K) z v) y)
          (properXiJ (S := S) (K := K) G z v y))
      (sliceMeasure (S := S) (K := K) z v))
    (hJ_int : Integrable (fun y : M =>
        Tensor0SBundle.normSq0S (I := I) (M := M) (sliceMetric (S := S) (T := T) v) y 2
          (properXiJ (S := S) (K := K) G z v y))
      (sliceMeasure (S := S) (K := K) z v)) :
    slowDefectIntegrand (S := S) (K := K) G z v =
      (∫ y : M, Tensor0SBundle.normSq0S (I := I) (M := M)
          (sliceMetric (S := S) (T := T) v) y 2
          (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
            (slicePotential (S := S) (K := K) z v) y)
        ∂(sliceMeasure (S := S) (K := K) z v)) +
      (1 / (4 * v ^ 2)) * (∫ y : M, Tensor0SBundle.inner0S (I := I) (M := M)
          (sliceMetric (S := S) (T := T) v) y 2
          (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
            (slicePotential (S := S) (K := K) z v) y)
          (properXiJ (S := S) (K := K) G z v y)
        ∂(sliceMeasure (S := S) (K := K) z v)) +
      (1 / (64 * v ^ 4)) * (∫ y : M, Tensor0SBundle.normSq0S (I := I) (M := M)
          (sliceMetric (S := S) (T := T) v) y 2
          (properXiJ (S := S) (K := K) G z v y)
        ∂(sliceMeasure (S := S) (K := K) z v)) := by
  have hpt : (fun y : M => Tensor0SBundle.normSq0S (I := I) (M := M)
        (sliceMetric (S := S) (T := T) v) y 2
        (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
            (slicePotential (S := S) (K := K) z v) y +
          (1 / (8 * v ^ 2)) • properXiJ (S := S) (K := K) G z v y)) =
      fun y : M =>
        (Tensor0SBundle.normSq0S (I := I) (M := M) (sliceMetric (S := S) (T := T) v) y 2
            (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
              (slicePotential (S := S) (K := K) z v) y) +
          (1 / (4 * v ^ 2)) * Tensor0SBundle.inner0S (I := I) (M := M)
            (sliceMetric (S := S) (T := T) v) y 2
            (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
              (slicePotential (S := S) (K := K) z v) y)
            (properXiJ (S := S) (K := K) G z v y)) +
        (1 / (64 * v ^ 4)) * Tensor0SBundle.normSq0S (I := I) (M := M)
          (sliceMetric (S := S) (T := T) v) y 2 (properXiJ (S := S) (K := K) G z v y) := by
    funext y
    rw [Tensor0SBundle.normSq0S_add, Tensor0SBundle.inner0S_smul_right,
      Tensor0SBundle.normSq0S_smul]
    ring
  unfold slowDefectIntegrand
  have ha1 := MeasureTheory.integral_add (hI_int.add (hIJ_int.const_mul (1 / (4 * v ^ 2))))
    (hJ_int.const_mul (1 / (64 * v ^ 4)))
  have ha2 := MeasureTheory.integral_add hI_int (hIJ_int.const_mul (1 / (4 * v ^ 2)))
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [hpt, ha1, ha2, integral_const_mul, integral_const_mul]

lemma sec08_rpow_add_of_pos {x a b : ℝ} (hx : 0 < x) :
    Real.rpow x a * Real.rpow x b = Real.rpow x (a + b) := by
  change x ^ a * x ^ b = x ^ (a + b)
  exact (Real.rpow_add hx a b).symm

lemma sec08_rpow_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.rpow x (-(n : ℝ)) = (x ^ n)⁻¹ := by
  change x ^ (-(n : ℝ)) = (x ^ n)⁻¹
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

lemma sec08_rpow_neg2 {x : ℝ} (hx : 0 < x) : Real.rpow x (-2) = (x ^ 2)⁻¹ :=
  sec08_rpow_neg_nat_of_pos hx 2

lemma sec08_rpow_neg3 {x : ℝ} (hx : 0 < x) : Real.rpow x (-3) = (x ^ 3)⁻¹ :=
  sec08_rpow_neg_nat_of_pos hx 3

lemma sec08_rpow_neg4 {x : ℝ} (hx : 0 < x) : Real.rpow x (-4) = (x ^ 4)⁻¹ :=
  sec08_rpow_neg_nat_of_pos hx 4

/-- Unconditional integration-by-parts proof of `prop:integrated-slow-defect`
(`paper/generic-type-i.tex:4548-4590`): given `-D' = 2 I ≥ 0`, `D → 0`, slow-branch bounds
`|u - 1/(4v)| ≤ Cε v^{-2+ε}` and `|D - 1/(6v³)| ≤ Cε v^{-4+ε}`, the `L²` expansion
`F(v) ≤ I(v) + (1/(4v²)) P(v) + (1/(64v⁴)) S_norm(v)`, localized variation
`8 u'(v) = P(v) + e_cut(v)`, `S_norm(v) ≤ 16 + C_J v^{-1+ε}`, and cutoff error
`|e_cut(v)| ≤ C_e (√I v^{-1+ε} + v^{-3+ε})`, proves `∫_s^∞ F(v) dv ≤ C_out s^{-4+ε}`. -/
theorem sec08_integrated_slow_defect_of_variation {s0 ε Cε C_J C_e : ℝ} (hs0 : 1 ≤ s0)
    (hε0 : 0 < ε) (hε2 : ε < 1 / 2) (hCε : 0 ≤ Cε) (hCJ : 0 ≤ C_J) (hCe : 0 ≤ C_e)
    {D I u u' F P S_norm e_cut : ℝ → ℝ}
    (hD_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0))
    (hu_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt u (u' v) v)
    (hu'_cont : ContinuousOn u' (Set.Ici s0))
    (hu_slow : ∀ v : ℝ, s0 ≤ v → |u v - 1 / (4 * v)| ≤ Cε * Real.rpow v (-2 + ε))
    (hD_slow : ∀ v : ℝ, s0 ≤ v → |D v - 1 / (6 * v ^ 3)| ≤ Cε * Real.rpow v (-4 + ε))
    (hF_meas : ∀ s : ℝ, s0 ≤ s → AEStronglyMeasurable F (volume.restrict (Set.Ioi s)))
    (hF_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ F v)
    (hF_exp : ∀ v : ℝ, s0 ≤ v →
      F v ≤ I v + (1 / (4 * v ^ 2)) * P v + (1 / (64 * v ^ 4)) * S_norm v)
    (hvar : ∀ v : ℝ, s0 ≤ v → 8 * u' v = P v + e_cut v)
    (hS_norm : ∀ v : ℝ, s0 ≤ v → S_norm v ≤ 16 + C_J * Real.rpow v (-1 + ε))
    (he_cut : ∀ v : ℝ, s0 ≤ v →
      |e_cut v| ≤ C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε))) :
    ∃ C_out : ℝ, 0 ≤ C_out ∧ ∀ s : ℝ, s0 ≤ s →
      IntegrableOn F (Set.Ioi s) volume ∧
      (∫ v : ℝ in Set.Ioi s, F v ∂volume) ≤ C_out * Real.rpow s (-4 + ε) := by
  let C_D : ℝ := 1 / 6 + Cε
  let C_out : ℝ := 5 * Cε + 4 * Cε / (4 - ε) + C_J / (64 * (4 - ε)) +
    C_e / (4 * (4 - ε)) + C_e * C_D / 16 + C_e / (8 * (5 - 2 * ε))
  have hCD_nn : 0 ≤ C_D := by dsimp only [C_D]; positivity
  have h4e : 0 < 4 - ε := by linarith
  have h5e : 0 < 5 - 2 * ε := by linarith
  have hC_out_nn : 0 ≤ C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, hC_out_nn, fun s hs => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hs0 hs)
  have hD_s_bd : D s ≤ C_D * Real.rpow s (-3) := by
    have hD_e := (abs_le.mp (hD_slow s hs)).2
    have h16 : 1 / (6 * s ^ 3) = (1 / 6 : ℝ) * Real.rpow s (-3) := by
      change _ = (1 / 6 : ℝ) * s ^ (-(3 : ℝ))
      rw [Real.rpow_neg hs_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hs_pos.ne']
    have hs1 : 1 ≤ s := le_trans hs0 hs
    have hrp : Real.rpow s (-4 + ε) ≤ Real.rpow s (-3) :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    rw [h16] at hD_e
    dsimp only [C_D]
    linarith [mul_le_mul_of_nonneg_left hrp hCε]
  have hderiv_neg : IntegrableOn (fun v : ℝ => -2 * I v) (Set.Ioi s) volume :=
    integrableOn_Ioi_deriv_of_nonpos' (fun v hv => hD_deriv v (le_trans hs hv))
      (fun v hv => by linarith [hI_nn v (le_trans hs hv.out.le)]) hD_tend
  have hI_int : IntegrableOn I (Set.Ioi s) volume := by
    have hfun : I = fun v : ℝ => (-(1 / 2 : ℝ)) * (-2 * I v) := by funext v; ring
    rw [hfun]; exact hderiv_neg.const_mul _
  have hI_integral : (∫ v : ℝ in Set.Ioi s, I v ∂volume) = D s / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonpos' (fun v hv => hD_deriv v (le_trans hs hv))
      (fun v hv => by linarith [hI_nn v (le_trans hs hv.out.le)]) hD_tend
    have hfun : (fun v : ℝ => I v) = fun v : ℝ => (-(1 / 2 : ℝ)) * (-2 * I v) := by
      funext v; ring
    rw [hfun, MeasureTheory.integral_const_mul, h]
    ring
  have hv4_int : IntegrableOn (fun v : ℝ => (1 / 4 : ℝ) * Real.rpow v (-4))
      (Set.Ioi s) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs_pos).const_mul _
  have hrp5_int : IntegrableOn (fun v : ℝ => Real.rpow v (-5 + ε)) (Set.Ioi s) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : (-5 + ε : ℝ) < -1) hs_pos
  have hrp5_integral : (∫ v : ℝ in Set.Ioi s, Real.rpow v (-5 + ε) ∂volume) =
      (1 / (4 - ε)) * Real.rpow s (-4 + ε) := by
    change (∫ t : ℝ in Set.Ioi s, t ^ (-5 + ε)) = (1 / (4 - ε)) * s ^ (-4 + ε)
    rw [integral_Ioi_rpow_of_lt (by linarith : (-5 + ε : ℝ) < -1) hs_pos,
      show (-5 + ε + 1 : ℝ) = -4 + ε by ring]
    field_simp [show (-4 + ε : ℝ) ≠ 0 by linarith, show (4 - ε : ℝ) ≠ 0 by linarith]
    ring
  have hrp6_int : IntegrableOn (fun v : ℝ => Real.rpow v (-6 + 2 * ε)) (Set.Ioi s) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : (-6 + 2 * ε : ℝ) < -1) hs_pos
  have hrp6_integral : (∫ v : ℝ in Set.Ioi s, Real.rpow v (-6 + 2 * ε) ∂volume) =
      (1 / (5 - 2 * ε)) * Real.rpow s (-5 + 2 * ε) := by
    change (∫ t : ℝ in Set.Ioi s, t ^ (-6 + 2 * ε)) = (1 / (5 - 2 * ε)) * s ^ (-5 + 2 * ε)
    rw [integral_Ioi_rpow_of_lt (by linarith : (-6 + 2 * ε : ℝ) < -1) hs_pos,
      show (-6 + 2 * ε + 1 : ℝ) = -5 + 2 * ε by ring]
    field_simp [show (-5 + 2 * ε : ℝ) ≠ 0 by linarith, show (5 - 2 * ε : ℝ) ≠ 0 by linarith]
    ring
  let lam : ℝ := Real.rpow s (-1 + ε)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hs_pos _
  have hlam_inv : lam * Real.rpow s (1 - ε) = 1 := by
    dsimp only [lam]
    rw [sec08_rpow_add_of_pos hs_pos, show -1 + ε + (1 - ε) = (0 : ℝ) by ring]
    exact Real.rpow_zero s
  let G : ℝ → ℝ := fun v =>
    (1 + C_e * lam / 8) * I v + (2 / v ^ 2) * u' v +
      (1 / 4 : ℝ) * Real.rpow v (-4) +
      (C_J / 64 + C_e / 4) * Real.rpow v (-5 + ε) +
      (C_e * Real.rpow s (1 - ε) / 8) * Real.rpow v (-6 + 2 * ε)
  have hFG : ∀ v : ℝ, s ≤ v → F v ≤ G v := by
    intro v hsv
    have hs0_v : s0 ≤ v := le_trans hs hsv
    have hv_pos : 0 < v := lt_of_lt_of_le hs_pos hsv
    have hv4 : Real.rpow v (-4) = (v ^ 4)⁻¹ := sec08_rpow_neg4 hv_pos
    have hv2 : Real.rpow v (-2) = (v ^ 2)⁻¹ := sec08_rpow_neg2 hv_pos
    have hv5 : Real.rpow v (-4) * Real.rpow v (-1 + ε) = Real.rpow v (-5 + ε) := by
      rw [sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    have hv3 : Real.rpow v (-2) * Real.rpow v (-1 + ε) = Real.rpow v (-3 + ε) := by
      rw [sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    have hv23 : Real.rpow v (-2) * Real.rpow v (-3 + ε) = Real.rpow v (-5 + ε) := by
      rw [sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    have hsqrt_am : Real.sqrt (I v) * Real.rpow v (-3 + ε) ≤
        (lam / 2) * I v + (Real.rpow s (1 - ε) / 2) * Real.rpow v (-6 + 2 * ε) := by
      have hlamI : 0 ≤ lam * I v := mul_nonneg hlam_pos.le (hI_nn v hs0_v)
      have hsinv : 0 ≤ Real.rpow s (1 - ε) := Real.rpow_nonneg hs_pos.le _
      let a : ℝ := Real.sqrt (lam * I v)
      let b : ℝ := Real.sqrt (Real.rpow s (1 - ε)) * Real.rpow v (-3 + ε)
      have h2 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by linarith [two_mul_le_add_sq a b]
      have hab : a * b = Real.sqrt (I v) * Real.rpow v (-3 + ε) := by
        dsimp only [a, b]
        calc Real.sqrt (lam * I v) * (Real.sqrt (Real.rpow s (1 - ε)) * Real.rpow v (-3 + ε))
            = (Real.sqrt (lam * I v) * Real.sqrt (Real.rpow s (1 - ε))) *
                Real.rpow v (-3 + ε) := by ring
          _ = Real.sqrt (lam * I v * Real.rpow s (1 - ε)) * Real.rpow v (-3 + ε) := by
                rw [← Real.sqrt_mul hlamI]
          _ = Real.sqrt (I v) * Real.rpow v (-3 + ε) := by
                rw [show lam * I v * Real.rpow s (1 - ε) =
                  (lam * Real.rpow s (1 - ε)) * I v by ring, hlam_inv, one_mul]
      have ha2 : a ^ 2 = lam * I v := Real.sq_sqrt hlamI
      have hb2 : b ^ 2 = Real.rpow s (1 - ε) * Real.rpow v (-6 + 2 * ε) := by
        have hp2 : Real.rpow (Real.rpow v (-3 + ε)) 2 = Real.rpow v (-6 + 2 * ε) := by
          change (v ^ (-3 + ε)) ^ (2 : ℝ) = v ^ (-6 + 2 * ε)
          rw [← Real.rpow_mul hv_pos.le]; congr 1; ring
        have hp2n : (Real.rpow v (-3 + ε)) ^ 2 = Real.rpow (Real.rpow v (-3 + ε)) 2 := by
          change (v ^ (-3 + ε)) ^ 2 = (v ^ (-3 + ε)) ^ (2 : ℝ)
          exact (Real.rpow_two _).symm
        dsimp only [b]
        rw [mul_pow, Real.sq_sqrt hsinv, hp2n, hp2]
      linarith [h2, hab, ha2, hb2]
    have hP_eq : P v = 8 * u' v - e_cut v := by linarith [hvar v hs0_v]
    have hS_bd : (1 / (64 * v ^ 4)) * S_norm v ≤
        (1 / 4 : ℝ) * Real.rpow v (-4) + (C_J / 64) * Real.rpow v (-5 + ε) := by
      have h1 : (1 / (64 * v ^ 4)) * S_norm v ≤
          (1 / (64 * v ^ 4)) * (16 + C_J * Real.rpow v (-1 + ε)) :=
        mul_le_mul_of_nonneg_left (hS_norm v hs0_v) (by positivity)
      have h2 : (1 / (64 * v ^ 4)) * (16 + C_J * Real.rpow v (-1 + ε)) =
          (1 / 4 : ℝ) * Real.rpow v (-4) + (C_J / 64) * Real.rpow v (-5 + ε) := by
        rw [← hv5, hv4]
        field_simp [hv_pos.ne']
        ring
      linarith [h1, h2]
    have he_bd : -(1 / (4 * v ^ 2)) * e_cut v ≤
        (C_e / 4) * ((lam / 2) * I v + (Real.rpow s (1 - ε) / 2) * Real.rpow v (-6 + 2 * ε)) +
        (C_e / 4) * Real.rpow v (-5 + ε) := by
      have h1 : -(e_cut v) ≤ |e_cut v| := neg_le_abs _
      have h2 : -(1 / (4 * v ^ 2)) * e_cut v ≤
          (1 / (4 * v ^ 2)) * (C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) +
            Real.rpow v (-3 + ε))) := by
        have h1a : -(1 / (4 * v ^ 2)) * e_cut v = (1 / (4 * v ^ 2)) * (-e_cut v) := by ring
        rw [h1a]
        exact mul_le_mul_of_nonneg_left (le_trans h1 (he_cut v hs0_v)) (by positivity)
      have h14v : (1 / (4 * v ^ 2) : ℝ) = (1 / 4 : ℝ) * Real.rpow v (-2) := by
        rw [hv2]; field_simp [hv_pos.ne']
      have h3 : (1 / (4 * v ^ 2)) * (C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) +
            Real.rpow v (-3 + ε))) =
          (C_e / 4) * (Real.sqrt (I v) * Real.rpow v (-3 + ε)) +
          (C_e / 4) * Real.rpow v (-5 + ε) := by
        rw [h14v]
        calc (1 / 4 : ℝ) * Real.rpow v (-2) *
              (C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε)))
            = (C_e / 4) * (Real.sqrt (I v) * (Real.rpow v (-2) * Real.rpow v (-1 + ε))) +
                (C_e / 4) * (Real.rpow v (-2) * Real.rpow v (-3 + ε)) := by ring
          _ = (C_e / 4) * (Real.sqrt (I v) * Real.rpow v (-3 + ε)) +
                (C_e / 4) * Real.rpow v (-5 + ε) := by rw [hv3, hv23]
      have h4 : (C_e / 4) * (Real.sqrt (I v) * Real.rpow v (-3 + ε)) ≤
          (C_e / 4) * ((lam / 2) * I v + (Real.rpow s (1 - ε) / 2) * Real.rpow v (-6 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left hsqrt_am (by positivity)
      linarith [h2, h3, h4]
    have hP_bd : (1 / (4 * v ^ 2)) * P v = (2 / v ^ 2) * u' v - (1 / (4 * v ^ 2)) * e_cut v := by
      rw [hP_eq]
      field_simp [hv_pos.ne']
      ring
    have hF1 := hF_exp v hs0_v
    dsimp only [G]
    linarith [hF1, hP_bd, hS_bd, he_bd]
  have hF_interval : ∀ R : ℝ, s ≤ R →
      IntervalIntegrable F volume s R ∧
      (∫ v in s..R, ‖F v‖) ≤ C_out * Real.rpow s (-4 + ε) := by
    intro R hsR
    have hR_pos : 0 < R := lt_of_lt_of_le hs_pos hsR
    have hs0_R : s0 ≤ R := le_trans hs hsR
    have hI_ii : IntervalIntegrable I volume s R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mpr
        (hI_int.mono_set Set.Ioc_subset_Ioi_self)
    have hv4_ii : IntervalIntegrable (fun v : ℝ => (1 / 4 : ℝ) * Real.rpow v (-4)) volume s R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mpr
        (hv4_int.mono_set Set.Ioc_subset_Ioi_self)
    have hrp5_ii : IntervalIntegrable (fun v : ℝ => Real.rpow v (-5 + ε)) volume s R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mpr
        (hrp5_int.mono_set Set.Ioc_subset_Ioi_self)
    have hrp6_ii : IntervalIntegrable (fun v : ℝ => Real.rpow v (-6 + 2 * ε)) volume s R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mpr
        (hrp6_int.mono_set Set.Ioc_subset_Ioi_self)
    have hu'_ii : IntervalIntegrable u' volume s R :=
      (hu'_cont.mono (fun v hv => le_trans hs (Set.uIcc_of_le hsR ▸ hv).1)).intervalIntegrable
    have hv2_u'_cont : ContinuousOn (fun v : ℝ => (2 / v ^ 2) * u' v) (Set.uIcc s R) := by
      refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
        (fun v hv => pow_ne_zero 2 (lt_of_lt_of_le hs_pos
          (Set.uIcc_of_le hsR ▸ hv).1).ne')) ?_
      exact hu'_cont.mono (fun v hv => le_trans hs (Set.uIcc_of_le hsR ▸ hv).1)
    have hv2_u'_ii : IntervalIntegrable (fun v : ℝ => (2 / v ^ 2) * u' v) volume s R :=
      hv2_u'_cont.intervalIntegrable
    have hG_ii : IntervalIntegrable G volume s R := by
      dsimp only [G]
      exact ((((hI_ii.const_mul _).add hv2_u'_ii).add hv4_ii).add
        (hrp5_ii.const_mul _)).add (hrp6_ii.const_mul _)
    have hG_oc : IntegrableOn G (Set.Ioc s R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mp hG_ii
    have hF_meas_oc : AEStronglyMeasurable F (volume.restrict (Set.Ioc s R)) :=
      (hF_meas s hs).mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    have hF_oc : IntegrableOn F (Set.Ioc s R) volume := by
      refine hG_oc.mono' hF_meas_oc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_of_nonneg (hF_nn v (le_trans hs hv.1.le))]
      exact hFG v hv.1.le
    have hF_ii : IntervalIntegrable F volume s R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsR).mpr hF_oc
    refine ⟨hF_ii, ?_⟩
    have hnorm_eq : (∫ v in s..R, ‖F v‖) = ∫ v in s..R, F v :=
      intervalIntegral.integral_congr (fun v hv =>
        Real.norm_of_nonneg (hF_nn v (le_trans hs (Set.uIcc_of_le hsR ▸ hv).1)))
    have hF_le_G : (∫ v in s..R, F v) ≤ ∫ v in s..R, G v :=
      intervalIntegral.integral_mono_on hsR hF_ii hG_ii (fun v hv => hFG v hv.1)
    have hI_eq_sR : (∫ v in s..R, I v) = (D s - D R) / 2 := by
      have hderiv_eq : (∫ v in s..R, -2 * I v) = D R - D s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v hv => hD_deriv v (le_trans hs (Set.uIcc_of_le hsR ▸ hv).1)) (hI_ii.const_mul (-2))
      rw [intervalIntegral.integral_const_mul] at hderiv_eq
      linarith
    have hI_le_Ds : (∫ v in s..R, I v) ≤ D s / 2 := by
      rw [intervalIntegral.integral_of_le hsR, ← hI_integral]
      refine MeasureTheory.setIntegral_mono_set hI_int ?_
        (Eventually.of_forall fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact hI_nn v (le_trans hs hv.out.le)
    have hI_le_bd : (∫ v in s..R, I v) ≤
        1 / (12 * s ^ 3) - 1 / (12 * R ^ 3) + Cε * Real.rpow s (-4 + ε) := by
      have hDs : D s ≤ 1 / (6 * s ^ 3) + Cε * Real.rpow s (-4 + ε) := by
        linarith [(abs_le.mp (hD_slow s hs)).2]
      have hDR : 1 / (6 * R ^ 3) - Cε * Real.rpow R (-4 + ε) ≤ D R := by
        linarith [(abs_le.mp (hD_slow R hs0_R)).1]
      have hRp : Real.rpow R (-4 + ε) ≤ Real.rpow s (-4 + ε) :=
        sec08_rpow_anti_of_nonpos hs_pos hsR (by linarith)
      have hsub : (D s - D R) / 2 ≤
          (1 / (6 * s ^ 3) - 1 / (6 * R ^ 3) +
            (Cε * Real.rpow s (-4 + ε) + Cε * Real.rpow R (-4 + ε))) / 2 := by
        linarith [hDs, hDR]
      have h12s : (1 / (6 * s ^ 3) - 1 / (6 * R ^ 3) +
            (Cε * Real.rpow s (-4 + ε) + Cε * Real.rpow R (-4 + ε))) / 2 ≤
          1 / (12 * s ^ 3) - 1 / (12 * R ^ 3) + Cε * Real.rpow s (-4 + ε) := by
        have hrr : (1 / (6 * s ^ 3) - 1 / (6 * R ^ 3)) / 2 =
            1 / (12 * s ^ 3) - 1 / (12 * R ^ 3) := by ring
        linarith [hrr, mul_le_mul_of_nonneg_left hRp hCε]
      exact hI_eq_sR.le.trans (hsub.trans h12s)
    have hlamI_le : (C_e * lam / 8) * (∫ v in s..R, I v) ≤
        (C_e * C_D / 16) * Real.rpow s (-4 + ε) := by
      have h1 : (C_e * lam / 8) * (∫ v in s..R, I v) ≤ (C_e * lam / 8) * (D s / 2) :=
        mul_le_mul_of_nonneg_left hI_le_Ds (by positivity)
      have h2 : (C_e * lam / 8) * (D s / 2) ≤
          (C_e * lam / 8) * (C_D * Real.rpow s (-3) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hD_s_bd]) (by positivity)
      have h3 : lam * Real.rpow s (-3) = Real.rpow s (-4 + ε) := by
        dsimp only [lam]; rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h4 : (C_e * lam / 8) * (C_D * Real.rpow s (-3) / 2) =
          (C_e * C_D / 16) * Real.rpow s (-4 + ε) := by
        calc (C_e * lam / 8) * (C_D * Real.rpow s (-3) / 2)
            = (C_e * C_D / 16) * (lam * Real.rpow s (-3)) := by ring
          _ = (C_e * C_D / 16) * Real.rpow s (-4 + ε) := by rw [h3]
      linarith [h1, h2, h4]
    have h2v_der_ii : IntervalIntegrable (fun v : ℝ => -4 / v ^ 3) volume s R :=
      (ContinuousOn.div continuousOn_const (continuous_pow 3).continuousOn
        (fun v hv => pow_ne_zero 3 (lt_of_lt_of_le hs_pos
          (Set.uIcc_of_le hsR ▸ hv).1).ne')).intervalIntegrable
    have hu'_ibp : (∫ v in s..R, (2 / v ^ 2) * u' v) =
        (2 / R ^ 2) * u R - (2 / s ^ 2) * u s + ∫ v in s..R, (4 / v ^ 3) * u v := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun v : ℝ => 2 / v ^ 2) (v := u)
        (u' := fun v : ℝ => -4 / v ^ 3) (v' := u')
        (a := s) (b := R)
        (fun v hv => by
          have hvicc : v ∈ Set.Icc s R := Set.uIcc_of_le hsR ▸ hv
          have hv0 : v ≠ 0 := (lt_of_lt_of_le hs_pos hvicc.1).ne'
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
            simpa using hasDerivAt_pow 2 v
          convert (hasDerivAt_const v (2 : ℝ)).div hsq (pow_ne_zero 2 hv0) using 1
          field_simp [hv0]; ring)
        (fun v hv => by
          have hvicc : v ∈ Set.Icc s R := Set.uIcc_of_le hsR ▸ hv
          exact hu_deriv v (le_trans hs hvicc.1))
        h2v_der_ii hu'_ii
      have hneg : (∫ v in s..R, (-4 / v ^ 3) * u v) = - ∫ v in s..R, (4 / v ^ 3) * u v := by
        rw [← intervalIntegral.integral_neg]
        congr 1; funext v; ring
      linarith [hibp, hneg]
    have h4u_ii : IntervalIntegrable (fun v : ℝ => (4 / v ^ 3) * u v) volume s R := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul
        (ContinuousOn.div continuousOn_const (continuous_pow 3).continuousOn
          (fun v hv => pow_ne_zero 3 (lt_of_lt_of_le hs_pos
            (Set.uIcc_of_le hsR ▸ hv).1).ne')) ?_)
      exact fun v hv =>
        (hu_deriv v (le_trans hs (Set.uIcc_of_le hsR ▸ hv).1)).continuousAt.continuousWithinAt
    have hv4_1_ii : IntervalIntegrable (fun v : ℝ => 1 / v ^ 4) volume s R :=
      (ContinuousOn.div continuousOn_const (continuous_pow 4).continuousOn
        (fun v hv => pow_ne_zero 4 (lt_of_lt_of_le hs_pos
          (Set.uIcc_of_le hsR ▸ hv).1).ne')).intervalIntegrable
    have hv4_1_eq : (∫ v in s..R, 1 / v ^ 4) = 1 / (3 * s ^ 3) - 1 / (3 * R ^ 3) := by
      have hderiv := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ => -(1 / (3 * v ^ 3))) (f' := fun v : ℝ => 1 / v ^ 4)
        (fun v hv => by
          have hvicc : v ∈ Set.Icc s R := Set.uIcc_of_le hsR ▸ hv
          have hv0 : v ≠ 0 := (lt_of_lt_of_le hs_pos hvicc.1).ne'
          have hd : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * v ^ 2) v := by
            convert (hasDerivAt_pow 3 v).const_mul (3 : ℝ) using 1; ring
          have hdiv := (hasDerivAt_const v (1 : ℝ)).div hd
            (mul_ne_zero (by norm_num) (pow_ne_zero 3 hv0))
          convert hdiv.neg using 1
          field_simp [hv0]; ring)
        hv4_1_ii
      linarith [hderiv]
    have hv4_4_eq : (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4)) =
        1 / (12 * s ^ 3) - 1 / (12 * R ^ 3) := by
      have hcongr : (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4)) =
          (1 / 4 : ℝ) * ∫ v in s..R, 1 / v ^ 4 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun v hv => ?_)
        have hvicc : v ∈ Set.Icc s R := Set.uIcc_of_le hsR ▸ hv
        have hv_pos : 0 < v := lt_of_lt_of_le hs_pos hvicc.1
        rw [sec08_rpow_neg4 hv_pos]; ring
      rw [hcongr, hv4_1_eq]
      ring
    have hrp5_le : (∫ v in s..R, Real.rpow v (-5 + ε)) ≤
        (1 / (4 - ε)) * Real.rpow s (-4 + ε) := by
      rw [intervalIntegral.integral_of_le hsR, ← hrp5_integral]
      refine MeasureTheory.setIntegral_mono_set hrp5_int ?_
        (Eventually.of_forall fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact Real.rpow_nonneg (lt_trans hs_pos hv.out).le _
    have hrp6_le : (∫ v in s..R, Real.rpow v (-6 + 2 * ε)) ≤
        (1 / (5 - 2 * ε)) * Real.rpow s (-5 + 2 * ε) := by
      rw [intervalIntegral.integral_of_le hsR, ← hrp6_integral]
      refine MeasureTheory.setIntegral_mono_set hrp6_int ?_
        (Eventually.of_forall fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact Real.rpow_nonneg (lt_trans hs_pos hv.out).le _
    have h4u_le : (∫ v in s..R, (4 / v ^ 3) * u v) ≤
        1 / (3 * s ^ 3) - 1 / (3 * R ^ 3) + (4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by
      have hpt : ∀ v ∈ Set.Icc s R,
          (4 / v ^ 3) * u v ≤ 1 / v ^ 4 + 4 * Cε * Real.rpow v (-5 + ε) := by
        intro v hv
        have hv_pos : 0 < v := lt_of_lt_of_le hs_pos hv.1
        have hu_u : u v ≤ 1 / (4 * v) + Cε * Real.rpow v (-2 + ε) := by
          linarith [(abs_le.mp (hu_slow v (le_trans hs hv.1))).2]
        have h1 : (4 / v ^ 3) * u v ≤
            (4 / v ^ 3) * (1 / (4 * v) + Cε * Real.rpow v (-2 + ε)) :=
          mul_le_mul_of_nonneg_left hu_u (by positivity)
        have h2 : (4 / v ^ 3) * (1 / (4 * v) + Cε * Real.rpow v (-2 + ε)) =
            1 / v ^ 4 + 4 * Cε * Real.rpow v (-5 + ε) := by
          have hv3 : Real.rpow v (-3) = (v ^ 3)⁻¹ := sec08_rpow_neg3 hv_pos
          have hv53 : Real.rpow v (-3) * Real.rpow v (-2 + ε) = Real.rpow v (-5 + ε) := by
            rw [sec08_rpow_add_of_pos hv_pos]; congr 1; ring
          have h4v3 : (4 / v ^ 3 : ℝ) = 4 * Real.rpow v (-3) := by rw [hv3]; ring
          rw [h4v3]
          calc (4 * Real.rpow v (-3)) * (1 / (4 * v) + Cε * Real.rpow v (-2 + ε))
              = (4 * Real.rpow v (-3)) * (1 / (4 * v)) +
                  4 * Cε * (Real.rpow v (-3) * Real.rpow v (-2 + ε)) := by ring
            _ = 1 / v ^ 4 + 4 * Cε * Real.rpow v (-5 + ε) := by
                rw [hv53, hv3]; field_simp [hv_pos.ne']
        linarith [h1, h2]
      have hm := intervalIntegral.integral_mono_on hsR h4u_ii
        (hv4_1_ii.add (hrp5_ii.const_mul (4 * Cε))) hpt
      rw [intervalIntegral.integral_add hv4_1_ii (hrp5_ii.const_mul (4 * Cε)),
        intervalIntegral.integral_const_mul, hv4_1_eq] at hm
      have hm2 : (4 * Cε) * (∫ v in s..R, Real.rpow v (-5 + ε)) ≤
          (4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by
        calc (4 * Cε) * (∫ v in s..R, Real.rpow v (-5 + ε))
            ≤ (4 * Cε) * ((1 / (4 - ε)) * Real.rpow s (-4 + ε)) :=
                mul_le_mul_of_nonneg_left hrp5_le (by positivity)
          _ = (4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by ring
      linarith [hm, hm2]
    have huR_bd : (2 / R ^ 2) * u R ≤
        1 / (2 * R ^ 3) + 2 * Cε * Real.rpow s (-4 + ε) := by
      have huR : u R ≤ 1 / (4 * R) + Cε * Real.rpow R (-2 + ε) := by
        linarith [(abs_le.mp (hu_slow R hs0_R)).2]
      have h1 : (2 / R ^ 2) * u R ≤
          (2 / R ^ 2) * (1 / (4 * R) + Cε * Real.rpow R (-2 + ε)) :=
        mul_le_mul_of_nonneg_left huR (by positivity)
      have hR2 : Real.rpow R (-2) = (R ^ 2)⁻¹ := sec08_rpow_neg2 hR_pos
      have hR4 : Real.rpow R (-2) * Real.rpow R (-2 + ε) = Real.rpow R (-4 + ε) := by
        rw [sec08_rpow_add_of_pos hR_pos]; congr 1; ring
      have h2R2 : (2 / R ^ 2 : ℝ) = 2 * Real.rpow R (-2) := by rw [hR2]; ring
      have h2 : (2 / R ^ 2) * (1 / (4 * R) + Cε * Real.rpow R (-2 + ε)) =
          1 / (2 * R ^ 3) + 2 * Cε * Real.rpow R (-4 + ε) := by
        rw [h2R2]
        calc (2 * Real.rpow R (-2)) * (1 / (4 * R) + Cε * Real.rpow R (-2 + ε))
            = (2 * Real.rpow R (-2)) * (1 / (4 * R)) +
                2 * Cε * (Real.rpow R (-2) * Real.rpow R (-2 + ε)) := by ring
          _ = 1 / (2 * R ^ 3) + 2 * Cε * Real.rpow R (-4 + ε) := by
              rw [hR4, hR2]; field_simp [hR_pos.ne']; ring
      have hRp : Real.rpow R (-4 + ε) ≤ Real.rpow s (-4 + ε) :=
        sec08_rpow_anti_of_nonpos hs_pos hsR (by linarith)
      exact (h1.trans h2.le).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hRp (by positivity : 0 ≤ 2 * Cε))))
    have hus_bd : -(2 / s ^ 2) * u s ≤
        -1 / (2 * s ^ 3) + 2 * Cε * Real.rpow s (-4 + ε) := by
      have hus : 1 / (4 * s) - Cε * Real.rpow s (-2 + ε) ≤ u s := by
        linarith [(abs_le.mp (hu_slow s hs)).1]
      have h1 : -(2 / s ^ 2) * u s ≤
          -(2 / s ^ 2) * (1 / (4 * s) - Cε * Real.rpow s (-2 + ε)) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hus (by positivity)
      have hs2 : Real.rpow s (-2) = (s ^ 2)⁻¹ := sec08_rpow_neg2 hs_pos
      have hs4 : Real.rpow s (-2) * Real.rpow s (-2 + ε) = Real.rpow s (-4 + ε) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h2s2 : (2 / s ^ 2 : ℝ) = 2 * Real.rpow s (-2) := by rw [hs2]; ring
      have h2 : -(2 / s ^ 2) * (1 / (4 * s) - Cε * Real.rpow s (-2 + ε)) =
          -1 / (2 * s ^ 3) + 2 * Cε * Real.rpow s (-4 + ε) := by
        rw [h2s2]
        calc -(2 * Real.rpow s (-2)) * (1 / (4 * s) - Cε * Real.rpow s (-2 + ε))
            = -(2 * Real.rpow s (-2)) * (1 / (4 * s)) +
                2 * Cε * (Real.rpow s (-2) * Real.rpow s (-2 + ε)) := by ring
          _ = -1 / (2 * s ^ 3) + 2 * Cε * Real.rpow s (-4 + ε) := by
              rw [hs4, hs2]; field_simp [hs_pos.ne']; ring
      exact h1.trans_eq h2
    have hG_expand : (∫ v in s..R, G v) =
        (∫ v in s..R, I v) + (C_e * lam / 8) * (∫ v in s..R, I v) +
        (∫ v in s..R, (2 / v ^ 2) * u' v) +
        (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4)) +
        (C_J / 64 + C_e / 4) * (∫ v in s..R, Real.rpow v (-5 + ε)) +
        (C_e * Real.rpow s (1 - ε) / 8) * (∫ v in s..R, Real.rpow v (-6 + 2 * ε)) := by
      have ha1 := intervalIntegral.integral_add
        ((((hI_ii.const_mul (1 + C_e * lam / 8)).add hv2_u'_ii).add hv4_ii).add
          (hrp5_ii.const_mul (C_J / 64 + C_e / 4)))
        (hrp6_ii.const_mul (C_e * Real.rpow s (1 - ε) / 8))
      have ha2 := intervalIntegral.integral_add
        (((hI_ii.const_mul (1 + C_e * lam / 8)).add hv2_u'_ii).add hv4_ii)
        (hrp5_ii.const_mul (C_J / 64 + C_e / 4))
      have ha3 := intervalIntegral.integral_add
        ((hI_ii.const_mul (1 + C_e * lam / 8)).add hv2_u'_ii) hv4_ii
      have ha4 := intervalIntegral.integral_add (hI_ii.const_mul (1 + C_e * lam / 8)) hv2_u'_ii
      have hcm1 : (∫ v in s..R, (1 + C_e * lam / 8) * I v) =
          (1 + C_e * lam / 8) * ∫ v in s..R, I v := intervalIntegral.integral_const_mul _ _
      have hcm5 : (∫ v in s..R, (C_J / 64 + C_e / 4) * Real.rpow v (-5 + ε)) =
          (C_J / 64 + C_e / 4) * ∫ v in s..R, Real.rpow v (-5 + ε) :=
        intervalIntegral.integral_const_mul _ _
      have hcm6 : (∫ v in s..R, (C_e * Real.rpow s (1 - ε) / 8) * Real.rpow v (-6 + 2 * ε)) =
          (C_e * Real.rpow s (1 - ε) / 8) * ∫ v in s..R, Real.rpow v (-6 + 2 * ε) :=
        intervalIntegral.integral_const_mul _ _
      change (∫ v in s..R, (1 + C_e * lam / 8) * I v + (2 / v ^ 2) * u' v +
          (1 / 4 : ℝ) * Real.rpow v (-4) +
          (C_J / 64 + C_e / 4) * Real.rpow v (-5 + ε) +
          (C_e * Real.rpow s (1 - ε) / 8) * Real.rpow v (-6 + 2 * ε)) = _
      rw [ha1, ha2, ha3, ha4, hcm1, hcm5, hcm6]
      ring
    have hterm5 : (C_J / 64 + C_e / 4) * (∫ v in s..R, Real.rpow v (-5 + ε)) ≤
        (C_J / (64 * (4 - ε)) + C_e / (4 * (4 - ε))) * Real.rpow s (-4 + ε) := by
      have hm := mul_le_mul_of_nonneg_left hrp5_le (by positivity : 0 ≤ C_J / 64 + C_e / 4)
      have heq : (C_J / 64 + C_e / 4) * ((1 / (4 - ε)) * Real.rpow s (-4 + ε)) =
          (C_J / (64 * (4 - ε)) + C_e / (4 * (4 - ε))) * Real.rpow s (-4 + ε) := by
        field_simp [h4e.ne']
      exact hm.trans_eq heq
    have hterm6 : (C_e * Real.rpow s (1 - ε) / 8) * (∫ v in s..R, Real.rpow v (-6 + 2 * ε)) ≤
        (C_e / (8 * (5 - 2 * ε))) * Real.rpow s (-4 + ε) := by
      have hnon : 0 ≤ C_e * Real.rpow s (1 - ε) / 8 :=
        div_nonneg (mul_nonneg hCe (Real.rpow_nonneg hs_pos.le _)) (by norm_num)
      have h1 : (C_e * Real.rpow s (1 - ε) / 8) * (∫ v in s..R, Real.rpow v (-6 + 2 * ε)) ≤
          (C_e * Real.rpow s (1 - ε) / 8) * ((1 / (5 - 2 * ε)) * Real.rpow s (-5 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left hrp6_le hnon
      have hs46 : Real.rpow s (1 - ε) * Real.rpow s (-5 + 2 * ε) = Real.rpow s (-4 + ε) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h2 : (C_e * Real.rpow s (1 - ε) / 8) *
            ((1 / (5 - 2 * ε)) * Real.rpow s (-5 + 2 * ε)) =
          (C_e / (8 * (5 - 2 * ε))) * Real.rpow s (-4 + ε) := by
        calc (C_e * Real.rpow s (1 - ε) / 8) * ((1 / (5 - 2 * ε)) * Real.rpow s (-5 + 2 * ε))
            = (C_e / (8 * (5 - 2 * ε))) * (Real.rpow s (1 - ε) * Real.rpow s (-5 + 2 * ε)) := by
                field_simp [h5e.ne']
          _ = (C_e / (8 * (5 - 2 * ε))) * Real.rpow s (-4 + ε) := by rw [hs46]
      exact h1.trans_eq h2
    have hmain_canc : (∫ v in s..R, I v) + (∫ v in s..R, (2 / v ^ 2) * u' v) +
        (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4)) ≤
        (5 * Cε + 4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by
      have hI_part : (∫ v in s..R, I v) ≤
          (1 / 12 : ℝ) * (s ^ 3)⁻¹ - (1 / 12 : ℝ) * (R ^ 3)⁻¹ + Cε * Real.rpow s (-4 + ε) := by
        refine hI_le_bd.trans_eq ?_; ring
      have hu'_part : (∫ v in s..R, (2 / v ^ 2) * u' v) ≤
          (-(1 / 6 : ℝ) * (s ^ 3)⁻¹ + (1 / 6 : ℝ) * (R ^ 3)⁻¹) +
          (4 * Cε + 4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by
        have h1 : (2 / R ^ 2) * u R - (2 / s ^ 2) * u s ≤
            1 / (2 * R ^ 3) - 1 / (2 * s ^ 3) + 4 * Cε * Real.rpow s (-4 + ε) := by
          calc (2 / R ^ 2) * u R - (2 / s ^ 2) * u s
              = (2 / R ^ 2) * u R + (-(2 / s ^ 2) * u s) := by ring
            _ ≤ (1 / (2 * R ^ 3) + 2 * Cε * Real.rpow s (-4 + ε)) +
                  (-1 / (2 * s ^ 3) + 2 * Cε * Real.rpow s (-4 + ε)) := add_le_add huR_bd hus_bd
            _ = 1 / (2 * R ^ 3) - 1 / (2 * s ^ 3) + 4 * Cε * Real.rpow s (-4 + ε) := by ring
        calc (∫ v in s..R, (2 / v ^ 2) * u' v)
            = ((2 / R ^ 2) * u R - (2 / s ^ 2) * u s) +
                ∫ v in s..R, (4 / v ^ 3) * u v := hu'_ibp
          _ ≤ (1 / (2 * R ^ 3) - 1 / (2 * s ^ 3) + 4 * Cε * Real.rpow s (-4 + ε)) +
                (1 / (3 * s ^ 3) - 1 / (3 * R ^ 3) +
                  (4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε)) := add_le_add h1 h4u_le
          _ = (-(1 / 6 : ℝ) * (s ^ 3)⁻¹ + (1 / 6 : ℝ) * (R ^ 3)⁻¹) +
                (4 * Cε + 4 * Cε / (4 - ε)) * Real.rpow s (-4 + ε) := by ring
      have hv4_part : (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4)) =
          (1 / 12 : ℝ) * (s ^ 3)⁻¹ - (1 / 12 : ℝ) * (R ^ 3)⁻¹ := by
        rw [hv4_4_eq]; ring
      have hsum := add_le_add (add_le_add hI_part hu'_part) hv4_part.le
      refine hsum.trans_eq ?_; ring
    have hG_bd : (∫ v in s..R, G v) ≤ C_out * Real.rpow s (-4 + ε) := by
      have hre : (∫ v in s..R, G v) =
          (((∫ v in s..R, I v) + (∫ v in s..R, (2 / v ^ 2) * u' v) +
              (∫ v in s..R, (1 / 4 : ℝ) * Real.rpow v (-4))) +
            (C_e * lam / 8) * (∫ v in s..R, I v)) +
          (C_J / 64 + C_e / 4) * (∫ v in s..R, Real.rpow v (-5 + ε)) +
          (C_e * Real.rpow s (1 - ε) / 8) * (∫ v in s..R, Real.rpow v (-6 + 2 * ε)) := by
        rw [hG_expand]; ring
      have hsum := add_le_add
        (add_le_add (add_le_add hmain_canc hlamI_le) hterm5) hterm6
      calc (∫ v in s..R, G v)
          = _ := hre
        _ ≤ _ := hsum
        _ = C_out * Real.rpow s (-4 + ε) := by dsimp only [C_out]; ring
    exact le_trans hnorm_eq.le (le_trans hF_le_G hG_bd)
  have hF_int_Ioi : IntegrableOn F (Set.Ioi s) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C_out * Real.rpow s (-4 + ε)) s
      (fun T => ?_) tendsto_id ?_
    · by_cases hsT : s ≤ T
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mp (hF_interval T hsT).1
      · change IntegrableOn F (Set.Ioc s T) volume
        rw [Set.Ioc_eq_empty (not_lt.mpr (not_le.mp hsT).le)]
        exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop s] with T hsT
      exact (hF_interval T hsT).2
  refine ⟨hF_int_Ioi, ?_⟩
  have ht : Tendsto (fun T : ℝ => ∫ v in s..T, F v) atTop
      (𝓝 (∫ v : ℝ in Set.Ioi s, F v ∂volume)) :=
    intervalIntegral_tendsto_integral_Ioi s hF_int_Ioi tendsto_id
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop s] with T hsT
  have hnorm_eq : (∫ v in s..T, ‖F v‖) = ∫ v in s..T, F v :=
    intervalIntegral.integral_congr (fun v hv =>
      Real.norm_of_nonneg (hF_nn v (le_trans hs (Set.uIcc_of_le hsT ▸ hv).1)))
  linarith [hnorm_eq, (hF_interval T hsT).2]

end GenericTypeI
