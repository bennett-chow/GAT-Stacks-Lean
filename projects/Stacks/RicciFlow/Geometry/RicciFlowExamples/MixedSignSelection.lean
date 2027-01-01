/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-! # Selection, entropy sign and barrier steps for Ricci flow on a surface of mixed sign

Source: the lesson "Transport when curvature changes sign",
<https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/mixed.html>,
sections "Why must curvature become positive?", "Corrected entropy" and
"Why are the derivative and area estimates uniform?". The argument is the lesson's transport
derivation, which uses the potential integral of Chow's entropy paper, Lemma 2.3 (as cited
there); the Lean statements and proofs here use Mathlib only.

On a surface of area `8π` evolving by normalized Ricci flow, the lesson replaces the signed
curvature measure by a positive density `ρ = aR + b` (with `a > 0`) and shows that the
curvature becomes positive. This module checks the elementary real-variable and measure steps
of that argument.

* `select_good_times`: if `g ≥ 0` is integrable on `[0, ∞)`, then in each interval `[j, j+1]`
  there is a time `τ_j` with `g(τ_j) ≤ ∫_j^{j+1} g`, and `g(τ_j) → 0`. In the lesson `g(t)` is
  the spatial integral of `ρ|V - X|²`, whose time integral is finite by the entropy identity.
* `entropy_nonneg` (first term of the corrected entropy): if `ρ ≥ 0` has mean one
  (`∫ ρ dμ = μ(X)`), then `∫ ρ log ρ dμ ≥ 0`,
  because `x log x ≥ x - 1` for `x ≥ 0`.
* `shear_factor` and `shear_barrier`: the factor `φ(t) = exp(-2d(1 - e^{-t}))` has derivative
  `-2d e^{-t} φ`, which cancels the growth term `2d e^{-t} y` in `y' ≤ 2d e^{-t} y`, and
  `φ ≥ e^{-2d}`; hence `y(t) ≤ e^{2d} y(0)`.
* `density_drop`: a function whose derivative is bounded by `S` on `[0, D]` loses at most
  `D S` along that segment.
* `start_point_bound`: at a point `p_j` with `ρ(p_j) ≥ 1` and `h(p_j) ≤ C`,
  `e^{-h(p_j)} ρ(p_j) ≥ e^{-C}`; this is the starting value for `density_drop`.
* `curvature_positive`: from `ρ ≥ e^{-h}ρ` (proved, using `h ≥ 0`, `ρ ≥ 0`) and the assumed
  bound `e^{-h}ρ ≥ e^{-C} - D S`, `R = (ρ - b)/a > 0` once `D S ≤ e^{-C}/2` and
  `b < e^{-C}/2`.

The PDE inputs are hypotheses here and are not proved in this module: the entropy identity
(which gives the integrability of `g`), the maximum principle, and the derivative estimates
(which give the bounds `S` and `C`). `shear_barrier` is the ODE form, for a spatially constant
quantity, of the maximum-principle argument the lesson applies to `|A|²`. It needs a
two-sided derivative of `y` on `[0, T]`, so it does not apply directly to `t ↦ max |A|²(t)`,
which is in general only Lipschitz (that case needs a Dini-derivative argument).
Also not proved here: the narrow-peak argument giving `sup|P| → 0` along the selected times,
which makes `D S` small; the identity `∇(e^{-h}ρ) = -e^{-h}P`; the choice of `p_j` with
`ρ(p_j) ≥ 1`; and `∫ φ dμ ≥ 0`.
-/

namespace RicciFlow.Geometry.RicciFlowExamples.MixedSignSelection

open MeasureTheory Set Filter Topology

/-- On `[a, a+1]` an interval-integrable function `g` takes a value at most its integral
over that interval (its time average, since the interval has length one). -/
lemma exists_le_average {a : ℝ} (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a (a + 1)) :
    ∃ τ, a ≤ τ ∧ τ ≤ a + 1 ∧ g τ ≤ ∫ t in a..(a + 1), g t := by
  by_contra! h
  set c := ∫ t in a..(a + 1), g t
  have hpos : 0 < ∫ t in a..(a + 1), (g t - c) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hg.sub intervalIntegrable_const)
      (fun x hx => sub_pos.2 (h x hx.1.le hx.2.le)) (by linarith)
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const] at hpos
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at hpos
  linarith

/-- **Selection of good times.** Let `g ≥ 0` be integrable on `[0, ∞)`; in the lesson `g(t)` is
the spatial integral of `ρ|V - X|²` at time `t`. Then there are times `τ_j ∈ [j, j+1]` with
`g(τ_j)` at most the integral of `g` over `[j, j+1]`, and `g(τ_j) → 0`.
Nonnegativity of `g` makes the integral over `[j, j+1]` at most the tail integral over
`[j, ∞)`, which tends to zero by integrability. -/
theorem select_good_times {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t)
    (hg : IntegrableOn g (Ici 0)) :
    ∃ τ : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) ≤ τ j ∧ τ j ≤ j + 1) ∧
      (∀ j : ℕ, g (τ j) ≤ ∫ t in (j : ℝ)..(j + 1), g t) ∧
      Tendsto (fun j => g (τ j)) atTop (𝓝 0) := by
  have hsub : ∀ j : ℕ, Ioc (j : ℝ) (j + 1) ⊆ Ici 0 := fun j x hx =>
    mem_Ici.2 (le_trans (Nat.cast_nonneg j) hx.1.le)
  have hII : ∀ j : ℕ, IntervalIntegrable g volume (j : ℝ) (j + 1) := fun j =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hg.mono_set (hsub j))
  choose τ hτ1 hτ2 hτ3 using fun j : ℕ => exists_le_average g (hII j)
  refine ⟨τ, fun j => ⟨hτ1 j, hτ2 j⟩, hτ3, ?_⟩
  -- the tail integrals tend to zero
  have htail : Tendsto (fun n : ℕ => ∫ t in Ici (n : ℝ), g t) atTop (𝓝 0) := by
    have hI : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt x
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
      (s := fun n : ℕ => Ici (n : ℝ)) (fun _ => measurableSet_Ici)
      (fun m n hmn => Ici_subset_Ici.2 (by exact_mod_cast hmn)) ⟨0, by simpa using hg⟩
    simpa [hI] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun j => hg0 _) (fun j => ?_)
  refine (hτ3 j).trans ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_mono_set (hg.mono_set (Ici_subset_Ici.2 (Nat.cast_nonneg j)))
    (Eventually.of_forall hg0) (LE.le.eventuallySubset fun x hx => mem_Ici.2 (mem_Ioc.1 hx).1.le)

/-- The pointwise bound `x log x ≥ x - 1` for `x ≥ 0`. -/
lemma sub_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h
  have : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at this
  linarith

/-- **Sign of the first term of the corrected entropy.** If the density `ρ ≥ 0` has mean one
with respect to a finite measure `μ`, in the form `∫ ρ dμ = μ(X)`, then
`∫ ρ log ρ dμ = ∫ log ρ dν ≥ 0`. The second term `∫ φ dμ ≥ 0` (from `φ ≥ 0`) is not stated
here. The hypothesis that `ρ log ρ` is integrable is not needed for the conclusion (a
non-integrable function has integral `0` in Mathlib) but is kept as frozen.
Nonnegativity of `ρ` gives `ρ log ρ ≥ ρ - 1` pointwise; the mean-one hypothesis makes the
integral of `ρ - 1` vanish. -/
theorem entropy_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ρ : X → ℝ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hlog : Integrable (fun x => ρ x * Real.log (ρ x)) μ)
    (hmean : ∫ x, ρ x ∂μ = μ.real univ) :
    0 ≤ ∫ x, ρ x * Real.log (ρ x) ∂μ := by
  have h1 : ∫ x, (ρ x - 1) ∂μ ≤ ∫ x, ρ x * Real.log (ρ x) ∂μ :=
    integral_mono (hρ.sub (integrable_const 1)) hlog (fun x => sub_one_le_mul_log (hρ0 x))
  rw [integral_sub hρ (integrable_const 1), hmean] at h1
  simpa using h1

/-- **The barrier factor.** The factor `φ(s) = exp(-2d(1 - e^{-s}))` has derivative
`-2d e^{-t} φ(t)` at `t`, and for `d ≥ 0`, `t ≥ 0` it stays above `e^{-2d}`.
The lower bound uses `d ≥ 0` and `1 - e^{-t} ≤ 1`. -/
theorem shear_factor (d t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(2 * d) * (1 - Real.exp (-s))))
      (-(2 * d * Real.exp (-t)) * Real.exp (-(2 * d) * (1 - Real.exp (-t)))) t ∧
    (0 ≤ d → 0 ≤ t →
      Real.exp (-(2 * d)) ≤ Real.exp (-(2 * d) * (1 - Real.exp (-t)))) := by
  refine ⟨?_, fun hd _ => ?_⟩
  · have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 := ((h1.const_sub 1).const_mul (-(2 * d))).exp
    convert h2 using 1
    ring
  · apply Real.exp_le_exp.2
    have : 0 < Real.exp (-t) := Real.exp_pos _
    nlinarith

/-- **Barrier for linear growth with decaying rate.** If `y' ≤ 2d e^{-t} y` on `[0, T]`, with
`d ≥ 0` and `y(0) ≥ 0`, then `y(t) ≤ e^{2d} y(0)` on `[0, T]`. The product `φ y`, with `φ`
from `shear_factor`, has derivative `φ (y' - 2d e^{-t} y) ≤ 0`, so it is at most its value
`y(0)` at `0`; then `φ ≥ e^{-2d}` (which uses `d ≥ 0`) and `y(0) ≥ 0` give the bound.
This is the spatially constant form of the maximum-principle argument. -/
theorem shear_barrier {y y' : ℝ → ℝ} {d T : ℝ} (hd : 0 ≤ d) (hy0 : 0 ≤ y 0)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (y' t) t)
    (hgrow : ∀ t ∈ Icc 0 T, y' t ≤ 2 * d * Real.exp (-t) * y t) :
    ∀ t ∈ Icc 0 T, y t ≤ Real.exp (2 * d) * y 0 := by
  intro t ht
  set φ : ℝ → ℝ := fun s => Real.exp (-(2 * d) * (1 - Real.exp (-s))) with hφ
  have hz : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => φ s * y s)
      (-(2 * d * Real.exp (-s)) * φ s * y s + φ s * y' s) s := fun s hs =>
    ((shear_factor d s).1.mul (hy s hs))
  have hanti : AntitoneOn (fun s => φ s * y s) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hz s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    · exact (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · have hs' := interior_subset hs
      rw [(hz s hs').deriv]
      have hφpos : 0 < φ s := Real.exp_pos _
      have := hgrow s hs'
      nlinarith
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hanti h0 ht ht.1
  have hφ0 : φ 0 = 1 := by simp [hφ]
  simp only [hφ0, one_mul] at hle
  have hlow := (shear_factor d t).2 hd ht.1
  have hφt : 0 < φ t := Real.exp_pos _
  -- y t ≤ y 0 / φ t ≤ e^{2d} y 0
  have hyt : y t ≤ y 0 / φ t := by rw [le_div_iff₀ hφt]; linarith
  refine hyt.trans ?_
  rw [div_le_iff₀ hφt]
  have he : Real.exp (2 * d) * Real.exp (-(2 * d)) = 1 := by
    rw [← Real.exp_add]; simp
  have : Real.exp (2 * d) * Real.exp (-(2 * d)) * y 0 ≤ Real.exp (2 * d) * φ t * y 0 := by
    gcongr
  rw [he, one_mul] at this
  linarith [show Real.exp (2 * d) * φ t * y 0 = Real.exp (2 * d) * y 0 * φ t by ring]

/-- **Drop along a segment.** If `F` has derivative `F'` with `|F'| ≤ S` on `[0, D]`, then
`F(D) ≥ F(0) - D S`. This is the mean value inequality; `0 ≤ D` makes the segment nonempty. -/
theorem density_drop {F F' : ℝ → ℝ} {D S : ℝ} (hD : 0 ≤ D)
    (hF : ∀ x ∈ Icc 0 D, HasDerivAt F (F' x) x) (hS : ∀ x ∈ Icc 0 D, |F' x| ≤ S) :
    F 0 - D * S ≤ F D := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hF x hx).hasDerivWithinAt) (fun x hx => by simpa using hS x hx)
    (convex_Icc 0 D) (left_mem_Icc.2 hD) (right_mem_Icc.2 hD)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hD] at h
  have := neg_abs_le (F D - F 0)
  nlinarith

/-- **Curvature becomes positive.** Write the density as `ρ = aR + b` with `a > 0`. If
`ρ ≥ 0`, `0 ≤ h ≤ C`, and `e^{-h} ρ ≥ e^{-C} - D S` (the lower bound from the drop along a
segment), with `D S ≤ e^{-C}/2` and `b < e^{-C}/2`, then `R = (ρ - b)/a > 0`.
Here `h ≥ 0` and `ρ ≥ 0` give `ρ ≥ e^{-h} ρ`. The hypothesis `h ≤ C` is not used. On the
page it is needed at the starting point `p_j`, where `ρ(p_j) ≥ 1` and `h(p_j) ≤ C` give
`e^{-h(p_j)}ρ(p_j) ≥ e^{-C}` (`start_point_bound`); that step enters here through the assumed
bound `hlow`. -/
theorem curvature_positive (ρ a b h C D S : ℝ) (ha : 0 < a) (hh : 0 ≤ h) (_hhC : h ≤ C)
    (hρ : 0 ≤ ρ) (hlow : Real.exp (-C) - D * S ≤ Real.exp (-h) * ρ)
    (hDS : D * S ≤ Real.exp (-C) / 2) (hb : b < Real.exp (-C) / 2) :
    0 < (ρ - b) / a := by
  have he : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have : Real.exp (-h) * ρ ≤ ρ := by nlinarith
  apply div_pos _ ha
  linarith

/-- **The starting value.** At a point `p_j` where the density has `ρ₀ = ρ(p_j) ≥ 1` (such a
point exists since `ρ` has mean one) and the normalized potential has `h₀ = h(p_j) ≤ C`,
`e^{-h₀} ρ₀ ≥ e^{-C}`. Here `h₀ ≤ C` gives `e^{-h₀} ≥ e^{-C}`, and `ρ₀ ≥ 1` with
`e^{-h₀} > 0` gives `e^{-h₀} ρ₀ ≥ e^{-h₀}`. -/
theorem start_point_bound (ρ₀ h₀ C : ℝ) (hρ : 1 ≤ ρ₀) (hh : h₀ ≤ C) :
    Real.exp (-C) ≤ Real.exp (-h₀) * ρ₀ := by
  have h1 : Real.exp (-C) ≤ Real.exp (-h₀) := Real.exp_le_exp.2 (by linarith)
  have h2 : 0 < Real.exp (-h₀) := Real.exp_pos _
  nlinarith

end RicciFlow.Geometry.RicciFlowExamples.MixedSignSelection
