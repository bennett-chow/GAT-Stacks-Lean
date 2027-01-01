/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashSmallScale
import RicciFlow.Bamler.Structure.Box210

/-! # The floor and integrability of the Nash potential at small scales, over `ℛ*` children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the bounds (`eq_fxpinfty_bounds`,
l.5285–5290) in the proof of `Thm_NN_in_limit`, and their extension (`eq_f_geq_m_C_star`,
l.5310–5312), in the setting of Subsection 2.3 by `Thm_more_general_F_limit` (l.666–671).

`limitNashKernelFloor_of_children` proves `LimitNashKernelFloorStatement n`
(`LimitNashSmallScale.lean`) over four named children:

* `Box210SettingStatement` (Lane B's adapter, `Box210.lean`): the Subsection 2.3 family is in
  the standing assumptions of Bamler II, Section 9.4;
* `Box210NullEveryStatement` (Lane B, `Box210.lean`): `ν_{x;s}(𝒮*_s) = 0` for `s < 𝔱(x)`;
* `LimitNashStarFloorStatement n` (new, here): `f_x ≥ -C` on `ℛ*_s` at small scales, the first
  half of (`eq_fxpinfty_bounds`);
* `LimitNashStarExpMomentStatement n` (new, here): `e^{f_x/2}` is `ν_{x;s}`-integrable on
  `ℛ*_s` at small scales, the second half of (`eq_fxpinfty_bounds`) written against `ν_{x;s}`.

The glue is proved: `ν_{x;s}(𝒮*_s) = 0` makes `ℛ*_s` of full `ν_{x;s}`-measure, so the floor holds
`ν_{x;s}`-a.e. and `e^{f_x/2}` is `ν_{x;s}`-integrable; then `f_x = 2 log e^{f_x/2}` is
measurable and `|f_x| ≤ |C| + 2 e^{f_x/2}`. Nothing here uses box #6 (`ℛ ⊆ ℛ*`), the radius
transfer or `RFLimitNashTransferStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: the floor `f_x ≥ -C` on `ℛ*_s` at small scales** (Bamler III,
`eq_fxpinfty_bounds`, first half, l.5285–5290). At a regular point `x` of the limit there are
`C` and `τ₁ > 0` such that for every `τ ∈ (0, τ₁)` with `s = 𝔱(x) - τ` a limit time, the Nash
potential satisfies `f_x ≥ -C` at every point of `ℛ*_s`, the set of points of smooth
convergence of the original sequence (`smoothSet L.C ∅`).

*Why true.* Row points `x_i → x` within `L.C` have `𝒩_{x_i}(τ) ≥ -C` for bounded `τ`
(`Lem_conv_P_star`, `Prop_NN_variation_bound` with (2.13)), so
`K_i(x_i; ·) ≤ C τ^{-n/2}` (`Prop_L_infty_HK_bound`), i.e. `f_{x_i} ≥ -C`. At `y ∈ ℛ*_s` the
kernels converge smoothly through the diffeomorphisms `ψ_i` (Bamler II, Theorem 9.31), so
`f_x(y) ≥ -C`. Where the junk `K(x; y) = 0` could occur, `f_x(y) = -(n/2) log(4πτ)`, which is
bounded below for `τ < τ₁`. -/
def LimitNashStarFloorStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      ∀ (hs : (x.time : ℝ) - τ ∈ L.limit.times) (y : L.flow.Slice ⟨_, hs⟩),
        (⟨⟨_, hs⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' →
          -C ≤ nashPotential L.flow n x τ hs y

/-- **Child: the exponential moment of `f_x` on `ℛ*_s` at small scales** (Bamler III,
`eq_fxpinfty_bounds`, second half, l.5285–5290). At a regular point `x` of the limit there is
`τ₁ > 0` such that for every `τ ∈ (0, τ₁)` with `s = 𝔱(x) - τ` a limit time, `e^{f_x/2}` is
`ν_{x;s}`-integrable on `ℛ*_s`.

*Why true.* On `ℛ_s`, `dν_{x;s} = K(x;·) dg_s = (4πτ)^{-n/2} e^{-f_x} dg_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), so
`∫_{ℛ*_s} e^{f_x/2} dν_{x;s} = (4πτ)^{-n/2} ∫_{ℛ*_s} e^{-f_x/2} dg_s`. The rows satisfy
`∫ e^{-f_{x_i}/2} dg_i ≤ C` (`Prop_int_ealphaf`, see `ExponentialPotential.lean`), and Fatou
through the smooth convergence on `ℛ*` gives `∫_{ℛ*_s} e^{-f_x/2} dg_s ≤ C` (l.5288). The
measurability comes from the continuity of `K(x;·)` on the open `ℛ_s`. -/
def LimitNashStarExpMomentStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ →
      ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        IntegrableOn (fun y => Real.exp (nashPotential L.flow n x τ hs y / 2))
          {y | (⟨⟨_, hs⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'}
          (nashMeasure L.flow x τ hτ.le hs)

/-- `a ≤ |C| + 2 e^{a/2}` once `a ≥ -C`: the pointwise bound behind the integrability. -/
theorem abs_le_abs_add_two_mul_exp_half {a C : ℝ} (ha : -C ≤ a) :
    |a| ≤ |C| + 2 * Real.exp (a / 2) := by
  have h1 := Real.add_one_le_exp (a / 2)
  have h2 := le_abs_self C
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    linarith [abs_nonneg C]
  · rw [abs_of_nonpos h]
    linarith [Real.exp_pos (a / 2)]

/-- **The floor and integrability of `f_x` at small scales over its children** (Bamler III,
l.5285–5290 and l.5310–5312). `ν_{x;s}(𝒮*_s) = 0` extends the `ℛ*_s` bounds a.e. to `ℛ_s`. -/
theorem limitNashKernelFloor_of_children {n : ℕ} [NeZero n] (hset : Box210SettingStatement)
    (hnull : Box210NullEveryStatement) (hfloor : LimitNashStarFloorStatement n)
    (hexp : LimitNashStarExpMomentStatement n) : LimitNashKernelFloorStatement n := by
  intro Y₀ τ₀ Tinf L x hx
  have hS := hset L
  have hIn := L.pairFamily_nontrivial
  obtain ⟨C, τ₁, hτ₁, hC⟩ := hfloor L hS hIn x hx
  obtain ⟨τ₂, hτ₂, hE⟩ := hexp L hS hIn x hx
  refine ⟨C, min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ hτlt hs => ?_⟩
  set μ := nashMeasure L.flow x τ hτ.le hs with hμ
  set S : Set (L.flow.Slice ⟨_, hs⟩) := {y | (⟨⟨_, hs⟩, y⟩ : L.flow.SpaceTime) ∈
    smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} with hSdef
  set f := nashPotential L.flow n x τ hs with hf
  have hnullS : μ {y | y ∉ S} = 0 :=
    hnull L hS hIn x.time x.point _ hs (sub_lt_self _ hτ)
  have haeS : ∀ᵐ y ∂μ, y ∈ S := by
    rw [ae_iff]
    exact hnullS
  have hfl : ∀ᵐ y ∂μ, -C ≤ f y :=
    haeS.mono fun y hy => hC τ hτ (hτlt.trans_le (min_le_left _ _)) hs y hy
  have hSuniv : S =ᵐ[μ] (univ : Set (L.flow.Slice ⟨_, hs⟩)) :=
    haeS.mono fun y hy => propext ⟨fun _ => trivial, fun _ => hy⟩
  have hg : Integrable (fun y => Real.exp (f y / 2)) μ := by
    have h := hE τ hτ (hτlt.trans_le (min_le_right _ _)) hs
    rw [IntegrableOn, Measure.restrict_congr_set hSuniv, Measure.restrict_univ] at h
    exact h
  have hgR := hg.integrableOn (s := regularSlice L.flow ⟨_, hs⟩)
  refine ⟨?_, ae_restrict_of_ae hfl⟩
  have hmeas : AEStronglyMeasurable f (μ.restrict (regularSlice L.flow ⟨_, hs⟩)) := by
    have h := ((hgR.aemeasurable.log).const_mul 2).aestronglyMeasurable
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [Real.log_exp]
    ring
  refine Integrable.mono' ((integrable_const |C|).add (hgR.const_mul 2)) hmeas ?_
  filter_upwards [ae_restrict_of_ae hfl] with y hy
  rw [Real.norm_eq_abs]
  exact abs_le_abs_add_two_mul_exp_half hy

end RicciFlow.Bamler.Structure
