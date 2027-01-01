/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560BackwardCutoffMassProof
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.Bamler.MetricFlow.NaturalConvergence

/-! # Children (A) and (B) of the cutoff mass bound, over the limit Gaussian upper bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_limit_HK_bound`(a) (l.4639–4647),
Lemma 15.12 (`{f ≤ F} ⊂ P*(x_∞; A, t₂)`) as used in the proof of Claim 15.65 (l.5553–5566).

This file proves `Thm1560SlabKernelBoundStatement` (child (A)) and
`Thm1560KernelSuperlevelPStarStatement` (child (B)) of `Thm1560BackwardCutoffMassProof.lean`
over one named child:

* `Thm1560LimitGaussianUpperStatement` (`Lem_limit_HK_bound`(a) with `ε = 2`): for fixed
  `z ∈ ℛ` and `t₁`, there is `C₁` with
  `K(z; x) ≤ C₁ (𝔱(z) - 𝔱(x))^{-n/2} exp(-d²/(10 (𝔱(z) - 𝔱(x))))` for `x ∈ ℛ`,
  `t₁ ≤ 𝔱(x) < 𝔱(z)`, and every `0 ≤ d ≤ d_{W₁}(ν_{z;𝔱(x)}, δ_x)`.

## The proofs

(A): take `d = 0`; `(𝔱(z) - 𝔱(x))^{-n/2} ≤ (𝔱(z) - t₂)^{-n/2}` on the slab.

(B): the base point `x₀` is any point of the time-`0` slice (it is nonempty: it carries the
probability measure of `R`), and the base time is `-Tm = min t₁ 0`. On the slab
`τ = 𝔱(z) - 𝔱(x) ∈ [𝔱(z) - t₂, 𝔱(z) - t₁]`, so `K(z; x) ≥ e^{-L}` and the Gaussian bound force
`d_{W₁}(ν_{z;𝔱(x)}, δ_x) ≤ D(L)`. By monotonicity of the transport distance under the backward
kernels `d_{W₁}(ν_{z;-Tm}, ν_{x;-Tm}) ≤ D(L)`, and `d_{W₁}(ν_{x₀;-Tm}, ν_{z;-Tm}) < ∞` since `R`
is `H_n`-concentrated; so `A = d_{W₁}(ν_{x₀;-Tm}, ν_{z;-Tm}) + D(L) + 1` works.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child: the Gaussian heat kernel upper bound on the limit** (Bamler III,
`Lem_limit_HK_bound`(a), l.4643–4645, with `ε = 2`). For an `𝔽`-limit `R` of limit rows, a
point `z ∈ ℛ` and a time `t₁`, there is `C₁` such that for `x ∈ ℛ` with `t₁ ≤ 𝔱(x) < 𝔱(z)` and
every `0 ≤ d ≤ d_{W₁}(ν_{z;𝔱(x)}, δ_x)`,
`K(z; x) ≤ C₁ (𝔱(z) - 𝔱(x))^{-n/2} exp(-d² / (10 (𝔱(z) - 𝔱(x))))`.

*Why true.* With `x_∞` the time-`0` point, `T ≥ max (-t₁) 0` and `A` large, `z ∈ P*(x_∞; A, -T)`
(`d_{W₁}` of two kernels is finite by `H_n`-concentration), and `x ∈ ℛ_s = ℛ*_s` with
`s = 𝔱(x) ∈ [-T, 𝔱(z))`; `Lem_limit_HK_bound`(a) (Bamler I, Theorem 7.2 on the rows, with the
Nash floor of `Prop_NN_variation_bound`, passed to the limit through `Thm_ConvImpliesStrict`
and the continuity of `K`) gives the bound with `C₁ = C(Y, A, T, 2)`. -/
def Thm1560LimitGaussianUpperStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (t₁ : ℝ), ∃ C₁ : ℝ,
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∀ d : ℝ, 0 ≤ d →
          ENNReal.ofReal d ≤ wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure →
          R.flow.regularPartHeatKernel z x ≤
            C₁ * (((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ)) ^
                (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-(d ^ 2 / (10 * (((z : R.flow.SpaceTime).time : ℝ) -
                ((x : R.flow.SpaceTime).time : ℝ)))))

/-! ## Child (A) -/

/-- **Child (A), `Thm1560SlabKernelBoundStatement`, over the limit Gaussian upper bound.** -/
theorem thm1560SlabKernelBound (hG : Thm1560LimitGaussianUpperStatement.{u} E) :
    Thm1560SlabKernelBoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁ t₂ ht₂
  obtain ⟨C₁, hC₁⟩ := hG Y Z hlim φ R C hZ z t₁
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2 with hp
  have hp0 : p ≤ 0 := by
    rw [hp]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by norm_num)
  refine ⟨max C₁ 0 * (((z : R.flow.SpaceTime).time : ℝ) - t₂) ^ p, fun x hx1 hx2 => ?_⟩
  have hxz : ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) := by
    linarith
  have hb := hC₁ x (Subtype.coe_le_coe.1 hxz.le) hx1 hxz 0 le_rfl (by simp)
  have hpos : 0 < ((z : R.flow.SpaceTime).time : ℝ) - t₂ := by linarith
  have hle : ((z : R.flow.SpaceTime).time : ℝ) - t₂ ≤
      ((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) := by linarith
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one] at hb
  refine hb.trans ?_
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hpos hle hp0)
    (Real.rpow_nonneg (hpos.le.trans hle) _) (le_max_right _ _)

/-! ## Child (B) -/

/-- **The real analysis of child (B)**: past `D = √(10 b (L + log (M + 1)))` the Gaussian
factor `M e^{-r²/(10 b)}` is below `e^{-L}`. -/
theorem mul_exp_neg_sq_div_lt_exp_neg {M b L r : ℝ} (hM : 0 ≤ M) (hb : 0 < b)
    (hr : Real.sqrt (10 * b * (L + Real.log (M + 1))) < r) :
    M * Real.exp (-(r ^ 2 / (10 * b))) < Real.exp (-L) := by
  have hlog : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
  have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
  have hsq : 10 * b * (L + Real.log (M + 1)) < r ^ 2 := (Real.sqrt_lt' hr0).1 hr
  have hdiv : L + Real.log (M + 1) < r ^ 2 / (10 * b) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  calc M * Real.exp (-(r ^ 2 / (10 * b)))
      ≤ (M + 1) * Real.exp (-(r ^ 2 / (10 * b))) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ < (M + 1) * Real.exp (-L - Real.log (M + 1)) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by linarith)
    _ = Real.exp (-L) := by
        rw [Real.exp_sub, Real.exp_log (by linarith)]
        field_simp

/-- **Child (B), `Thm1560KernelSuperlevelPStarStatement`, over the limit Gaussian upper
bound.** -/
theorem thm1560KernelSuperlevelPStar (hG : Thm1560LimitGaussianUpperStatement.{u} E) :
    Thm1560KernelSuperlevelPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁ t₂ ht12 ht₂ L
  obtain ⟨C₁, hC₁⟩ := hG Y Z hlim φ R C hZ z t₁
  have hI0 : R.times = Iic 0 := hZ.2.1
  have h0 : (0 : ℝ) ∈ R.times := (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 le_rfl)
  have hzt0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 :=
    (Set.ext_iff.1 hI0 _).1 ((z : R.flow.SpaceTime).time).2
  obtain ⟨p₀⟩ : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  set x₀ : R.flow.SpaceTime := ⟨⟨0, h0⟩, p₀⟩ with hx₀
  have hx₀t : (x₀.time : ℝ) = 0 := rfl
  set Tm : ℝ≥0 := Real.toNNReal (-(min t₁ 0)) with hTmdef
  have hTm : (Tm : ℝ) = -(min t₁ 0) := Real.coe_toNNReal _ (neg_nonneg.2 (min_le_right _ _))
  have hbase : (x₀.time : ℝ) - Tm ∈ R.times :=
    (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by rw [hx₀t]; exact sub_nonpos.2 Tm.coe_nonneg))
  set s : R.times := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hsdef
  have hs : (s : ℝ) = min t₁ 0 := by
    change (x₀.time : ℝ) - Tm = min t₁ 0
    rw [hx₀t, hTm]
    ring
  have hs0 : s ≤ x₀.time := Subtype.coe_le_coe.1 (by rw [hs, hx₀t]; exact min_le_right _ _)
  have hsz : s ≤ (z : R.flow.SpaceTime).time :=
    Subtype.coe_le_coe.1 (by rw [hs]; linarith [min_le_left t₁ 0])
  set E0 : ℝ≥0∞ := wassersteinOnePrimal (R.flow.kernelProbability s x₀.time hs0 x₀.point)
    (R.flow.kernelProbability s _ hsz (z : R.flow.SpaceTime).point) with hE0def
  have hE0 : E0 ≠ ⊤ := kernelProbability_wassersteinOnePrimal_ne_top R.flow
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated s x₀.time _ hs0 hsz x₀.point _
  -- the Gaussian constants on the slab
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2 with hp
  have hp0 : p ≤ 0 := by
    rw [hp]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by norm_num)
  set a : ℝ := ((z : R.flow.SpaceTime).time : ℝ) - t₂ with ha
  set b : ℝ := ((z : R.flow.SpaceTime).time : ℝ) - t₁ with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set Mx : ℝ := max C₁ 0 * a ^ p with hMx
  have hMx0 : 0 ≤ Mx := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg ha0.le _)
  set D : ℝ := Real.sqrt (10 * b * ((L : ℝ) + Real.log (Mx + 1))) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨x₀, hx₀t, Real.toNNReal (E0.toReal + D + 1), Tm, hbase,
    fun x hx1 hx2 hK => ?_⟩
  have hxz : ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) := by
    linarith
  have hxzI : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time :=
    Subtype.coe_le_coe.1 hxz.le
  have hsx : s ≤ (x : R.flow.SpaceTime).time :=
    Subtype.coe_le_coe.1 (by rw [hs]; linarith [min_le_left t₁ 0])
  -- the superlevel bound on the transport distance
  have hW : wassersteinOnePrimal
      (R.flow.kernelProbability _ _ hxzI (z : R.flow.SpaceTime).point)
      (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤ ENNReal.ofReal D := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨r, hr0, hDr, hrW⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    have hDr' : D < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD0).1 hDr
    have hbd := hC₁ x hxzI hx1 hxz r hr0 hrW.le
    have hτa : a ≤ ((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) := by
      rw [ha]; linarith
    have hτb : ((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) ≤ b := by
      rw [hb]; linarith
    have hτ0 : 0 < ((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) :=
      ha0.trans_le hτa
    have h1 : C₁ * (((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ)) ^ p *
        Real.exp (-(r ^ 2 / (10 * (((z : R.flow.SpaceTime).time : ℝ) -
          ((x : R.flow.SpaceTime).time : ℝ))))) ≤ Mx * Real.exp (-(r ^ 2 / (10 * b))) := by
      refine mul_le_mul (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos ha0 hτa hp0)
        (Real.rpow_nonneg hτ0.le _) (le_max_right _ _)) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le hMx0
      gcongr
    have h2 := mul_exp_neg_sq_div_lt_exp_neg hMx0 hb0 hDr'
    linarith
  have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times R.flow s
    (x : R.flow.SpaceTime).time (z : R.flow.SpaceTime).time (x : R.flow.SpaceTime).time hsx
    hxzI le_rfl (z : R.flow.SpaceTime).point (x : R.flow.SpaceTime).point
  rw [kernelProbability_self] at hmono
  have hlt : E0 + ENNReal.ofReal D < ENNReal.ofReal (E0.toReal + D + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hD0, ENNReal.ofReal_toReal hE0]
    exact ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨hE0, ENNReal.ofReal_ne_top⟩) (by simp)
  refine ⟨hsx, by rw [hx₀t]; push_cast; linarith, ?_⟩
  calc _ ≤ E0 + wassersteinOnePrimal
          (R.flow.kernelProbability s _ hsz (z : R.flow.SpaceTime).point)
          (R.flow.kernelProbability s _ hsx (x : R.flow.SpaceTime).point) :=
        wassersteinOnePrimal_triangle _ _ _
    _ ≤ E0 + ENNReal.ofReal D := add_le_add le_rfl (hmono.trans hW)
    _ < _ := hlt

end RicciFlow.Bamler.Structure
