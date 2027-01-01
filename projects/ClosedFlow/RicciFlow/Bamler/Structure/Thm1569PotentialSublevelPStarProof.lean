/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeCutoffMassProof
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # Sublevel sets of the soliton potential lie in one `P*` (Theorem 15.69), over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX l.5555–5557 ("By Lemmas 15.13, 15.27
... `{f ≤ F} ⊂ P*(x_∞; A, t₂)`"), used in the proof of Theorem 15.69 (TeX l.5722–5724). This file
closes `Thm1569PotentialSublevelPStarStatement` (`Thm1569PrimeCutoffMassProof.lean`) in
`thm1569PotentialSublevelPStar_of_gaussian` over one child:

* `Thm1569LimitGaussianUpperPStarAnyBaseStatement`: `Lem_limit_HK_bound`(a) (TeX l.4641–4645,
  `ε = 2`) as stated in the source, i.e. for **every** base point `x'_∞ ∈ P*(x₀; A, -Tm)`, regular
  or not. It contains the regular-base form `Thm1560LimitGaussianUpperPStarStatement`
  (`thm1560LimitGaussianUpperPStar_of_anyBase`).

The positivity `K(x₀; x) > 0` on `ℛ` (needed because `Real.log 0 = 0`) is proved:
`regularPartHeatKernel_pos_of_isHConcentrated` (Bamler II, Theorem 9.12(f)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: the Gaussian heat kernel upper bound at any base point of `P*`** (Bamler III,
`Lem_limit_HK_bound`(a), TeX l.4639–4645, with `ε = 2`). For an `𝔽`-limit `R` of limit rows, `x₀`
at time `0` and `A, Tm ≥ 0`, there is `C₁` such that for every `z ∈ P*(x₀; A, -Tm)` (not
necessarily regular), every `x ∈ ℛ` with `-Tm ≤ 𝔱(x) < 𝔱(z)` and every
`0 ≤ d ≤ d_{W₁}(ν_{z;𝔱(x)}, δ_x)`,
`K(z; x) ≤ C₁ (𝔱(z) - 𝔱(x))^{-n/2} exp(-d² / (10 (𝔱(z) - 𝔱(x))))`.

*Why true.* This is `Lem_limit_HK_bound`(a) verbatim: the source's `x'_∞` is any point of
`P*(x_∞; A, -T)` (no regularity is assumed; `P*(x₀; A, -Tm) ⊂ P*(x_∞; A + A₀, -Tm)` with `A₀`
the finite `W₁`-distance of `x₀, x_∞` at time `-Tm`, `H_n`-concentration), with `ℛ ⊆ ℛ*` for the
point `x` as in `Thm1560LimitGaussianUpperPStarStatement`. The source proves it by approximating
`x'_∞` within `𝔽` by `(x'_i, t'_i) ∈ P(x_i, 0; A', -T')` (Lemma 15.12), the uniform Nash floor of
`Prop_NN_variation_bound`, Bamler I Theorem 7.2 on the rows, and passage to the limit. -/
def Thm1569LimitGaussianUpperPStarAnyBaseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ C₁ : ℝ,
        ∀ z : R.flow.SpaceTime, z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∀ (x : R.flow.regularPart) (hxz : (x : R.flow.SpaceTime).time ≤ z.time),
          (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < (z.time : ℝ) →
          ∀ d : ℝ, 0 ≤ d →
          ENNReal.ofReal d ≤ wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz z.point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure →
          R.flow.regularPartHeatKernel z x ≤
            C₁ * ((z.time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ)) ^
                (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-(d ^ 2 / (10 * ((z.time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ)))))

/-- The any-base Gaussian bound contains the regular-base one. -/
theorem thm1560LimitGaussianUpperPStar_of_anyBase
    (hG : Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨C₁, hC₁⟩ := hG Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  exact ⟨C₁, fun z hz x hxz h1 h2 d hd hW => hC₁ z hz x hxz h1 h2 d hd hW⟩

/-- **`{x ∈ ℛ_{[t₁, t₂]} : f(x) ≤ L} ⊆ P*(x₀; A, -Tm)` (`Thm1569PotentialSublevelPStarStatement`),
over the any-base Gaussian bound.** With `Tm = max(-t₁, 0)` and `τ = -𝔱(x) ∈ [-t₂, -t₁]`:
`K(x₀; x) > 0` and `f(x) ≤ L` give `K(x₀; x) ≥ e^{-L'}`, `L' = L + (n/2) log(4π(-t₁))`; the
Gaussian bound at the base `x₀ ∈ P*(x₀; 1, -Tm)` gives `K ≤ M e^{-d²/(10(-t₁))}`,
`M = max(C₁, 0) (-t₂)^{-dim/2}`, so `d_{W₁}(ν_{x₀;𝔱x}, δ_x) ≤ D`; monotonicity under the backward
kernels moves this to time `-Tm`. -/
theorem thm1569PotentialSublevelPStar_of_gaussian {n : ℕ}
    (hG : Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E) :
    Thm1569PotentialSublevelPStarStatement.{u} E n := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ t₁ t₂ ht₂ L
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  set Tm : ℝ≥0 := Real.toNNReal (-t₁) with hTmdef
  have hTm : (-t₁) ≤ (Tm : ℝ) := Real.le_coe_toNNReal _
  have hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times :=
    (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by rw [hx₀]; linarith [Tm.coe_nonneg]))
  obtain ⟨C₁, hC₁⟩ := hG Y Z hlim φ R C hZ x₀ hx₀ 1 Tm hbase
  have hx₀P := mem_parabolicNeighborhood_self R.flow x₀ 1 Tm 0 one_pos hbase
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2 with hp
  have hp0 : p ≤ 0 := by rw [hp]; exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num)
  set M : ℝ := max C₁ 0 * (-t₂) ^ p with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  set L' : ℝ := L + (n : ℝ) / 2 * Real.log (4 * Real.pi * (-t₁)) with hL'
  set D : ℝ := Real.sqrt (10 * (-t₁) * (L' + Real.log (M + 1))) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨Real.toNNReal (D + 1), Tm, hbase, fun x hx1 hx2 hf => ?_⟩
  set τ : ℝ := (x₀.time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) with hτdef
  have hτ2 : -t₂ ≤ τ := by rw [hτdef, hx₀]; linarith
  have hτ1 : τ ≤ -t₁ := by rw [hτdef, hx₀]; linarith
  have hτ0 : 0 < τ := by linarith
  have hxlt : ((x : R.flow.SpaceTime).time : ℝ) < x₀.time := by linarith
  have hxz : (x : R.flow.SpaceTime).time ≤ x₀.time := Subtype.coe_le_coe.1 hxlt.le
  have hsx1 : (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) := by
    rw [hx₀]; linarith
  -- the kernel floor from `f ≤ L`
  have hKpos : 0 < R.flow.regularPartHeatKernel x₀ x :=
    regularPartHeatKernel_pos_of_isHConcentrated hIo hIl hH x.2 hxlt
  have hlog : Real.log (4 * Real.pi * τ) ≤ Real.log (4 * Real.pi * (-t₁)) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.pi_pos])
  have hfl : -Real.log (R.flow.regularPartHeatKernel x₀ x) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) ≤ L := hf
  have hlow : Real.exp (-L') ≤ R.flow.regularPartHeatKernel x₀ x := by
    rw [← Real.exp_log hKpos]
    refine Real.exp_le_exp.2 ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog hn]
  -- the transport distance from the Gaussian bound
  have hW : wassersteinOnePrimal (R.flow.kernelProbability _ _ hxz x₀.point)
      (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤ ENNReal.ofReal D := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨r, hr0, hDr, hrW⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    have hDr' : D < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD0).1 hDr
    have hbd := hC₁ x₀ hx₀P x hxz hsx1 hxlt r hr0 hrW.le
    have hb : 0 < -t₁ := by linarith
    have h1 : C₁ * τ ^ p * Real.exp (-(r ^ 2 / (10 * τ))) ≤
        M * Real.exp (-(r ^ 2 / (10 * (-t₁)))) := by
      have he : Real.exp (-(r ^ 2 / (10 * τ))) ≤ Real.exp (-(r ^ 2 / (10 * (-t₁)))) :=
        Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg r)
          (by positivity) (by linarith)))
      have hpw : τ ^ p ≤ (-t₂) ^ p := Real.rpow_le_rpow_of_nonpos (by linarith) hτ2 hp0
      calc C₁ * τ ^ p * Real.exp (-(r ^ 2 / (10 * τ)))
          ≤ max C₁ 0 * τ ^ p * Real.exp (-(r ^ 2 / (10 * τ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg hτ0.le _)) (Real.exp_pos _).le
        _ ≤ M * Real.exp (-(r ^ 2 / (10 * (-t₁)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpw (le_max_right _ _)) he
              (Real.exp_pos _).le hM0
    have h2 := mul_exp_neg_sq_div_lt_exp_neg hM0 hb hDr'
    linarith
  -- monotonicity to the base time
  set s : R.times := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hsdef
  have hsx : s ≤ (x : R.flow.SpaceTime).time := Subtype.coe_le_coe.1 hsx1
  have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times R.flow s
    (x : R.flow.SpaceTime).time x₀.time (x : R.flow.SpaceTime).time hsx hxz le_rfl
    x₀.point (x : R.flow.SpaceTime).point
  rw [kernelProbability_self] at hmono
  refine ⟨hsx, by rw [hx₀]; push_cast; linarith, ?_⟩
  refine (hmono.trans hW).trans_lt ?_
  change ENNReal.ofReal D < ENNReal.ofReal (D + 1)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD0).2 (by linarith)

end RicciFlow.Bamler.Structure
