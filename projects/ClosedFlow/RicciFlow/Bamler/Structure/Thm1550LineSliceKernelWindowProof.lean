/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineTruncSlopeDerivChildren
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving

/-! # Theorem 15.50 (v): one kernel window for the whole line

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430, with `Lem_limit_HK_bound`(a) (l.4641–4645). This file proves child (1),
`Thm1550LineSliceKernelWindowStatement` (`Thm1550LineTruncSlopeDerivChildren.lean`), from the
closed uniform Gaussian bound `thm1560LimitGaussianUpperPStar_closed`.

Take `x₀` at time `0` with base time `t - τ`. The points `x_s = (t, γ s)` lie in one
`P*(x₀; A₀, -Tm)`: `W₁(ν_{x_α; t-τ}, ν_{x_s; t-τ}) ≤ d_t(γ α, γ s) ≤ β - α`
(`wassersteinOnePrimal_kernel_le_edist`, `γ` `1`-Lipschitz), and `W₁(ν_{x₀}, ν_{x_α})` is finite
(`H_n`-concentration). With the Gaussian constant `C₁` and the gap `g = t - 𝔱(x) ∈ [τ/2, τ]`:
`K(x_s; x) ≤ C₁⁺ (τ/2)^{-n/2} =: Kmax` (`d = 0`), and on `{(4πg)^{n/2} K > δ}` the bound at
`d > D` would give `(4πg)^{n/2} K ≤ (4πτ)^{n/2} Kmax e^{-d²/(10τ)} < δ`, so
`W₁(ν_{x_s; 𝔱x}, δ_x) ≤ D`; monotonicity moves this to the base time, and `A = A₀ + D`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (1) of the slice-slope derivative bound: one kernel window for the whole line**
(`Thm1550LineSliceKernelWindowStatement`), from the closed uniform Gaussian bound on `P*`. -/
theorem thm1550LineSliceKernelWindow {k : ℕ} :
    Thm1550LineSliceKernelWindowStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ
  have hGP := thm1560LimitGaussianUpperPStar_closed.{u} (E := E)
  obtain ⟨x₀, hx₀t, Tm, hbase, hs⟩ := exists_base_point_time_zero hZ ((t : ℝ) - τ)
  have hb : (x₀.time : ℝ) - (Tm : ℝ) = (t : ℝ) - τ := by
    rw [hs]; exact min_eq_left (by linarith)
  set b : R.times := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hbdef
  have hbt : b ≤ t := Subtype.coe_le_coe.1 (by
    change (x₀.time : ℝ) - Tm ≤ t
    linarith)
  have hb0 : b ≤ x₀.time := Subtype.coe_le_coe.1 (by
    change (x₀.time : ℝ) - Tm ≤ x₀.time
    linarith [Tm.coe_nonneg])
  set E0 : ℝ≥0∞ := wassersteinOnePrimal (R.flow.kernelProbability b x₀.time hb0 x₀.point)
    (R.flow.kernelProbability b t hbt (γ α)) with hE0
  have hE0t : E0 ≠ ⊤ := kernelProbability_wassersteinOnePrimal_ne_top R.flow
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated b x₀.time t hb0 hbt x₀.point (γ α)
  set A₀ : ℝ≥0 := Real.toNNReal (E0.toReal + (β - α) + 1) with hA₀
  have hαI : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  -- the points of the line lie in one `P*`
  have hγW : ∀ s ∈ Icc α β,
      wassersteinOnePrimal (R.flow.kernelProbability b x₀.time hb0 x₀.point)
        (R.flow.kernelProbability b t hbt (γ s)) < (A₀ : ℝ≥0∞) := by
    intro s hs
    have hd : edist α s ≤ ENNReal.ofReal (β - α) := by
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    have hl : edist (γ α) (γ s) ≤ ENNReal.ofReal (β - α) := by
      have := hLip.edist_le_mul_of_le hαI hs hd
      rwa [ENNReal.coe_one, one_mul] at this
    have hA : ((A₀ : ℝ≥0) : ℝ≥0∞) = E0 + ENNReal.ofReal (β - α) + 1 := by
      change ENNReal.ofReal (E0.toReal + (β - α) + 1) = _
      rw [ENNReal.ofReal_add (by linarith [ENNReal.toReal_nonneg (a := E0)]) zero_le_one,
        ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith), ENNReal.ofReal_toReal hE0t,
        ENNReal.ofReal_one]
    rw [hA]
    calc _ ≤ E0 + wassersteinOnePrimal (R.flow.kernelProbability b t hbt (γ α))
            (R.flow.kernelProbability b t hbt (γ s)) := wassersteinOnePrimal_triangle _ _ _
      _ ≤ E0 + ENNReal.ofReal (β - α) :=
          add_le_add le_rfl ((wassersteinOnePrimal_kernel_le_edist R.flow b t hbt _ _).trans hl)
      _ < _ := ENNReal.lt_add_right (by finiteness) one_ne_zero
  have hzP : ∀ s ∈ Icc α β, (⟨t, γ s⟩ : R.flow.SpaceTime) ∈
      R.flow.parabolicNeighborhood x₀ A₀ Tm 0 hbase := fun s hs =>
    ⟨hbt, by rw [hx₀t]; push_cast; linarith, hγW s hs⟩
  obtain ⟨C₁, hC₁⟩ := hGP Y Z hlim φ R C hZ x₀ hx₀t A₀ Tm hbase
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2 with hp
  set q : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hq
  have hn0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hp0 : p ≤ 0 := by rw [hp]; linarith
  set Kmax : ℝ := max C₁ 0 * (τ / 2) ^ p with hKmax
  have hKmax0 : 0 ≤ Kmax := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  set Mx : ℝ := (4 * Real.pi * τ) ^ q * Kmax with hMx
  have hMx0 : 0 ≤ Mx := mul_nonneg (Real.rpow_nonneg (by positivity) _) hKmax0
  set Dd : ℝ := Real.sqrt (10 * τ * (-Real.log δ + Real.log (Mx + 1))) with hDd
  have hDd0 : 0 ≤ Dd := Real.sqrt_nonneg _
  refine ⟨x₀, hx₀t, Real.toNNReal ((A₀ : ℝ) + Dd), Tm, hbase, Kmax,
    fun s hs x hx1 hx2 => ?_⟩
  set z : R.flow.regularPart := ⟨⟨t, γ s⟩, hreg s hs⟩ with hz
  have hxz : ((x : R.flow.SpaceTime).time : ℝ) < (t : ℝ) := by linarith
  have hxzI : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time :=
    Subtype.coe_le_coe.1 hxz.le
  have hsx1 : (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) := by
    rw [hb]; exact hx1
  set g : ℝ := (t : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) with hg
  have hg1 : τ / 2 ≤ g := by rw [hg]; linarith
  have hg2 : g ≤ τ := by rw [hg]; linarith
  have hg0 : 0 < g := by linarith
  -- the Gaussian bound with the gap made uniform
  have hK : ∀ d : ℝ, 0 ≤ d → ENNReal.ofReal d ≤ wassersteinOnePrimal
        (R.flow.kernelProbability _ _ hxzI (z : R.flow.SpaceTime).point)
        (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure →
      R.flow.regularPartHeatKernel ⟨t, γ s⟩ x ≤ Kmax * Real.exp (-(d ^ 2 / (10 * g))) := by
    intro d hd hdW
    have h := hC₁ z (hzP s hs) x hxzI hsx1 hxz d hd hdW
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc C₁ * g ^ p ≤ max C₁ 0 * g ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hg0.le _)
      _ ≤ Kmax := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hg1 hp0) (le_max_right _ _)
  refine ⟨?_, fun hδK => ?_⟩
  · have h := hK 0 le_rfl (by rw [ENNReal.ofReal_zero]; exact zero_le)
    simpa using h
  -- the superlevel bound on the transport distance
  have hW : wassersteinOnePrimal
      (R.flow.kernelProbability _ _ hxzI (z : R.flow.SpaceTime).point)
      (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
        ENNReal.ofReal Dd := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨r, hr0, hDr, hrW⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    have hDr' : Dd < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hDd0).1 hDr
    have hbd := hK r hr0 hrW.le
    have h2 := mul_exp_neg_sq_div_lt_exp_neg hMx0 hτ hDr'
    rw [neg_neg, Real.exp_log hδ] at h2
    have hc4 : (4 * Real.pi * g) ^ q ≤ (4 * Real.pi * τ) ^ q :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
    have hex : Real.exp (-(r ^ 2 / (10 * g))) ≤ Real.exp (-(r ^ 2 / (10 * τ))) :=
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg r)
        (by positivity) (by linarith)))
    have h3 : (4 * Real.pi * g) ^ q * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x ≤
        Mx * Real.exp (-(r ^ 2 / (10 * τ))) :=
      calc (4 * Real.pi * g) ^ q * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x
          ≤ (4 * Real.pi * g) ^ q * (Kmax * Real.exp (-(r ^ 2 / (10 * g)))) :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (by positivity) _)
        _ ≤ (4 * Real.pi * τ) ^ q * (Kmax * Real.exp (-(r ^ 2 / (10 * τ)))) :=
            mul_le_mul hc4 (mul_le_mul_of_nonneg_left hex hKmax0)
              (mul_nonneg hKmax0 (Real.exp_pos _).le) (Real.rpow_nonneg (by positivity) _)
        _ = Mx * Real.exp (-(r ^ 2 / (10 * τ))) := by rw [hMx]; ring
    linarith
  have hsx : b ≤ (x : R.flow.SpaceTime).time := Subtype.coe_le_coe.1 hsx1
  have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times R.flow b
    (x : R.flow.SpaceTime).time (z : R.flow.SpaceTime).time (x : R.flow.SpaceTime).time hsx
    hxzI le_rfl (z : R.flow.SpaceTime).point (x : R.flow.SpaceTime).point
  rw [kernelProbability_self] at hmono
  refine ⟨hsx, by rw [hx₀t]; push_cast; linarith, ?_⟩
  have hA : ((Real.toNNReal ((A₀ : ℝ) + Dd) : ℝ≥0) : ℝ≥0∞) =
      (A₀ : ℝ≥0∞) + ENNReal.ofReal Dd := by
    change ENNReal.ofReal ((A₀ : ℝ) + Dd) = _
    rw [ENNReal.ofReal_add A₀.coe_nonneg hDd0, ENNReal.ofReal_coe_nnreal]
  rw [hA]
  calc _ ≤ wassersteinOnePrimal (R.flow.kernelProbability b x₀.time hb0 x₀.point)
          (R.flow.kernelProbability b t hbt (γ s)) +
        wassersteinOnePrimal (R.flow.kernelProbability b t hbt (γ s))
          (R.flow.kernelProbability b _ hsx (x : R.flow.SpaceTime).point) :=
        wassersteinOnePrimal_triangle _ _ _
    _ ≤ wassersteinOnePrimal (R.flow.kernelProbability b x₀.time hb0 x₀.point)
          (R.flow.kernelProbability b t hbt (γ s)) + ENNReal.ofReal Dd :=
        add_le_add le_rfl (hmono.trans hW)
    _ < _ := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hγW s hs)

end RicciFlow.Bamler.Structure
