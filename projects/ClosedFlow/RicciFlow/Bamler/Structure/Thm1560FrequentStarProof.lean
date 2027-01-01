/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFloorProof

/-! # Frequent radius `≥ ε` near a point puts it in `ℛ*`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859.

`Thm1560SlabRadiusFrequentStarStatement` is closed over one child,
`Thm1560SlabRadiusBallFloorStatement`: `r̃ ≥ ε` at `y` gives `r̃ ≥ c ε` on the natural parabolic
ball `P(y; c ε) = P*(y; cε, -(cε)², (cε)²)`, `c = c(n) > 0`.

* `mem_parabolicBall_swap` — `y ∈ P(x; r)` and `2 r² ≤ ρ²` give `x ∈ P(y; ρ)` (monotonicity of
  the `W₁`-distance of kernels backwards in time, Bamler II `Lem_monotonicity_W1`, and the
  symmetry of `W₁`; Bamler, HK paper, `Prop_basic_parab_nbhd`(bb)).
* `thm1560SlabRadiusFrequentStar_of_ballFloor` — the frequent hypothesis gives `y ∈ P(z; cε/2)`
  with `t(y) < 0` and `r̃(y) ≥ ε` (parabolic balls are neighbourhoods,
  `MetricFlow.parabolicBall_mem_nhds`); then `z ∈ P(y; cε)`, so `r̃(z) ≥ cε > 0`; along a window
  family converging to `z` the slab radii tend to `r̃(z)`, and the smoothness claim
  `thm1560WindowSmooth` (`Cl_rrm_RRstar_conv`(a)) puts `z` in `ℛ*` of the window
  `(t(z) - 1, 0)`.

The route avoids the death clause of (g) and any past continuity of kernels: the child is the
`P*`–`P` comparison of the rows (Bamler, HK paper, `Cor_P_sub_Pvar`(b)) passed to the limit
(Bamler III, `Lem_conv_P_star`(b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Swapping the centre of a parabolic ball.** If `y ∈ P(x; r)`, `r ≤ ρ` and `2 r² ≤ ρ²`, then
`x ∈ P(y; ρ)`: the base time `t(y) - ρ²` lies below `t(x) - r²`, where the kernels of `x` and
`y` are `r`-close, and the `W₁`-distance only decreases backwards in time. -/
theorem mem_parabolicBall_swap {I : Set ℝ} (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    {r ρ : ℝ≥0} (hrρ : r ≤ ρ) (h2 : 2 * r ^ 2 ≤ ρ ^ 2)
    (hbx : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) (hby : (y.time : ℝ) - (ρ ^ 2 : ℝ≥0) ∈ I)
    (hy : y ∈ F.parabolicBall x r hbx) : x ∈ F.parabolicBall y ρ hby := by
  obtain ⟨hyl, hyu, hcost⟩ := hy
  have hyl' : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ y.time := hyl
  have h2' : 2 * ((r ^ 2 : ℝ≥0) : ℝ) ≤ ((ρ ^ 2 : ℝ≥0) : ℝ) := by exact_mod_cast h2
  have hr0 : (0 : ℝ) ≤ ((r ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  let sx : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hbx⟩
  let sy : I := ⟨(y.time : ℝ) - (ρ ^ 2 : ℝ≥0), hby⟩
  have hsyx : sy ≤ sx := by
    change (y.time : ℝ) - (ρ ^ 2 : ℝ≥0) ≤ (x.time : ℝ) - (r ^ 2 : ℝ≥0)
    linarith
  have hsxy : sx ≤ y.time := hyl
  have hsxx : sx ≤ x.time := sub_le_self _ (NNReal.coe_nonneg _)
  have hsyl : sy ≤ x.time := hsyx.trans hsxx
  refine ⟨hsyl, by linarith, ?_⟩
  have hmono := F.wassersteinOnePrimal_kernel_mono_of_terminal_times sy sx y.time x.time hsyx
    hsxy hsxx y.point x.point
  calc wassersteinOnePrimal (F.kernelProbability sy y.time (hsyx.trans hsxy) y.point)
        (F.kernelProbability sy x.time hsyl x.point)
      ≤ wassersteinOnePrimal (F.kernelProbability sx y.time hsxy y.point)
        (F.kernelProbability sx x.time hsxx x.point) := hmono
    _ = wassersteinOnePrimal (F.kernelProbability sx x.time hsxx x.point)
        (F.kernelProbability sx y.time hsxy y.point) := wassersteinOnePrimal_comm _ _
    _ < (r : ℝ≥0∞) := hcost
    _ ≤ (ρ : ℝ≥0∞) := by exact_mod_cast hrρ

variable (E) in
/-- **Child: `r̃ ≥ ε` at `y` gives `r̃ ≥ cε` on `P(y; cε)`** (Bamler III, proof of `Lem_tdrrm`,
l.4848–4859; Bamler, HK paper arXiv:2008.07093, `Cor_P_sub_Pvar`(b); Bamler III
`Lem_conv_P_star`(b), l.4610–4617). There is a dimensional `c > 0` such that, for the slab
radius `r̃` of a limit-row slab limit, if `t(y), t(z) < 0`, `r̃(y) ≥ ε > 0` and
`z ∈ P(y; cε)` (the natural parabolic ball `P*(y; cε, -(cε)², (cε)²)` of `R.flow`), then
`r̃(z) ≥ cε`.

*Why true.* Take window families `y_k → y`, `z_k → z` on a common window `(a, 0)`,
`a < min(t(y), t(z)) - 1`, of a far tail of `φ ∘ ψ`. Their slab radii tend to `r̃(y)`, `r̃(z)`
(`Thm1560IsSlabWindowRadius`), so eventually `r_Rm(y_k) ≥ ε/2`: `|Rm| ≤ 4ε⁻²` on the two-sided
cylinder `P(y_k; ε/2)` of the (smooth, compact) row, inside its slab, whose start tends to `-∞`.
By `Lem_conv_P_star`(b), `z ∈ P*(y; cε, -(cε)², (cε)²)` gives
`z_k ∈ P*(y_k; 2cε, -2(cε)², 2(cε)²)` for large `k`. With `r = cε`, `|Ric| ≤ K(n) r⁻²` on
`P(y_k; A' r, -2r², 2r²)` once `A' c ≤ 1/2`, so `Cor_P_sub_Pvar`(b) (with `A = 2`, `T^± = 2`,
`K = K(n)`, `A' = A'(n)`) gives `z_k ∈ P(y_k; A' r, -2r², 2r²)`, a small conventional
cylinder about `y_k`. For `c = c(n)` small, the cylinder `P(z_k; cε)` then lies in
`P(y_k; ε/2)` (distances are distorted by a bounded factor there, as `|Ric| ≤ C ε⁻²`), so
`r_Rm(z_k) ≥ cε` and `r̃(z) = lim r_Rm(z_k) ≥ cε`. No continuity of kernels in time is used. -/
def Thm1560SlabRadiusBallFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ c : ℝ≥0, 0 < c ∧
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (y z : R.flow.SpaceTime) (ε : ℝ≥0), 0 < ε → (y.time : ℝ) < 0 → (z.time : ℝ) < 0 →
        (ε : ℝ≥0∞) ≤ Rad y →
        ∀ hb : (y.time : ℝ) - ((c * ε) ^ 2 : ℝ≥0) ∈ R.times,
          z ∈ R.flow.parabolicBall y (c * ε) hb → ((c * ε : ℝ≥0) : ℝ≥0∞) ≤ Rad z

/-- **`Thm1560SlabRadiusFrequentStarStatement` over the ball floor** (Bamler III, proof of
`Lem_tdrrm`, l.4848–4859). With `ρ = cε` and `r = ρ/2`, the ball `P(z; r)` and `{t < 0}` are
neighbourhoods of `z`, so some `y` in both has `r̃(y) ≥ ε`; `mem_parabolicBall_swap` gives
`z ∈ P(y; ρ)`, the child `r̃(z) ≥ ρ > 0`, and `thm1560WindowSmooth` puts `z` in `ℛ*` of the window
`(t(z) - 1, 0)` of a far tail of `φ ∘ ψ`. -/
theorem thm1560SlabRadiusFrequentStar_of_ballFloor
    (hfl : Thm1560SlabRadiusBallFloorStatement.{u} E) :
    Thm1560SlabRadiusFrequentStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad z hz ε hε hfr
  obtain ⟨c, hc, hball⟩ := @hfl inferInstance
  have hR : R.times = Iic 0 := hZ.2.1
  set e : ℝ≥0 := ε.toNNReal with he_def
  have he : 0 < e := Real.toNNReal_pos.mpr hε
  set ρ : ℝ≥0 := c * e with hρ_def
  have hρ : 0 < ρ := mul_pos hc he
  set r : ℝ≥0 := ρ / 2 with hr_def
  have hr : 0 < r := div_pos hρ two_pos
  have hrρ : r ≤ ρ := by
    have : ρ / 2 ≤ ρ := NNReal.half_le_self ρ
    exact this
  have h2 : 2 * r ^ 2 ≤ ρ ^ 2 := by
    have h2' : (2 : ℝ) * ((ρ : ℝ) / 2) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith [sq_nonneg (ρ : ℝ)]
    have : ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ ((ρ ^ 2 : ℝ≥0) : ℝ) := by
      simp only [hr_def, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
      exact h2'
    exact_mod_cast this
  have hbz : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times := by
    refine (Set.ext_iff.mp hR _).mpr (mem_Iic.mpr ?_)
    linarith [NNReal.coe_nonneg (r ^ 2)]
  have hnb : ∀ᶠ y in 𝓝 z, y ∈ R.flow.parabolicBall z r hbz :=
    R.flow.parabolicBall_mem_nhds z r hr hbz
  have htime : ∀ᶠ y in 𝓝 z, (y.time : ℝ) < 0 :=
    (R.flow.continuous_time.tendsto z).eventually (eventually_lt_nhds hz)
  obtain ⟨y, hyR, hyb, hyt⟩ := (hfr.and_eventually (hnb.and htime)).exists
  have hby : (y.time : ℝ) - ((c * e) ^ 2 : ℝ≥0) ∈ R.times := by
    refine (Set.ext_iff.mp hR _).mpr (mem_Iic.mpr ?_)
    linarith [NNReal.coe_nonneg ((c * e) ^ 2)]
  have hzy : z ∈ R.flow.parabolicBall y (c * e) hby :=
    mem_parabolicBall_swap R.flow z y hrρ h2 hbz hby hyb
  have hRz : ((c * e : ℝ≥0) : ℝ≥0∞) ≤ Rad z :=
    hball Y Z hlim φ R C hZ ψ Rad hRad y z e he hyt hz hyR hby hzy
  have hpos : 0 < Rad z :=
    lt_of_lt_of_le (by exact_mod_cast hρ) hRz
  obtain ⟨M, hlt, hS, X, hXR, hXc⟩ := selbr_exists_window_family hlim hZ hRad.1 hz
  have ha : (z.time : ℝ) - 1 < 0 := by linarith
  have hT := hRad.2 _ _ M hlt hS X hXR hXc
  have hlpos : 0 < liminf (fun k => selbrSlabRadius Z R (φ (ψ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop := by
    rw [hT.liminf_eq]
    exact hpos
  have hsm := thm1560WindowSmooth Y Z hlim φ R C hZ ψ hRad.1 _ ha M hlt hS X hXc hlpos
  exact ⟨_, M, hlt, hS, limitRowWindow_nontrivial ha hlt hS, X none, hXR, hsm⟩

/-- **`Thm1560SlabRadiusZeroContinuityStatement` over the ball floor.** -/
theorem thm1560SlabRadiusZeroContinuity_of_ballFloor
    (hfl : Thm1560SlabRadiusBallFloorStatement.{u} E) :
    Thm1560SlabRadiusZeroContinuityStatement.{u} E :=
  thm1560SlabRadiusZeroContinuity_of_frequentStar (thm1560SlabRadiusFrequentStar_of_ballFloor hfl)

/-- **`Thm1560SlabRadiusContinuousStatement` over the ball floor.** -/
theorem thm1560SlabRadiusContinuous_of_ballFloor
    (hfl : Thm1560SlabRadiusBallFloorStatement.{u} E) :
    Thm1560SlabRadiusContinuousStatement.{u} E :=
  thm1560SlabRadiusContinuous_of_frequentStar (thm1560SlabRadiusFrequentStar_of_ballFloor hfl)

end RicciFlow.Bamler.Structure
