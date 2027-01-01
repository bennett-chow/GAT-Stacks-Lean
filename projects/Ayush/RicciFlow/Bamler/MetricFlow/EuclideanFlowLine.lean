/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductGaussianL1Mixture
import RicciFlow.Probability.GaussianHeatKernel

/-!
# The Gaussian regularization law on the line

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 3.1(6)
in the restricted form of Lemma 3.3, for the heat kernels of Example 3.48 on `ℝ`.

Write `Φ` for Bamler's profile, the distribution function of `γ₂ = N(0, 2)`, and `K = Φ⁻¹`. For a
`T^{-1/2}`-Lipschitz `f : ℝ → ℝ` with `T > 0` and elapsed time `τ ≥ 0`, the heat evolution
`P_τ(x) = ∫ Φ(f(x + √τ u)) dγ₂(u)` of the data `Φ ∘ f` (the average over `N(x, 2τ)`) satisfies

`K ∘ P_τ` is `(τ + T)^{-1/2}`-Lipschitz (`lipschitzWith_lineHeatProfile`).

This is the Bakry–Ledoux (Bobkov) form of Gaussian isoperimetry for the heat semigroup.

**Proof.** `P_τ(x)` is the `γ₂ ⊗ γ₂`-measure of the subgraph `{(u, v) : v ≤ f(x + √τ u)}`
(`integral_gaussianProfile_eq_prod`). Let `L = T^{-1/2}` and first assume `τ L² < 1`. Rotate the
plane by the angle `θ` with `tan θ = √τ L`; this preserves `γ₂ ⊗ γ₂`. Because `tan θ < 1`, every
section of the rotated subgraph in the new vertical direction is a closed lower half-line, so the
rotated subgraph is the subgraph of a measurable function `r`. The horizontal shift by `ε` of the
original subgraph lies inside the rotated subgraph shifted up by `c₀ = |ε| L/√(1 + τ L²)`
(`integral_gaussianProfile_shift_le_of_rotation`). The mixture lemma
`gaussianQuantileReal_integral_shift_le` bounds the effect of a vertical shift on `K`, and
`L/√(1 + τ L²) = (τ + T)^{-1/2}` (`lipschitzWith_lineHeatProfile_of_lt`). For long times, steps of
length `T/2` are composed with the semigroup law `lineHeatProfile_add`; each step increases `T`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Bamler

/-- Bamler's profile is the distribution function of `γ₂ = N(0, 2)`. -/
theorem gaussianProfile_eq_measureReal (a : ℝ) :
    gaussianProfile a = (gaussianReal 0 2).real (Iic a) :=
  cdf_eq_real _ _

/-- The inverse profile is measurable. -/
theorem measurable_gaussianQuantileReal : Measurable gaussianQuantileReal := by
  have h : gaussianQuantileReal = (Ioo (0 : ℝ) 1).piecewise gaussianQuantileReal (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, gaussianQuantileReal]
  rw [h]
  exact continuousOn_gaussianQuantileReal.measurable_piecewise continuousOn_const measurableSet_Ioo

/-- The `γ₂`-average of `Φ ∘ F` is the `γ₂ ⊗ γ₂`-measure of the subgraph of `F`. -/
theorem integral_gaussianProfile_eq_prod {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ u, gaussianProfile (F u) ∂gaussianReal 0 2 =
      ((gaussianReal 0 2).prod (gaussianReal 0 2) {p : ℝ × ℝ | p.2 ≤ F p.1}).toReal := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ F p.1} :=
    measurableSet_le measurable_snd (hF.comp measurable_fst)
  rw [Measure.prod_apply hS, ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)]
  congr with u
  rw [gaussianProfile_eq_measureReal, measureReal_def]
  rfl

/-- **One rotation step.** Let `f` be `L`-Lipschitz, `a ≥ 0`, and `(c, s)` a rotation with
`a L |s| < c`. If `L |ε - a s c₀| ≤ c c₀` with `c₀ ≥ 0`, then the shift by `ε` of the heat
average of `Φ ∘ f` over `a · γ₂` is at most the profile of its quantile shifted by `c₀`.

The data `Φ(f(x + a u))` is the probability that `v ≤ f(x + a u)` for independent
`(u, v) ∼ γ₂ ⊗ γ₂`. After the rotation `(c, s)` the subgraph becomes the subgraph of a function
`r` of the new first coordinate, while the shifted subgraph lies below `r + c₀`. -/
theorem integral_gaussianProfile_shift_le_of_rotation {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {a c s c₀ ε : ℝ} (ha : 0 ≤ a) (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : a * L * |s| < c) (hc₀ : 0 ≤ c₀) (hB : L * |ε - a * s * c₀| ≤ c * c₀) (x : ℝ) :
    ∫ u, gaussianProfile (f (x + ε + a * u)) ∂gaussianReal 0 2 ≤
      gaussianProfile (gaussianQuantileReal
        (∫ u, gaussianProfile (f (x + a * u)) ∂gaussianReal 0 2) + c₀) := by
  have hfc := hf.continuous
  have hlip (y z : ℝ) : f y - f z ≤ L * |y - z| := by
    have := hf.dist_le_mul y z
    rw [Real.dist_eq, Real.dist_eq] at this
    linarith [le_abs_self (f y - f z)]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ → ℝ, ψ = fun u v => s * u + c * v - f (x + a * (c * u - s * v)) :=
    ⟨_, rfl⟩
  set κ : ℝ := c - a * L * |s| with hκ
  have hκpos : 0 < κ := by rw [hκ]; linarith
  -- uniform strict monotonicity of `ψ` in its second variable
  have hmono (u v₁ v₂ : ℝ) (h : v₁ ≤ v₂) : ψ u v₁ + κ * (v₂ - v₁) ≤ ψ u v₂ := by
    have h1 := hlip (x + a * (c * u - s * v₂)) (x + a * (c * u - s * v₁))
    have h2 : |x + a * (c * u - s * v₂) - (x + a * (c * u - s * v₁))| = a * |s| * (v₂ - v₁) := by
      rw [show x + a * (c * u - s * v₂) - (x + a * (c * u - s * v₁)) = (a * s) * (v₁ - v₂) by
        ring, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonpos (by linarith : v₁ - v₂ ≤ 0)]
      ring
    rw [h2] at h1
    rw [hψ, hκ]
    linarith
  have hcont (u : ℝ) : Continuous (ψ u) := by rw [hψ]; fun_prop
  -- each section of the rotated subgraph is a closed lower half-line
  have hroot (u : ℝ) : ∃ r, ∀ v, ψ u v ≤ 0 ↔ v ≤ r := by
    set M := |ψ u 0| / κ
    have hM : 0 ≤ M := div_nonneg (abs_nonneg _) hκpos.le
    have hκM : κ * M = |ψ u 0| := mul_div_cancel₀ _ hκpos.ne'
    have hlo : ψ u (-M) ≤ 0 := by
      have := hmono u (-M) 0 (by linarith)
      linarith [le_abs_self (ψ u 0)]
    have hhi : 0 ≤ ψ u M := by
      have := hmono u 0 M hM
      linarith [neg_abs_le (ψ u 0)]
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) (hcont u).continuousOn
      ⟨hlo, hhi⟩
    refine ⟨r, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      have h1 := hmono u r v hlt.le
      have h2 : 0 < κ * (v - r) := mul_pos hκpos (by linarith)
      linarith
    · have h1 := hmono u v r hv
      have h2 : 0 ≤ κ * (r - v) := mul_nonneg hκpos.le (by linarith)
      linarith
  choose r hr using hroot
  have hrm : Measurable r := by
    refine measurable_of_Ici fun b => ?_
    have hset : r ⁻¹' Ici b = {u | ψ u b ≤ 0} := by
      ext u
      simp [hr u b]
    rw [hset]
    have : Continuous fun u => ψ u b := by rw [hψ]; fun_prop
    exact measurableSet_le this.measurable measurable_const
  -- the rotation preserves `γ₂ ⊗ γ₂`
  have hρ := gaussianReal_prod_map_planeRotation 2 hcs
  have hρm : Measurable (planeRotation c s) := (planeRotation c s).continuous.measurable
  have hpre {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
      (gaussianReal 0 2).prod (gaussianReal 0 2) S =
        (gaussianReal 0 2).prod (gaussianReal 0 2) (planeRotation c s ⁻¹' S) := by
    conv_lhs => rw [← hρ]
    exact Measure.map_apply hρm hS
  have hS₀ : MeasurableSet {p : ℝ × ℝ | p.2 ≤ f (x + a * p.1)} :=
    measurableSet_le measurable_snd (by fun_prop)
  have hSε : MeasurableSet {p : ℝ × ℝ | p.2 ≤ f (x + ε + a * p.1)} :=
    measurableSet_le measurable_snd (by fun_prop)
  have hD₀ : planeRotation c s ⁻¹' {p : ℝ × ℝ | p.2 ≤ f (x + a * p.1)} =
      {p : ℝ × ℝ | p.2 ≤ r p.1} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, planeRotation_apply]
    rw [← hr p.1 p.2, hψ]
    constructor <;> intro h <;> linarith
  have hD₁ : planeRotation c s ⁻¹' {p : ℝ × ℝ | p.2 ≤ f (x + ε + a * p.1)} ⊆
      {p : ℝ × ℝ | p.2 ≤ r p.1 + c₀} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, planeRotation_apply] at hp ⊢
    have key : ψ p.1 (p.2 - c₀) ≤ 0 := by
      rw [hψ]
      have h1 := hlip (x + ε + a * (c * p.1 - s * p.2)) (x + a * (c * p.1 - s * (p.2 - c₀)))
      rw [show x + ε + a * (c * p.1 - s * p.2) - (x + a * (c * p.1 - s * (p.2 - c₀))) =
        ε - a * s * c₀ by ring] at h1
      linarith
    linarith [(hr p.1 (p.2 - c₀)).1 key]
  have hint₀ : ∫ u, gaussianProfile (f (x + a * u)) ∂gaussianReal 0 2 =
      ∫ u, gaussianProfile (r u) ∂gaussianReal 0 2 := by
    rw [integral_gaussianProfile_eq_prod (F := fun u => f (x + a * u)) (by fun_prop),
      integral_gaussianProfile_eq_prod hrm, hpre hS₀, hD₀]
  have hint₁ : ∫ u, gaussianProfile (f (x + ε + a * u)) ∂gaussianReal 0 2 ≤
      ∫ u, gaussianProfile (r u + c₀) ∂gaussianReal 0 2 := by
    rw [integral_gaussianProfile_eq_prod (F := fun u => f (x + ε + a * u)) (by fun_prop),
      integral_gaussianProfile_eq_prod (F := fun u => r u + c₀) (hrm.add_const c₀), hpre hSε]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hD₁)
  have hmix := gaussianQuantileReal_integral_shift_le (gaussianReal 0 2) hrm hc₀
  rw [hint₀]
  calc _ ≤ ∫ u, gaussianProfile (r u + c₀) ∂gaussianReal 0 2 := hint₁
    _ = gaussianProfile (gaussianQuantileReal
          (∫ u, gaussianProfile (r u + c₀) ∂gaussianReal 0 2)) :=
        (gaussianProfile_gaussianQuantileReal
          (integral_gaussianProfile_mem_Ioo _ (hrm.add_const c₀))).symm
    _ ≤ _ := strictMono_gaussianProfile.monotone hmix

/-- **The line law for one short step.** If `f` is `L`-Lipschitz and `a² L² < 1`, then the
quantile of the heat average of `Φ ∘ f` over `a · γ₂` is `L/√(1 + a² L²)`-Lipschitz. -/
theorem gaussianQuantileReal_integral_le_of_sq_lt {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {a : ℝ} (ha : 0 ≤ a) (haL : a ^ 2 * L ^ 2 < 1) (x x' : ℝ) :
    gaussianQuantileReal (∫ u, gaussianProfile (f (x' + a * u)) ∂gaussianReal 0 2) ≤
      gaussianQuantileReal (∫ u, gaussianProfile (f (x + a * u)) ∂gaussianReal 0 2) +
        L / Real.sqrt (1 + a ^ 2 * L ^ 2) * dist x' x := by
  set q := Real.sqrt (1 + a ^ 2 * L ^ 2) with hqdef
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 1 + a ^ 2 * L ^ 2 := Real.sq_sqrt (by positivity)
  set c := q⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hq
  have hcq : c * q = 1 := inv_mul_cancel₀ hq.ne'
  have hc2 : c ^ 2 + a ^ 2 * L ^ 2 * c ^ 2 = 1 := by
    have : c ^ 2 * q ^ 2 = 1 := by rw [← mul_pow, hcq, one_pow]
    rw [hq2] at this
    linarith
  set ε := x' - x
  have hx' (u : ℝ) : x' + a * u = x + ε + a * u := by simp only [ε]; ring
  simp_rw [hx']
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have haLc : 0 ≤ a * L * c := by positivity
  have hA (σ : ℝ) (hσ : |σ| = 1) : a * L * |σ * (a * L * c)| < c := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg haLc]
    have : a * L * (a * L * c) = a ^ 2 * L ^ 2 * c := by ring
    rw [this]
    nlinarith
  set c₀ := |ε| * L * c with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  -- the rotation sine carries the sign of the shift
  obtain ⟨σ, hσ, hσε⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |ε| = ε := by
    rcases le_or_gt 0 ε with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_neg h]; ring⟩
  have hcs : c ^ 2 + (σ * (a * L * c)) ^ 2 = 1 := by
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    rw [mul_pow, hσ2, one_mul]
    linarith [hc2]
  have hB : L * |ε - a * (σ * (a * L * c)) * c₀| ≤ c * c₀ := by
    have : ε - a * (σ * (a * L * c)) * c₀ = ε * c ^ 2 := by
      rw [hc₀def]
      have : a * (σ * (a * L * c)) * (|ε| * L * c) = (σ * |ε|) * (a ^ 2 * L ^ 2 * c ^ 2) := by ring
      rw [this, hσε]
      linear_combination (-ε) * hc2
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg c), hc₀def]
    apply le_of_eq
    ring
  have hmain := integral_gaussianProfile_shift_le_of_rotation hf ha hcs (hA σ hσ) hc₀ hB x
  have h1 := integral_gaussianProfile_mem_Ioo (gaussianReal 0 2)
    (f := fun u => f (x + ε + a * u)) (by have := hf.continuous; fun_prop)
  have h2 := gaussianProfile_mem_Ioo
    (gaussianQuantileReal (∫ u, gaussianProfile (f (x + a * u)) ∂gaussianReal 0 2) + c₀)
  have hK := monotoneOn_gaussianQuantileReal h1 h2 hmain
  rw [gaussianQuantileReal_gaussianProfile] at hK
  have hc₀' : c₀ = L / q * dist x' x := by
    rw [hc₀def, Real.dist_eq, hcdef]
    simp only [ε]
    ring
  rw [← hc₀']
  exact hK

/-- The heat evolution on the line of the profile data `Φ ∘ f` for elapsed time `τ`, in the
normalization `∂ₜu = ∂²u`: the average of `Φ ∘ f` over `N(x, 2τ)`, written as
`x ↦ ∫ Φ(f(x + √τ u)) dγ₂(u)`. -/
def lineHeatProfile (τ : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, gaussianProfile (f (x + Real.sqrt τ * u)) ∂gaussianReal 0 2

/-- The constant of one short step: `T^{-1/2}/√(1 + τ/T) = (τ + T)^{-1/2}`. -/
private theorem short_step_constant {T τ : ℝ≥0} (hT : 0 < T) :
    (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) /
        Real.sqrt (1 + Real.sqrt τ ^ 2 * (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) ^ 2) =
      (((NNReal.sqrt (τ + T))⁻¹ : ℝ≥0) : ℝ) := by
  have hTr : (0 : ℝ) < T := hT
  have hτT : (0 : ℝ) < τ + T := by positivity
  push_cast
  rw [Real.sq_sqrt τ.coe_nonneg, inv_pow, Real.sq_sqrt hTr.le,
    show (1 : ℝ) + τ * (T : ℝ)⁻¹ = (τ + T) / T by field_simp; ring,
    Real.sqrt_div hτT.le]
  have h1 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hTr).ne'
  have h2 : Real.sqrt (τ + T) ≠ 0 := (Real.sqrt_pos.2 hτT).ne'
  field_simp

/-- **The line law for one short step `τ < T`.** -/
theorem lipschitzWith_lineHeatProfile_of_lt {T τ : ℝ≥0} (hτ : τ < T) {f : ℝ → ℝ}
    (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) :
    LipschitzWith (NNReal.sqrt (τ + T))⁻¹
      fun x => gaussianQuantileReal (lineHeatProfile τ f x) := by
  have hT : 0 < T := (zero_le : 0 ≤ τ).trans_lt hτ
  have hTr : (0 : ℝ) < T := hT
  have haL : Real.sqrt τ ^ 2 * (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) ^ 2 < 1 := by
    push_cast
    rw [Real.sq_sqrt τ.coe_nonneg, inv_pow, Real.sq_sqrt hTr.le, ← div_eq_mul_inv,
      div_lt_one hTr]
    exact_mod_cast hτ
  refine LipschitzWith.of_le_add_mul _ fun x x' => ?_
  have h := gaussianQuantileReal_integral_le_of_sq_lt hf (Real.sqrt_nonneg τ) haL x' x
  rw [short_step_constant hT] at h
  exact h

/-- The semigroup law of the line heat evolution on profile data. -/
theorem lineHeatProfile_add {f : ℝ → ℝ} (hf : Continuous f) (τ₁ τ₂ : ℝ≥0) (x : ℝ) :
    lineHeatProfile (τ₁ + τ₂) f x =
      lineHeatProfile τ₁ (fun y => gaussianQuantileReal (lineHeatProfile τ₂ f y)) x := by
  unfold lineHeatProfile
  have hin (y : ℝ) : gaussianProfile (gaussianQuantileReal
      (∫ u, gaussianProfile (f (y + Real.sqrt τ₂ * u)) ∂gaussianReal 0 2)) =
      ∫ u, gaussianProfile (f (y + Real.sqrt τ₂ * u)) ∂gaussianReal 0 2 :=
    gaussianProfile_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo _ (by fun_prop))
  simp_rw [hin]
  have hsq : Real.sqrt (Real.sqrt τ₁ ^ 2 + Real.sqrt τ₂ ^ 2) =
      Real.sqrt ((τ₁ + τ₂ : ℝ≥0) : ℝ) := by
    rw [Real.sq_sqrt τ₁.coe_nonneg, Real.sq_sqrt τ₂.coe_nonneg, NNReal.coe_add]
  have hprod := gaussianReal_prod_map_add 2 (Real.sqrt τ₁) (Real.sqrt τ₂)
  rw [hsq] at hprod
  have hΦ := continuous_gaussianProfile
  have hg : Measurable fun w => gaussianProfile (f (x + w)) := by fun_prop
  calc ∫ u, gaussianProfile (f (x + Real.sqrt ((τ₁ + τ₂ : ℝ≥0) : ℝ) * u)) ∂gaussianReal 0 2
      = ∫ w, gaussianProfile (f (x + w))
          ∂(gaussianReal 0 2).map (fun u => Real.sqrt ((τ₁ + τ₂ : ℝ≥0) : ℝ) * u) :=
        (integral_map (by fun_prop) hg.aestronglyMeasurable).symm
    _ = ∫ w, gaussianProfile (f (x + w)) ∂((gaussianReal 0 2).prod (gaussianReal 0 2)).map
          (fun p => Real.sqrt τ₁ * p.1 + Real.sqrt τ₂ * p.2) := by rw [hprod]
    _ = ∫ p, gaussianProfile (f (x + (Real.sqrt τ₁ * p.1 + Real.sqrt τ₂ * p.2)))
          ∂(gaussianReal 0 2).prod (gaussianReal 0 2) :=
        integral_map (by fun_prop) hg.aestronglyMeasurable
    _ = ∫ u₁, ∫ u₂, gaussianProfile (f (x + (Real.sqrt τ₁ * u₁ + Real.sqrt τ₂ * u₂)))
          ∂gaussianReal 0 2 ∂gaussianReal 0 2 :=
        integral_prod _ (integrable_gaussianProfile_comp _
          (φ := fun p : ℝ × ℝ => f (x + (Real.sqrt τ₁ * p.1 + Real.sqrt τ₂ * p.2)))
          (by fun_prop))
    _ = _ := by simp_rw [add_assoc]

/-- **The Gaussian regularization law on the line (Bakry–Ledoux).** If `f` is
`T^{-1/2}`-Lipschitz with `T > 0`, then for every `τ ≥ 0` the quantile `K(∫ Φ(f) dN(x, 2τ))` of
the heat evolution is `(τ + T)^{-1/2}`-Lipschitz in `x`. Short steps are composed with the
semigroup law. -/
theorem lipschitzWith_lineHeatProfile {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) (τ : ℝ≥0) :
    LipschitzWith (NNReal.sqrt (τ + T))⁻¹
      fun x => gaussianQuantileReal (lineHeatProfile τ f x) := by
  suffices H : ∀ k : ℕ, ∀ T : ℝ≥0, 0 < T → ∀ τ : ℝ≥0, τ ≤ k * (T / 2) → ∀ f : ℝ → ℝ,
      LipschitzWith (NNReal.sqrt T)⁻¹ f →
      LipschitzWith (NNReal.sqrt (τ + T))⁻¹
        fun x => gaussianQuantileReal (lineHeatProfile τ f x) by
    obtain ⟨k, hk⟩ := exists_nat_ge (τ / (T / 2))
    refine H k T hT τ ?_ f hf
    rwa [div_le_iff₀ (by positivity)] at hk
  intro k
  induction k with
  | zero =>
    intro T hT τ hτ f hf
    have hτ0 : τ = 0 := by simpa using hτ
    exact lipschitzWith_lineHeatProfile_of_lt (hτ0 ▸ hT) hf
  | succ k ih =>
    intro T hT τ hτ f hf
    by_cases hτ' : τ ≤ T / 2
    · exact lipschitzWith_lineHeatProfile_of_lt (hτ'.trans_lt (half_lt_self hT)) hf
    · push Not at hτ'
      have hg := lipschitzWith_lineHeatProfile_of_lt (half_lt_self hT) hf
      have hτ₁ : τ - T / 2 ≤ k * ((T / 2 + T) / 2) := by
        rw [tsub_le_iff_right]
        calc τ ≤ ((k + 1 : ℕ) : ℝ≥0) * (T / 2) := hτ
          _ = k * (T / 2) + T / 2 := by push_cast; ring
          _ ≤ k * ((T / 2 + T) / 2) + T / 2 := by
            gcongr
            exact le_add_self
      have h := ih (T / 2 + T) (by positivity) (τ - T / 2) hτ₁ _ hg
      have hsum : τ - T / 2 + (T / 2 + T) = τ + T := by
        rw [← add_assoc, tsub_add_cancel_of_le hτ'.le]
      rw [hsum] at h
      have hfun : (fun x => gaussianQuantileReal (lineHeatProfile τ f x)) =
          fun x => gaussianQuantileReal (lineHeatProfile (τ - T / 2)
            (fun y => gaussianQuantileReal (lineHeatProfile (T / 2) f y)) x) := by
        funext x
        rw [← lineHeatProfile_add hf.continuous, tsub_add_cancel_of_le hτ'.le]
      rw [hfun]
      exact h

/-- The line heat evolution as an average against the standard Gaussian `N(0, 1)`. -/
theorem lineHeatProfile_eq_integral_gaussianReal_one (τ : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (x : ℝ) :
    lineHeatProfile τ f x =
      ∫ r, gaussianProfile (f (x + Real.sqrt (2 * τ) * r)) ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun r => Real.sqrt 2 * r) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  unfold lineHeatProfile
  have hΦ := continuous_gaussianProfile
  have hm : Measurable fun u : ℝ => gaussianProfile (f (x + Real.sqrt τ * u)) :=
    (hΦ.measurable.comp hf).comp (by fun_prop : Measurable fun u : ℝ => x + Real.sqrt τ * u)
  rw [← hmap, integral_map (by fun_prop) hm.aestronglyMeasurable]
  congr with r
  rw [Real.sqrt_mul (by norm_num), mul_comm (Real.sqrt 2) (Real.sqrt τ), mul_assoc]

end Bamler
