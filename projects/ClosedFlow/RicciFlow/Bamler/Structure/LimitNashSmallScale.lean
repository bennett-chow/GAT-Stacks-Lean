/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RFLimitNashTransfer

/-! # Small-scale Nash entropy at a regular point of the limit, over two intrinsic children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `𝒩_x(0) := lim_{τ → 0} 𝒩_x(τ)` (l.624),
`Thm_NN_in_limit` (c) (l.5257) with its proof (l.5305–5326), and the bounds
(`eq_fxpinfty_bounds`, l.5285–5290; `eq_f_geq_m_C_star`, l.5310–5312).

`limitNashSmallScaleRegular_of_children` proves `LimitNashSmallScaleRegularStatement n`
(`RFLimitNashTransfer.lean`) over two children, both intrinsic to the limit flow:

* `LimitNashKernelFloorStatement n`: at small scales `f_x ≥ -C` `ν_{x;s}`-a.e. on `ℛ_s`, and
  `f_x` is `ν_{x;s}`-integrable on `ℛ_s` (l.5285–5290, l.5310–5312);
* `LimitNashLocalGaussianStatement n`: at arbitrarily small scales, a measurable part `A` of
  `ℛ_s` carries all but `η` of the mass of `ν_{x;s}` and `∫_A f_x dν_{x;s} ≥ n/2 - η`
  (the local concentration and the blow-up argument, l.5313–5325).

The glue splits `∫_{ℛ_s} f_x dν = ∫_A f_x dν + ∫_{ℛ_s ∖ A} f_x dν` and bounds the tail by
`-C⁺ ν(ℛ_s ∖ A) ≥ -C⁺ η` with the floor. Neither child uses the rows' curvature radii, the
radius transfer of `BoxThm25.lean` or `RFLimitNashTransferStatement`, so there is no circularity
with `rfLimitNashTransfer_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Pieces

variable {I : Set ℝ}

/-- The conjugate heat kernel `ν_{x; 𝔱(x) - τ}` of a metric flow, as a measure on the slice at
time `𝔱(x) - τ`. -/
def nashMeasure (F : MetricFlow.{u} I) (x : F.SpaceTime) (τ : ℝ) (hτ : 0 ≤ τ)
    (hs : (x.time : ℝ) - τ ∈ I) : Measure (F.Slice ⟨_, hs⟩) :=
  F.kernel ⟨_, hs⟩ x.time (show (x.time : ℝ) - τ ≤ x.time from sub_le_self _ hτ) x.point

instance (F : MetricFlow.{u} I) (x : F.SpaceTime) (τ : ℝ) (hτ : 0 ≤ τ)
    (hs : (x.time : ℝ) - τ ∈ I) : IsProbabilityMeasure (nashMeasure F x τ hτ hs) := by
  unfold nashMeasure
  infer_instance

/-- The potential `f_x = -log K(x;·) - (n/2) log(4πτ)` on the slice at time `𝔱(x) - τ`, so that
`K(x;·) = (4πτ)^{-n/2} e^{-f_x}` on the regular slice. -/
def nashPotential (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) (τ : ℝ)
    (hs : (x.time : ℝ) - τ ∈ I) : F.Slice ⟨_, hs⟩ → ℝ :=
  fun y => -Real.log (F.regularPartHeatKernel x ⟨⟨_, hs⟩, y⟩) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- Away from the junk values, `limitPointedNash` is `∫_{ℛ_s} f_x dν_{x;s} - n/2`. -/
theorem limitPointedNash_eq_setIntegral (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : (x.time : ℝ) - τ ∈ I) :
    limitPointedNash F n x τ =
      (∫ y in regularSlice F ⟨_, hs⟩, nashPotential F n x τ hs y ∂nashMeasure F x τ hτ.le hs) -
        (n : ℝ) / 2 := by
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hs⟩)]
  rfl

end Pieces

/-- **Child 1: the floor and integrability of `f_x` at small scales** (Bamler III,
`eq_fxpinfty_bounds`, l.5285–5290, and `eq_f_geq_m_C_star`, l.5310–5312). At a regular point
`x` of the limit there are `C` and `τ₁ > 0` such that for every `τ ∈ (0, τ₁)` with `𝔱(x) - τ` a
limit time, `f_x` is `ν_{x;s}`-integrable on `ℛ_s` and `f_x ≥ -C` `ν_{x;s}`-a.e. on `ℛ_s`.

*Why true.* By (2.13), `Lem_conv_P_star` and `Prop_NN_variation_bound`, row points converging to
`x` have `𝒩_{x_i,t_i}(τ) ≥ -C` at bounded scales; `Prop_L_infty_HK_bound` gives
`f_{x_i,t_i} ≥ -C` and `Prop_int_ealphaf` gives `∫ e^{-f_{x_i,t_i}/2} dg ≤ C`. Through the
diffeomorphisms `ψ_i` of the smooth convergence on `ℛ*` these pass to `f_x ≥ -C` and
`∫ e^{-f_x/2} dg ≤ C` on `ℛ*_s`, hence (continuity, density) on `ℛ_s`; then
`|f_x| e^{-f_x} ≤ C' e^{-f_x/2}` gives integrability. The bound is uniform in small `τ`
(l.5310–5312). This uses only the smooth convergence on `ℛ*`, not `ℛ ⊆ ℛ*`. -/
def LimitNashKernelFloorStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ →
      ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        IntegrableOn (nashPotential L.flow n x τ hs) (regularSlice L.flow ⟨_, hs⟩)
          (nashMeasure L.flow x τ hτ.le hs) ∧
        ∀ᵐ y ∂(nashMeasure L.flow x τ hτ.le hs).restrict (regularSlice L.flow ⟨_, hs⟩),
          -C ≤ nashPotential L.flow n x τ hs y

/-- **Child 2: local Gaussian asymptotics with concentration** (Bamler III, proof of
`Thm_NN_in_limit` (c), l.5313–5325, with the local concentration of the conjugate heat kernel,
Bamler II). At a regular point `x` of the limit, for every `η > 0` and `δ > 0` there is a scale
`τ ∈ (0, δ)` with `𝔱(x) - τ` a limit time and a measurable `A ⊆ ℛ_s` with
`ν_{x;s}(ℛ_s ∖ A) ≤ η` and `∫_A f_x dν_{x;s} ≥ n/2 - η`.

*Why true.* Take `A = ℛ_s ∩ B(x(s), L√τ)`, `x(s)` the point of the backward worldline of `x` in
a regular chart (Bamler II, Theorem 9.12; `ℛ` is open). The `H_n`-concentration of the limit
and the local concentration of `ν_{x;·}` at the regular point `x` give
`ν_{x;s}(B(x(s), L√τ)ᶜ) ≤ C/L²`, so `L` large makes the mass outside `A` at most `η`. Rescaling
the smooth chart by `τ^{-1/2}` gives smooth convergence to flat `ℝⁿ × ℝ_-`; the rescaled kernels
converge to a backward heat solution `v` with `v ≤ C/|t|`, mass `1` and variance `≤ H_n|t|`,
hence the Gaussian (l.5319–5325). For the Gaussian, `∫_{B_L} f dν → n/2` as `L → ∞`; with the
floor of child 1 and local smooth convergence, `∫_A f_x dν_{x;s} ≥ n/2 - η` for small `τ`. -/
def LimitNashLocalGaussianStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
      ∃ τ : ℝ, ∃ hτ : 0 < τ, τ < δ ∧ ∃ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        ∃ A : Set (L.flow.Slice ⟨_, hs⟩), A ⊆ regularSlice L.flow ⟨_, hs⟩ ∧ MeasurableSet A ∧
          (nashMeasure L.flow x τ hτ.le hs).real (regularSlice L.flow ⟨_, hs⟩ \ A) ≤ η ∧
          (n : ℝ) / 2 - η ≤ ∫ y in A, nashPotential L.flow n x τ hs y
            ∂nashMeasure L.flow x τ hτ.le hs

/-- **The small-scale Nash entropy at a regular limit point over its two children.** Choose
`η = ε / (1 + C⁺)`; split the integral over `ℛ_s` at `A`; the tail is at least `-C⁺ η`. -/
theorem limitNashSmallScaleRegular_of_children {n : ℕ} [NeZero n]
    (hfloor : LimitNashKernelFloorStatement n) (hloc : LimitNashLocalGaussianStatement n) :
    LimitNashSmallScaleRegularStatement n := by
  intro Y₀ τ₀ Tinf L x hx ε hε δ hδ
  obtain ⟨C, τ₁, hτ₁, hC⟩ := hfloor L x hx
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  let η : ℝ := ε / (1 + C')
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨τ, hτ, hτδ, hs, A, hAR, hAm, hmass, hint⟩ :=
    hloc L x hx η hη (min δ τ₁) (lt_min hδ hτ₁)
  obtain ⟨hI, hae⟩ := hC τ hτ (hτδ.trans_le (min_le_right _ _)) hs
  refine ⟨τ, hτ, hτδ.trans_le (min_le_left _ _), ?_⟩
  change -ε ≤ limitPointedNash L.flow n x τ
  rw [limitPointedNash_eq_setIntegral L.flow n x hτ hs]
  have hsplit := integral_inter_add_sdiff hAm hI
  rw [inter_eq_right.2 hAR] at hsplit
  have hae' : ∀ᵐ y ∂(nashMeasure L.flow x τ hτ.le hs).restrict
      (regularSlice L.flow ⟨_, hs⟩ \ A), -C' ≤ nashPotential L.flow n x τ hs y :=
    ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
      (hae.mono fun y hy => le_trans (neg_le_neg (le_max_left _ _)) hy)
  have htail : -C' * (nashMeasure L.flow x τ hτ.le hs).real
      (regularSlice L.flow ⟨_, hs⟩ \ A) ≤
      ∫ y in regularSlice L.flow ⟨_, hs⟩ \ A, nashPotential L.flow n x τ hs y
        ∂nashMeasure L.flow x τ hτ.le hs := by
    calc -C' * (nashMeasure L.flow x τ hτ.le hs).real (regularSlice L.flow ⟨_, hs⟩ \ A)
        = ∫ _ in regularSlice L.flow ⟨_, hs⟩ \ A, -C' ∂nashMeasure L.flow x τ hτ.le hs := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const _) (hI.mono_set sdiff_subset) hae'
  have hCη : -C' * η ≤ -C' * (nashMeasure L.flow x τ hτ.le hs).real
      (regularSlice L.flow ⟨_, hs⟩ \ A) := by
    nlinarith
  have hηε : η * (1 + C') = ε := div_mul_cancel₀ _ (by linarith)
  linarith

end RicciFlow.Bamler.Structure
