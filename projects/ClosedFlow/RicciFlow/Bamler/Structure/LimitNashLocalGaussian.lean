/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashSmallScale
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer
import RicciFlow.MeasureTheory.MetricVariance.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Triangle
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Local Gaussian asymptotics at a regular limit point, over one analytic child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5313–5325. `limitNashLocalGaussian_of_child` proves `LimitNashLocalGaussianStatement n`
(`LimitNashSmallScale.lean`) over one child, `LimitNashCenterBallGaussianStatement n`.

The set `A` is the ball `B(z, √(Λτ))` about an `H_n`-center `z` of `x` at time `s = 𝔱(x) - τ`
(Bamler II, Definition 3.24; `exists_isHCenter`). Two parts are proved here outright:

* **local concentration** (`nashMeasure_real_compl_ball_le`): by Chebyshev, the mass of
  `ν_{x;s}` outside `B(z, √(Λτ))` is at most `H_n / Λ` (the "local concentration property",
  l.5315–5316, from `H_n`-concentration only);
* **the ball lies in the regular part** (`ball_subset_regularSlice_of_isHCenter`): for small
  `τ` every point of `B(z, √(Λτ))` lies in the parabolic ball `P*(x; c√τ)`, by the
  `W₁`-monotonicity of the kernels and `W₁(δ_y, ν_{x;s}) ≤ d(y, z) + √(Hτ)`; since `ℛ` is open
  in the natural topology (Bamler II, Theorem 9.12), these parabolic balls lie in `ℛ`.

The child is the purely analytic statement that the entropy integral over the centre ball
tends to `n/2` (the blow-up and Liouville step, l.5317–5325).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Pieces

variable {I : Set ℝ}

/-- **Local concentration at an `H`-centre** (Chebyshev). If `z` is an `H`-centre of `x` at time
`𝔱(x) - τ` and `Λ ≥ H / η`, then `ν_{x;𝔱(x)-τ}` gives mass at most `η` to the complement of
`B(z, √(Λτ))`. -/
theorem nashMeasure_real_compl_ball_le (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : 0 < H)
    (x : F.SpaceTime) {τ : ℝ} (hτ : 0 < τ) (hs : (x.time : ℝ) - τ ∈ I)
    (z : F.Slice ⟨_, hs⟩)
    (hz : F.IsHCenter H ⟨_, hs⟩ x.time (sub_le_self _ hτ.le) x.point z)
    {η Λ : ℝ} (hη : 0 < η) (hΛ : (H : ℝ) / η ≤ Λ) :
    (nashMeasure F x τ hτ.le hs).real (Metric.ball z (Real.sqrt (Λ * τ)))ᶜ ≤ η := by
  have hHr : (0 : ℝ) < H := hH
  have hΛpos : 0 < Λ := lt_of_lt_of_le (div_pos hHr hη) hΛ
  have hC : 0 < (H : ℝ) * τ := mul_pos hHr hτ
  have hA : 0 < Λ / H := div_pos hΛpos hHr
  have hv : MeasureTheory.metricVariance (Measure.dirac z) (nashMeasure F x τ hτ.le hs) ≤
      ENNReal.ofReal ((H : ℝ) * τ) := by
    have h := hz
    unfold IsHCenter at h
    simp only [sub_sub_cancel] at h
    exact h
  have hball := one_sub_inv_le_measure_ball_of_metricVariance_le _ z hC hA hv
  have hrad : Real.sqrt (Λ / H * (H * τ)) = Real.sqrt (Λ * τ) := by
    congr 1
    field_simp
  rw [hrad] at hball
  have hcompl : (nashMeasure F x τ hτ.le hs) (Metric.ball z (Real.sqrt (Λ * τ)))ᶜ ≤
      (ENNReal.ofReal (Λ / H))⁻¹ := by
    rw [prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet]
    exact tsub_le_iff_tsub_le.1 hball
  have hinv : (ENNReal.ofReal (Λ / H))⁻¹ ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_inv_of_pos hA]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_div, div_le_iff₀ hΛpos]
    rw [div_le_iff₀ hη] at hΛ
    linarith
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hη.le (hcompl.trans hinv)

/-- The transport distance from a point mass to a backward kernel is at most the distance to an
`H`-centre plus `√(H (t - s))`. -/
theorem wassersteinOnePrimal_dirac_kernel_le_of_isHCenter (F : MetricFlow.{u} I) {H : ℝ≥0}
    (s t : I) (hst : s ≤ t) (x : F.Slice t) (z y : F.Slice s)
    (hz : F.IsHCenter H s t hst x z) :
    ProbabilityMeasure.wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
      (F.kernelProbability s t hst x) ≤
      edist y z + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  rw [ProbabilityMeasure.wassersteinOnePrimal_dirac]
  calc ∫⁻ w, edist y w ∂(F.kernelProbability s t hst x : Measure (F.Slice s))
      = metricMeanDistance (Measure.dirac y) (F.kernel s t hst x) := by
        rw [metricMeanDistance, lintegral_dirac]
        rfl
    _ ≤ MeasureTheory.metricVariance (Measure.dirac y) (F.kernel s t hst x) ^ (1 / (2 : ℝ)) :=
        metricMeanDistance_le_sqrt_metricVariance _ _
    _ ≤ MeasureTheory.metricVariance (Measure.dirac y) (Measure.dirac z) ^ (1 / (2 : ℝ)) +
          MeasureTheory.metricVariance (Measure.dirac z) (F.kernel s t hst x) ^ (1 / (2 : ℝ)) :=
        metricVariance_rpow_half_triangle _ _ _
    _ ≤ _ := by
        rw [metricVariance_dirac_dirac_rpow_half]
        gcongr
        exact hz

/-- **Centre balls at small scales lie in the regular part.** Let `I` be a left-open interval
and `x ∈ ℛ`. For every `Λ ≥ 0` there is `τ₁ > 0` such that for `τ ∈ (0, τ₁)` and every
`H`-centre `z` of `x` at time `𝔱(x) - τ`, the ball `B(z, √(Λτ))` lies in `ℛ_{𝔱(x)-τ}`. -/
theorem ball_subset_regularSlice_of_isHCenter (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (x : F.SpaceTime) (hx : x ∈ F.regularPart)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ → ∀ hs : (x.time : ℝ) - τ ∈ I,
      ∀ z : F.Slice ⟨_, hs⟩, F.IsHCenter H ⟨_, hs⟩ x.time (sub_le_self _ hτ.le) x.point z →
        Metric.ball z (Real.sqrt (Λ * τ)) ⊆ regularSlice F ⟨_, hs⟩ := by
  obtain ⟨r₀, hr₀, hR⟩ := (F.isOpen_natural_iff _).1 F.isOpen_regularPart x hx
  obtain ⟨s₀, hs₀, hs₀t⟩ := hIl _ x.time.2
  set c : ℝ := Real.sqrt Λ + Real.sqrt H + 1 with hcdef
  have hc1 : 1 ≤ c := by
    have := Real.sqrt_nonneg Λ
    have := Real.sqrt_nonneg (H : ℝ)
    linarith
  have hc0 : 0 < c := by linarith
  have hr₀' : (0 : ℝ) < r₀ := hr₀
  have hgap : 0 < (x.time : ℝ) - s₀ := sub_pos.2 hs₀t
  refine ⟨min (((r₀ : ℝ) / c) ^ 2) (((x.time : ℝ) - s₀) / c ^ 2),
    lt_min (pow_pos (div_pos hr₀' hc0) 2) (div_pos hgap (pow_pos hc0 2)), ?_⟩
  intro τ hτ hτ₁ hs z hz y hy
  have hτa : τ < ((r₀ : ℝ) / c) ^ 2 := hτ₁.trans_le (min_le_left _ _)
  have hτb : τ < ((x.time : ℝ) - s₀) / c ^ 2 := hτ₁.trans_le (min_le_right _ _)
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  let r : ℝ≥0 := ⟨c * Real.sqrt τ, (mul_pos hc0 hsq).le⟩
  have hrr : (r : ℝ) = c * Real.sqrt τ := rfl
  have hr : 0 < r := by
    change (0 : ℝ) < r
    rw [hrr]
    exact mul_pos hc0 hsq
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = c ^ 2 * τ := by
    rw [NNReal.coe_pow, hrr, mul_pow, Real.sq_sqrt hτ.le]
  have hrle : r ≤ r₀ := by
    change (r : ℝ) ≤ r₀
    rw [hrr]
    have h1 : Real.sqrt τ < (r₀ : ℝ) / c := by
      rw [show (r₀ : ℝ) / c = Real.sqrt (((r₀ : ℝ) / c) ^ 2) from
        (Real.sqrt_sq (div_pos hr₀' hc0).le).symm]
      exact Real.sqrt_lt_sqrt hτ.le hτa
    rw [lt_div_iff₀ hc0] at h1
    linarith
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
  have hτr : τ ≤ c ^ 2 * τ := le_mul_of_one_le_left hτ.le hc2
  have hcτ : c ^ 2 * τ < (x.time : ℝ) - s₀ := by
    rw [lt_div_iff₀ (pow_pos hc0 2)] at hτb
    linarith
  have hb : (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ I := by
    rw [hr2]
    exact hI.out hs₀ x.time.2 ⟨by linarith, by nlinarith⟩
  have hbs : (⟨(x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩ : I) ≤ ⟨_, hs⟩ := by
    change (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ (x.time : ℝ) - τ
    rw [hr2]
    linarith
  refine hR r hr hrle hb ⟨hbs, ?_, ?_⟩
  · change (x.time : ℝ) - τ ≤ (x.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ)
    rw [hr2]
    nlinarith
  · have hW := F.wassersteinOnePrimal_kernel_le_dirac_intermediate
      ⟨_, hb⟩ ⟨_, hs⟩ x.time hbs (sub_le_self _ hτ.le) y x.point
    have hz' := wassersteinOnePrimal_dirac_kernel_le_of_isHCenter F ⟨_, hs⟩ x.time
      (sub_le_self _ hτ.le) x.point z y hz
    rw [ProbabilityMeasure.wassersteinOnePrimal_comm]
    refine (hW.trans hz').trans_lt ?_
    have hyz : edist y z < ENNReal.ofReal (Real.sqrt (Λ * τ)) := edist_lt_ofReal.2 hy
    have hH : ENNReal.ofReal ((H : ℝ) * ((x.time : ℝ) - ((⟨_, hs⟩ : I) : ℝ))) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal (Real.sqrt ((H : ℝ) * τ)) := by
      have hst : (x.time : ℝ) - ((⟨_, hs⟩ : I) : ℝ) = τ := sub_sub_cancel _ _
      rw [hst, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg H.coe_nonneg hτ.le) (by norm_num),
        Real.sqrt_eq_rpow]
    rw [hH]
    calc edist y z + ENNReal.ofReal (Real.sqrt ((H : ℝ) * τ))
        < ENNReal.ofReal (Real.sqrt (Λ * τ)) + ENNReal.ofReal (Real.sqrt ((H : ℝ) * τ)) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hyz
      _ = ENNReal.ofReal (Real.sqrt (Λ * τ) + Real.sqrt ((H : ℝ) * τ)) :=
          (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (r : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.sqrt_mul hΛ, Real.sqrt_mul H.coe_nonneg, hrr, hcdef]
          nlinarith
      _ = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

end Pieces

/-- **Child: the entropy integral over a centre ball** (Bamler III, proof of `Thm_NN_in_limit`
(c), l.5317–5325). At a regular point `x` of the limit, for every `η > 0` there is `Λ₀` such
that for every `Λ ≥ Λ₀`, at all small scales `τ` and for every `H_n`-centre `z` of `x` at time
`s = 𝔱(x) - τ`, `∫_{B(z, √(Λτ))} f_x dν_{x;s} ≥ n/2 - η`.

*Why true.* `x` has a backward parabolic neighbourhood isometric to a smooth `n`-dimensional
Ricci flow (Bamler II, Theorem 9.12; `ℛ` is open). An `H_n`-centre is within `C√τ` of the
worldline point `x(s)`, and for small `τ` the ball lies in that neighbourhood (see
`ball_subset_regularSlice_of_isHCenter`). Rescaling by `τ^{-1/2}`, the flow converges smoothly
to flat `ℝⁿ × ℝ_-` and the rescaled kernels converge locally smoothly to a backward heat solution
`v` with `v ≤ C/|t|`, mass `≤ 1` and variance `≤ H_n |t|`, hence the Gaussian (l.5319–5325).
The rescaled centres stay bounded, the rescaled balls converge to `B(c, √Λ)`, and for the
Gaussian `∫_{B(c,√Λ)} (|y|²/4) dΓ → n/2` uniformly in bounded `c` as `Λ → ∞`. Smooth convergence
on the compact ball gives the bound for small `τ`. -/
def LimitNashCenterBallGaussianStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ η : ℝ, 0 < η → ∃ Λ₀ : ℝ, ∀ Λ : ℝ, Λ₀ ≤ Λ → ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ → ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        ∀ z : L.flow.Slice ⟨_, hs⟩,
          L.flow.IsHCenter (bamlerHn n) ⟨_, hs⟩ x.time (sub_le_self _ hτ.le) x.point z →
          (n : ℝ) / 2 - η ≤ ∫ y in Metric.ball z (Real.sqrt (Λ * τ)),
            nashPotential L.flow n x τ hs y ∂nashMeasure L.flow x τ hτ.le hs

/-- **Local Gaussian asymptotics with concentration, over the centre-ball child.** Take
`Λ = max Λ₀ (H_n / η)`, a small scale `τ`, an `H_n`-centre `z` and `A = B(z, √(Λτ))`. -/
theorem limitNashLocalGaussian_of_child {n : ℕ} [NeZero n]
    (hball : LimitNashCenterBallGaussianStatement n) : LimitNashLocalGaussianStatement n := by
  intro Y₀ τ₀ Tinf L x hx η hη δ hδ
  have hIl : ∀ t ∈ L.limit.times, ∃ s ∈ L.limit.times, s < t := by
    rw [L.times_eq]
    exact limitTimes_leftOpen Tinf
  have hH : 0 < bamlerHn n := by
    change (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * Real.pi ^ 2 / 2 + 4
    positivity
  obtain ⟨Λ₀, hΛ₀⟩ := hball L x hx η hη
  set Λ : ℝ := max Λ₀ ((bamlerHn n : ℝ) / η) with hΛdef
  have hΛH : (bamlerHn n : ℝ) / η ≤ Λ := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := (div_pos (show (0 : ℝ) < bamlerHn n from hH) hη).le.trans hΛH
  obtain ⟨τ₁, hτ₁, hint⟩ := hΛ₀ Λ (le_max_left _ _)
  obtain ⟨τ₂, hτ₂, hsub⟩ := ball_subset_regularSlice_of_isHCenter L.flow L.ordConnected hIl
    (H := bamlerHn n) x hx hΛ0
  obtain ⟨s₀, hs₀, hs₀t⟩ := hIl _ x.time.2
  set τ : ℝ := min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) / 2 with hτdef
  have hm : 0 < min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) :=
    lt_min (lt_min hδ hτ₁) (lt_min hτ₂ (sub_pos.2 hs₀t))
  have hτ : 0 < τ := half_pos hm
  have hτlt : τ < min (min δ τ₁) (min τ₂ ((x.time : ℝ) - s₀)) := half_lt_self hm
  have hτδ : τ < δ := hτlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ1 : τ < τ₁ := hτlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτ2 : τ < τ₂ := hτlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ < (x.time : ℝ) - s₀ := hτlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs : (x.time : ℝ) - τ ∈ L.limit.times :=
    L.ordConnected.out hs₀ x.time.2 ⟨by linarith, by linarith⟩
  obtain ⟨z, hz⟩ := L.flow.exists_isHCenter L.hConcentrated ⟨_, hs⟩ x.time
    (sub_le_self _ hτ.le) x.point
  refine ⟨τ, hτ, hτδ, hs, Metric.ball z (Real.sqrt (Λ * τ)), hsub τ hτ hτ2 hs z hz,
    Metric.isOpen_ball.measurableSet, ?_, hint τ hτ hτ1 hs z hz⟩
  refine le_trans (measureReal_mono (sdiff_subset_compl _ _)) ?_
  exact nashMeasure_real_compl_ball_le L.flow hH x hτ hs z hz hη hΛH

end RicciFlow.Bamler.Structure
