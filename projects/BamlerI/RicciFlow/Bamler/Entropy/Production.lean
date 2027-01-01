/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashInformation
import RicciFlow.Bamler.Entropy.NashComparison
import RicciFlow.Analysis.Heat.Evolving.BoundedProduction
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothDuality

/-! # The actual recent Nash entropy production

The source is minus the canonical Nash heat defect, with the original reference
time retained. Its bounds and regularity follow from the actual Fisher trace.
The exact Duhamel identity uses no sign assumption on the entropy. A sign at
the initial cut supplies the terminal budget in the quantitative estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual source `-Box N_s`, with the original reference time `s`. -/
def nashEntropyProduction (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : ℝ := -pointedNashHeatDefect g K s t x

/-- The actual heat evolution of the production between the cut and target
times. The terminal source value is immaterial to this time integral. -/
def recentNashProduction (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s σ t : ℝ) (x : M) : ℝ :=
  ∫ r in σ..t, kernelEvolution g K r (nashEntropyProduction g K s r) t x

/-- The signed canonical heat defect is precisely the heat operator of `-N`. -/
theorem nashEntropyProduction_eq_heatOperator_neg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) :
    nashEntropyProduction g K s t x =
      deriv (fun r => -pointedNashEntropy g K s r x) t -
        laplacian (LeviCivita (g t)) (g t) (fun y => -pointedNashEntropy g K s t y) x := by
  have hs := pointedNashEntropy_contMDiff hK has hst htb.le
  have hl := laplacian_const_smul (LeviCivita (g t)) (g t) (-1 : ℝ)
    (hs.mdifferentiable (by simp))
    ((gradientFun_smooth (g t) hs).mdifferentiable (by simp) x)
  simp only [Pi.smul_def, smul_eq_mul, neg_one_mul] at hl
  have hd : deriv (fun r => -pointedNashEntropy g K s r x) t =
      -deriv (fun r => pointedNashEntropy g K s r x) t := deriv.neg
  rw [hl, hd]
  unfold nashEntropyProduction pointedNashHeatDefect
  ring

/-- The canonical production is jointly smooth on the open positive-gap slab. -/
theorem nashEntropyProduction_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => nashEntropyProduction g K s p.1 p.2) (Ioo s b ×ˢ univ) := by
  have hd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => (Module.finrank ℝ E : ℝ) / (2 * (p.1 - s)))
      (Ioo s b ×ˢ univ) :=
    contMDiffOn_const.div₀ (contMDiffOn_const.mul (contMDiffOn_fst.sub_const s))
      (fun p hp => (mul_pos (by norm_num) (sub_pos.mpr hp.1.1)).ne')
  apply (hd.sub (kernelFisherEnergy_contMDiffOn hK hg has)).congr
  intro p hp
  rw [nashEntropyProduction, pointedNashHeatDefect_eq_fisherEnergy hK has hp.1.1 hp.1.2]
  ring

/-- The actual source lies in the dimensional interval on every interior
time slice beyond a positive cut, for a super Ricci flow. -/
theorem nashEntropyProduction_mem_Icc
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s σ r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsσ : s < σ) (hσr : σ ≤ r) (hrb : r < b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    nashEntropyProduction g K s r x ∈ Icc 0 ((Module.finrank ℝ E : ℝ) / (2 * (σ - s))) := by
  have hsr := hsσ.trans_le hσr
  have hn := pointedNashEntropy_heatOperator_nonpos hK has hsr hrb hg hSR x
  have hl := pointedNashEntropy_heatOperator_lower_bound hK has hsr hrb x
  rw [neg_div] at hl
  have hdiv : (Module.finrank ℝ E : ℝ) / (2 * (r - s)) ≤
      (Module.finrank ℝ E : ℝ) / (2 * (σ - s)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold nashEntropyProduction pointedNashHeatDefect
  constructor <;> linarith

/-- The actual production has the Duhamel identity through the final time.
This identity does not assume the sign of the entropy at the cut. -/
theorem recentNashProduction_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s σ t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsσ : s < σ) (hσt : σ < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    recentNashProduction g K s σ t x =
      (∫ y, pointedNashEntropy g K s σ y ∂conjugateKernelMeasure g K t x σ) -
        pointedNashEntropy g K s t x := by
  have hsub : Ioo σ t ×ˢ (univ : Set M) ⊆ Ioo s b ×ˢ univ :=
    fun p hp => ⟨⟨hsσ.trans hp.1.1, hp.1.2.trans_le htb⟩, hp.2⟩
  have hq := (nashEntropyProduction_contMDiffOn hK hg has).continuousOn.mono hsub
  have hqb (r : ℝ) (hr : r ∈ Ioo σ t) (y : M) :
      |nashEntropyProduction g K s r y| ≤
        (Module.finrank ℝ E : ℝ) / (2 * (σ - s)) := by
    have hh := nashEntropyProduction_mem_Icc hK hg has hsσ hr.1.le
      (hr.2.trans_le htb) (fun q hqr => hSR q ⟨hqr.1, hqr.2.trans hr.2⟩) y
    simpa only [abs_of_nonneg hh.1] using hh.2
  have hc := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsσ.trans hσt)) htb x
    (J := Ioo σ t) (fun r hr => ⟨has.trans (hsσ.le.trans hr.1.le), hr.2.le⟩)
    (nashEntropyProduction g K s) hq
  have hqi : IntervalIntegrable (fun r => ∫ y, nashEntropyProduction g K s r y
      ∂conjugateKernelMeasure g K t x r) volume σ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hσt.le]
    apply (integrable_const ((Module.finrank ℝ E : ℝ) / (2 * (σ - s)))).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with r hr
    let := hK.isProbabilityMeasure_conjugate (has.trans (hsσ.le.trans hr.1.le))
      hr.2.le htb x
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := conjugateKernelMeasure g K t x r)
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hqb r hr y))
  have hi : IntervalIntegrable (fun r => ∫ y, pointedNashHeatDefect g K s r y
      ∂conjugateKernelMeasure g K t x r) volume σ t := by
    convert hqi.neg using 1
    funext r
    simp only [Pi.neg_apply, nashEntropyProduction, integral_neg, neg_neg]
  have hd := hK.conjugate_smooth_terminal_expectation hg (has.trans hsσ.le) hσt htb
    (u := fun r y => pointedNashEntropy g K s r y)
    ((pointedNashEntropy_contMDiffOn hK has).mono hsub)
    ((pointedNashEntropy_continuousOn hK has).mono
      (fun p hp => ⟨⟨hsσ.trans_le hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)) x hi
  have he : recentNashProduction g K s σ t x =
      -(∫ r in σ..t, ∫ y, pointedNashHeatDefect g K s r y
        ∂conjugateKernelMeasure g K t x r) := by
    unfold recentNashProduction
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    have hr' : r ∈ Icc σ t := uIcc_of_le hσt.le ▸ hr
    rw [hK.kernelEvolution_eq_integral (has.trans (hsσ.le.trans hr'.1)) hr'.2 htb]
    simp only [nashEntropyProduction, integral_neg]
  rw [he]
  change pointedNashEntropy g K s t x - _ =
    ∫ r in σ..t, ∫ y, pointedNashHeatDefect g K s r y
      ∂conjugateKernelMeasure g K t x r at hd
  linarith

/-- Exact decomposition of the actual negative Nash entropy into its early
homogeneous evolution and its recent production, including the terminal time. -/
theorem neg_pointedNashEntropy_eq_heat_add_recent
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s σ t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsσ : s < σ) (hσt : σ < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    -pointedNashEntropy g K s t x =
      kernelEvolution g K σ (fun y => -pointedNashEntropy g K s σ y) t x +
        recentNashProduction g K s σ t x := by
  rw [recentNashProduction_eq hK hg has hsσ hσt htb hSR,
    hK.kernelEvolution_eq_integral (has.trans hsσ.le) hσt.le htb, integral_neg]
  ring

end RicciFlow.Bamler.Entropy
