/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorChildren
import RicciFlow.Bamler.Structure.Thm1560RowSlabGaussianProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreProof
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Geometry.Metric.WassersteinMoments

/-! # The kernel pole-change distance over one forward transport child

Bamler I (arXiv:2008.07093), Theorem 7.2 (`Thm_HK_pointwise_Gaussian`), Corollary 5.11
(entropy comparison), the `H_n`-variance bound, `W₁`-monotonicity (Lemma 2.7 / Prop. 3.13) and
the curvature-radius transport estimate (Proposition 9.5 / Bamler II Lemma 9.19(a)).

`kernelPoleChangeDistance_of_forwardTransport` proves the frozen
`KernelPoleChangeDistanceStatement` (`CentredBaseKernelFloorChildren.lean`) over one child:

* `KernelPoleForwardTransportStatement`: on a limit row with `r_Rm(p, T - 1/2) ≥ 1`,
  `∫ d_{T-1/2}(p, y) dν_{p, T; T - 1/2}(y) ≤ C` for a universal `C`.

Route of the closure (with `a = T - 1/2 - 2τ₂`, `s₀ = T - 1/2 - τ₂`, `u = T - t`):

1. entropy: `𝒩_{p, T-1/2}(τ₂) ≥ 𝒩_{p, T-1/2}(2τ₂) ≥ -A` (monotonicity in the scale), and the
   comparison `pointedNashEntropy_comparison` at time `s₀` (scalar floor `-n/(2τ₂)` from the
   slice `a`) against the child gives `𝒩_{p, T}(1/2 + τ₂) ≥ -A₁`, hence `𝒩_{p, T}(u) ≥ -A₁`;
2. Gaussian: an `H_n`-centre `z` of `ν_{p, T; t}` and `kernel_gaussian_bounds` (scalar floor
   `R₀/u` at time `t`) give `c ≤ Q exp(-d_t(z, x)²/(9u))`, so `d_t(z, x) ≤ D₁`;
3. transport: `d_{W₁}(δ_x, ν_{p, T-1/2; t}) ≤ d_t(x, z) + √(H_n u) + d_{W₁}(ν_{p,T;t},
   ν_{p,T-1/2;t})`, and two-pole monotonicity bounds the last term by the child.

## Refute verdict for the parent

True and non-vacuous. Every time read lies in `[T - 1/2 - 2τ₂, T]`, which the hypothesis puts in
the carrier; the kernel is read at the gap `u ≥ 1/2 + τ₁ > 0`. The row is connected (the kernel
forces it), so no extended-distance junk arises. Static flat `ℝ⁴`: all three steps hold with the
Euclidean Gaussian.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child: forward transport at a regular earlier pole** (Bamler I Proposition 9.5;
Bamler II Lemma 9.19(a) for the local estimate, `W₁`-monotonicity for the chain).

There is `C` such that on every limit row `Z` (pole `(p, T)`) with `r_Rm(p, T - 1/2) ≥ 1`,
`∫ d_{T - 1/2}(p, y) dν_{p, T; T - 1/2}(y) ≤ C`.

*Why true.* The row window `[T - tolerance⁻¹, T]` contains `[T - 1, T]` (`tolerance < 1`). For
`r ∈ (1/√2, 1)` the radius bound gives `|Rm| ≤ r⁻²` on `B(p, T - 1/2, r) × [T - 1/2, T]`.
Distance distortion inside this region (`|Ric| ≤ 3 r⁻²`, the path-staying argument of
`curvDerivNorm_zero_le_on_enlarged_ball_of_curvatureRadius`) gives `ρ = ρ(n) > 0` with
`B(p, s, ρ) ⊆ B(p, T - 1/2, r)` for all `s ∈ [T - 1/2, T]`, hence `r_Rm(p, s) ≥ ρ` backward.
Lemma 9.19(a) gives `d_{W₁}(δ_p, ν_{p, s; s - ρ²}) ≤ C ρ`, and for `s_k = T - k ρ²`
`d_{W₁}(δ_p, ν_{p, T; s_{k+1}}) ≤ d_{W₁}(δ_p, ν_{p, T; s_k}) + C ρ` by two-pole monotonicity and
the triangle inequality; after `⌈1/(2ρ²)⌉` steps the bound is `C(n)`.

*Refute notes.* Times `T - 1/2 ∈ (T - tolerance⁻¹, T)` lie in the open row slab. The pole kernel
is read at `T` itself, the row's top. Static flat `ℝ⁴`: `ν` is the Gaussian of variance `1/2`
about `p`, with first moment `≤ √(2 · 4 · 1/2) = 2`. -/
def KernelPoleForwardTransportStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∃ C : ℝ, ∀ (Y : ℝ) (Z : LimitRow.{u} E Y),
    ENNReal.ofReal 1 ≤ curvatureRadius Z.S Z.p (Z.T - 1 / 2) →
    ∫⁻ y, riemannianEDistOf (Z.S.base.metric (Z.T - 1 / 2)) Z.p y
        ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T - 1 / 2) ≤ ENNReal.ofReal C

/-! ## Helpers -/

/-- The Dirac transport distance on a row is the extended first moment. -/
private theorem riemannianWassersteinOne_dirac_eq_lintegral' {Y : ℝ} (Z : LimitRow.{u} E Y)
    [PreconnectedSpace Z.M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) Z.M) (O : Z.M)
    (μ : ProbabilityMeasure Z.M) :
    riemannianWassersteinOne g (Measure.dirac O).toProbabilityMeasure μ =
      ∫⁻ y, riemannianEDistOf g O y ∂(μ : Measure Z.M) := by
  let : PseudoMetricSpace Z.M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_dirac O μ

/-- `c ≤ Q e^{-X}` forces `X ≤ Q / c`. -/
private theorem le_div_of_le_mul_exp_neg {c Q X : ℝ} (hc : 0 < c)
    (h : c ≤ Q * Real.exp (-X)) : X ≤ Q / c := by
  have h1 : X + 1 ≤ Real.exp X := Real.add_one_le_exp X
  have he : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
  have h2 : c * Real.exp X ≤ Q :=
    calc c * Real.exp X ≤ Q * Real.exp (-X) * Real.exp X :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos X).le
      _ = Q := by rw [mul_assoc, he, mul_one]
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

/-! ## The closure -/

/-- **`KernelPoleChangeDistanceStatement` over the forward transport child.** -/
theorem kernelPoleChangeDistance_of_forwardTransport
    (hA : KernelPoleForwardTransportStatement.{u} E) :
    KernelPoleChangeDistanceStatement.{u} E := by
  intro hdim Y A c τ₁ τ₂ hc hτ₁ hτ₁₂
  obtain ⟨C₀, hC₀⟩ := hA hdim
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; norm_num
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ₁₂
  set C₁ : ℝ := max C₀ 0 with hC₁
  set A₁ : ℝ := A + Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * τ₂) -
      -(Module.finrank ℝ E : ℝ) / (2 * τ₂)) * C₁ +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((1 / 2 + τ₂) / τ₂) with hA₁
  set R₀ : ℝ := -((Module.finrank ℝ E : ℝ) * (1 / 2 + τ₂)) / (2 * τ₂) with hR₀
  set G : ℝ := gaussianKernelBound (Module.finrank ℝ E) R₀ 1 with hG
  set P : ℝ := (1 / 2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2)) with hP
  set Q : ℝ := G * P * Real.exp A₁ with hQ
  have hG0 : 0 < G := gaussianKernelBound_pos hn R₀ 1
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hQ0 : 0 < Q := by positivity
  set D₁ : ℝ := Real.sqrt (Q / c * (9 * (1 / 2 + τ₂))) with hD₁
  have hHn := Hn_pos (Module.finrank ℝ E)
  refine ⟨D₁ + Real.sqrt (Hn (Module.finrank ℝ E) * (1 / 2 + τ₂)) + C₁, ?_⟩
  intro Z t x hcar hgap hrad hent hK0
  obtain ⟨ht1, ht2⟩ := hgap
  -- the slab `[a, T]` and its kernel
  have hab : Z.T - 1 / 2 - 2 * τ₂ < Z.T := by linarith
  have hK : IsEvolvingHeatKernel Z.S.base.metric (Z.T - 1 / 2 - 2 * τ₂) Z.T Z.K :=
    Z.kernel _ _ hab hcar
  have hg : MetricFamilyLocallySmoothOn Z.S.base.metric (Z.T - 1 / 2 - 2 * τ₂) Z.T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension hcar
  have hflow : Ioo (Z.T - 1 / 2 - 2 * τ₂) Z.T ⊆ Z.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Z.regular
  have hS := Z.isSolutionOn
  have : PreconnectedSpace Z.M := hK.preconnectedSpace hab
  have : ConnectedSpace Z.M := { toNonempty := ⟨Z.p⟩ }
  have hSR : ∀ q ∈ Ioo (Z.T - 1 / 2 - 2 * τ₂) Z.T, ∀ (y : Z.M)
      (v : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (Z.S.base.metric q) y v v ≤
        deriv (fun q' => (Z.S.base.metric q').inner y v v) q := by
    intro q hq y v
    have hh := (metricDerivAt Z.S hS ⟨q, hflow hq⟩ y v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hat : Z.T - 1 / 2 - 2 * τ₂ ≤ t := by linarith
  have htT : t < Z.T := by linarith
  have hth : t ≤ Z.T - 1 / 2 := by linarith
  have hah : Z.T - 1 / 2 - 2 * τ₂ ≤ Z.T - 1 / 2 := by linarith
  have hhT : Z.T - 1 / 2 ≤ Z.T := by linarith
  -- the child, as a real transport bound
  have hdir : conjugateKernelProbability Z.S.base.metric Z.K hK hah le_rfl hhT Z.p =
      (Measure.dirac Z.p).toProbabilityMeasure :=
    Subtype.ext (conjugateKernelMeasure_self _ _ _ _)
  have hW : (riemannianWassersteinOne (Z.S.base.metric (Z.T - 1 / 2))
      (Measure.dirac Z.p).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K hK hah hhT le_rfl Z.p)).toReal ≤ C₁ := by
    rw [riemannianWassersteinOne_dirac_eq_lintegral']
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      ((hC₀ Y Z hrad).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  -- entropy at the earlier pole, at scale `τ₂`
  have hNmid : -A ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 / 2 - τ₂) (Z.T - 1 / 2)
      Z.p := by
    have hm := pointedNashEntropy_antitoneOn_scale Z.S hS hK hg hhT
      (fun r hr => hflow ⟨hr.1, by linarith [hr.2]⟩)
      (fun r hr => hcar ⟨hr.1, by linarith [hr.2]⟩) hn Z.p
    have h := hm (show τ₂ ∈ Ioc 0 (Z.T - 1 / 2 - (Z.T - 1 / 2 - 2 * τ₂)) from
        ⟨hτ₂, by linarith⟩)
      (show 2 * τ₂ ∈ Ioc 0 (Z.T - 1 / 2 - (Z.T - 1 / 2 - 2 * τ₂)) from
        ⟨by linarith, by linarith⟩) (by linarith)
    exact hent.trans h
  -- entropy comparison to the later pole
  have hR₀' : ∀ y, -(Module.finrank ℝ E : ℝ) / (2 * τ₂) ≤
      metricScalarAt (Z.S.family.metric (Z.T - 1 / 2 - τ₂)) y := by
    intro y
    have h := scalar_lower_bound_from_earlier_slice Z.S hS
      (show Z.T - 1 / 2 - 2 * τ₂ < Z.T - 1 / 2 - τ₂ by linarith)
      (fun r hr => hcar ⟨hr.1, by linarith [hr.2]⟩)
      (fun r hr => hflow ⟨hr.1, by linarith [hr.2]⟩) y
    have e : Z.T - 1 / 2 - τ₂ - (Z.T - 1 / 2 - 2 * τ₂) = τ₂ := by ring
    rw [e] at h
    exact h.le
  have hcmp := pointedNashEntropy_comparison Z.S hS hK hg hflow hcar
    (show Z.T - 1 / 2 - 2 * τ₂ ≤ Z.T - 1 / 2 - τ₂ by linarith)
    (show Z.T - 1 / 2 - τ₂ < Z.T - 1 / 2 by linarith) le_rfl hhT hhT le_rfl hn
    (-(Module.finrank ℝ E : ℝ) / (2 * τ₂)) hR₀' Z.p Z.p
  have hcmp' : pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 / 2 - τ₂) (Z.T - 1 / 2) Z.p -
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 / 2 - τ₂) Z.T Z.p ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (Z.T - 1 / 2 - (Z.T - 1 / 2 - τ₂))) -
        -(Module.finrank ℝ E : ℝ) / (2 * τ₂)) *
        (riemannianWassersteinOne (Z.S.base.metric (Z.T - 1 / 2))
          (Measure.dirac Z.p).toProbabilityMeasure
          (conjugateKernelProbability Z.S.base.metric Z.K hK hah hhT le_rfl Z.p)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 *
        Real.log ((Z.T - (Z.T - 1 / 2 - τ₂)) / (Z.T - 1 / 2 - (Z.T - 1 / 2 - τ₂))) := by
    rw [← hdir]
    exact hcmp
  have e1 : Z.T - 1 / 2 - (Z.T - 1 / 2 - τ₂) = τ₂ := by ring
  have e2 : Z.T - (Z.T - 1 / 2 - τ₂) = 1 / 2 + τ₂ := by ring
  rw [e1, e2] at hcmp'
  have hNT : -A₁ ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 / 2 - τ₂) Z.T Z.p := by
    have hsq := Real.sqrt_nonneg ((Module.finrank ℝ E : ℝ) / (2 * τ₂) -
      -(Module.finrank ℝ E : ℝ) / (2 * τ₂))
    have hm := mul_le_mul_of_nonneg_left hW hsq
    rw [hA₁]
    linarith
  have hNt : -A₁ ≤ pointedNashEntropy Z.S.base.metric Z.K t Z.T Z.p := by
    have hm := pointedNashEntropy_antitoneOn_scale Z.S hS hK hg le_rfl hflow hcar hn Z.p
    have h := hm (show Z.T - t ∈ Ioc 0 (Z.T - (Z.T - 1 / 2 - 2 * τ₂)) from
        ⟨by linarith, by linarith⟩)
      (show Z.T - (Z.T - 1 / 2 - τ₂) ∈ Ioc 0 (Z.T - (Z.T - 1 / 2 - 2 * τ₂)) from
        ⟨by linarith, by linarith⟩) (by linarith)
    simp only [sub_sub_cancel] at h
    exact hNT.trans h
  -- the Gaussian bound about an `H_n`-centre of `ν_{p, T; t}`
  have hu0 : 0 < Z.T - t := by linarith
  have hRminu : R₀ / (Z.T - t) * (Z.T - t) = R₀ := div_mul_cancel₀ R₀ hu0.ne'
  have hRt : ∀ y, R₀ / (Z.T - t) ≤ metricScalarAt (Z.S.family.metric t) y := by
    intro y
    have h := scalar_lower_bound_from_earlier_slice Z.S hS (show Z.T - 1 / 2 - 2 * τ₂ < t by
        linarith) (fun r hr => hcar ⟨hr.1, by linarith [hr.2]⟩)
      (fun r hr => hflow ⟨hr.1, by linarith [hr.2]⟩) y
    refine le_trans ?_ h.le
    have hta : 0 < t - (Z.T - 1 / 2 - 2 * τ₂) := by linarith
    rw [hR₀, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (Z.T - t) * τ₂ ≤ (1 / 2 + τ₂) * (t - (Z.T - 1 / 2 - 2 * τ₂)) :=
      mul_le_mul (by linarith) (by linarith) hτ₂.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hprod hn'.le]
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat htT.le le_rfl Z.p
  have hgauss := (kernel_gaussian_bounds Z.S hS hK hg hflow hcar hat htT le_rfl hn
    (R₀ / (Z.T - t)) hRt one_pos Z.p).1 z hz x
  rw [hRminu] at hgauss
  have hPu : (Z.T - t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) ≤ P :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith)
      (neg_nonpos.2 (by positivity))
  have hE : Real.exp (-pointedNashEntropy Z.S.family.metric Z.K t Z.T Z.p) ≤ Real.exp A₁ :=
    Real.exp_le_exp.2 (by
      have h : -A₁ ≤ pointedNashEntropy Z.S.family.metric Z.K t Z.T Z.p := hNt
      linarith)
  set d : ℝ := (riemannianEDistOf (Z.S.family.metric t) z x).toReal with hd
  have hQb : c ≤ Q * Real.exp (-(d ^ 2 / ((8 + 1) * (Z.T - t)))) := by
    refine hK0.trans (hgauss.trans ?_)
    rw [neg_div]
    have h1 : G * (Z.T - t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) ≤ G * P :=
      mul_le_mul_of_nonneg_left hPu hG0.le
    have h2 : G * (Z.T - t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy Z.S.family.metric Z.K t Z.T Z.p) ≤ G * P * Real.exp A₁ :=
      mul_le_mul h1 hE (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hX := le_div_of_le_mul_exp_neg hc hQb
  rw [div_le_iff₀ (by positivity)] at hX
  have hd2 : d ^ 2 ≤ Q / c * (9 * (1 / 2 + τ₂)) :=
    hX.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdD : d ≤ D₁ := by
    have h := Real.abs_le_sqrt hd2
    rwa [abs_of_nonneg ENNReal.toReal_nonneg] at h
  -- transport
  have hSR' : ∀ q ∈ Ioo t (Z.T - 1 / 2), ∀ (y : Z.M) (v : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (Z.S.base.metric q) y v v ≤
        deriv (fun q' => (Z.S.base.metric q').inner y v v) q :=
    fun q hq => hSR q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hat hth hhT le_rfl le_rfl hhT
    hSR' Z.p Z.p
  have hdir' : conjugateKernelProbability Z.S.base.metric Z.K hK (hat.trans hth) le_rfl hhT
      Z.p = (Measure.dirac Z.p).toProbabilityMeasure :=
    Subtype.ext (conjugateKernelMeasure_self _ _ _ _)
  rw [hdir'] at hmono
  have hzW := hz.wassersteinOne_dirac_le hK hat le_rfl
  have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * (Z.T - t)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (1 / 2 + τ₂)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hHn.le)
  set g := Z.S.base.metric t with hgt
  set ν₁ := conjugateKernelProbability Z.S.base.metric Z.K hK hat hz.1 le_rfl Z.p with hν₁
  set ν₂ := conjugateKernelProbability Z.S.base.metric Z.K hK hat hth hhT Z.p with hν₂
  have hL : ∫⁻ y, riemannianEDistOf g x y
      ∂conjugateKernelMeasure Z.S.base.metric Z.K (Z.T - 1 / 2) Z.p t =
      riemannianWassersteinOne g (Measure.dirac x).toProbabilityMeasure ν₂ :=
    (riemannianWassersteinOne_dirac_eq_lintegral' Z g x ν₂).symm
  rw [hL, ENNReal.le_ofReal_iff_toReal_le (riemannianWassersteinOne_ne_top _ _ _)
    (by positivity)]
  have t1 := riemannianWassersteinOne_toReal_triangle g (Measure.dirac x).toProbabilityMeasure
    (Measure.dirac z).toProbabilityMeasure ν₂
  have t2 := riemannianWassersteinOne_toReal_triangle g (Measure.dirac z).toProbabilityMeasure
    ν₁ ν₂
  have hxz : (riemannianWassersteinOne g (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac z).toProbabilityMeasure).toReal = d := by
    rw [riemannianWassersteinOne_comm, riemannianWassersteinOne_dirac_dirac]
    rfl
  have hW' : (riemannianWassersteinOne g ν₁ ν₂).toReal ≤ C₁ :=
    hmono.trans (by rw [riemannianWassersteinOne_comm]; exact hW)
  linarith

end RicciFlow.Bamler.Structure
