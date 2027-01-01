/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.CompactMomentBound
import RicciFlow.Analysis.Parabolic.RicciMoserIteration
import RicciFlow.Analysis.Parabolic.RicciMoserCutoffs
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual local Ricci mean-value bounds

On a complete connected manifold of dimension at least two with Ricci bounded
below on the radius-two ball, every global nonnegative smooth heat subsolution
has an explicit pointwise bound on the inner open time interval and quarter
ball by its ordinary half-ball spacetime Lp moment, for every p at least two.
Actual Ricci cutoffs and the derived Moser recurrence produce the bound.
Strict positivity is removed by adding a constant and dominated convergence.
The normalization is unit spatial scale; pointwise Gaussian estimates remain
a separate step.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Connection Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def localRicciMoserBoundFactor (g : SmoothRiemannianMetric I M) (o : M) (a τ p : ℝ) : ℝ :=
  let d := Module.finrank ℝ E + 2
  let n : ℝ := Module.finrank ℝ E
  let V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))
  let C := max 1 (2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2 *
    V ^ (2 / (2 + 4 / n) - 1))
  let K := 256 * CutoffProfile.derivBound ^ 2 * ricciCutoffGapBound (Module.finrank ℝ E)
  let D := max 1 (4 * Energy.timeCutoffDerivConstant / (τ - a) + 10 * K + 1)
  Real.exp (∑' j, moserIterationCost (parabolicMoserDecay d)
    ((parabolicMoserDecay d * Real.log C + Real.log D) / p) (Real.log 16 / p) j)

theorem local_ricci_positive_heat_mean_value
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x)
    {a τ b p : ℝ} (haτ : a < τ) (hτb : τ ≤ b) (hp : 2 ≤ p)
    (hJab : Icc a b ⊆ J)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4), u t x ≤
      localRicciMoserBoundFactor g o a τ p *
        (∫ s in a..b, ∫ y in riemannianBallOf g o (1 / 2),
          u s y ^ p ∂riemannianVolumeMeasure I M g) ^ (1 / p) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let d := Module.finrank ℝ E + 2
  let : NeZero d := ⟨by dsimp [d]; omega⟩
  let K := 256 * CutoffProfile.derivBound ^ 2 * ricciCutoffGapBound (Module.finrank ℝ E)
  have hK : 0 ≤ K := by
    have h := (ricci_cutoff_gap_bound_pos (show 0 < Module.finrank ℝ E by omega)).le
    dsimp [K]; positivity
  obtain ⟨χ, hχ, hc, hsupp, hrange, hone, hmono, hpower, hgrad⟩ :=
    exists_local_ricci_moser_cutoffs g hg hn o hRic
  let L₀ := ∫ s in a..b, ∫ x, χ 0 x ^ 2 * u s x ^ p ∂μ
  let A := localRicciMoserBoundFactor g o a τ p
  have hp0 : 0 < p := by linarith
  have hab : a ≤ b := haτ.le.trans hτb
  have hL₀ : 0 ≤ L₀ := intervalIntegral.integral_nonneg hab fun t ht =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos t (hJab ht) x).le _)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hiter := local_ricci_moser_iteration_bound g hg hn o hRic hχ hc hsupp hrange hmono
    hpower hK hgrad hJ hu hpos haτ hτb hp hJab hheat
  have hinner : ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4),
      u t x ≤ A * L₀ ^ (1 / p) := by
    apply le_on_cylinder_of_compact_moments μ (hg.closedEBall_isCompact o (1 / 2))
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
      (fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (4 : ℝ)) from hx).le.trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))
      (χ := fun k => χ (2 * k)) (fun k => (hχ (2 * k)).continuous)
      (fun k x hx => (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ)) from
        hsupp (2 * k) hx).le)
      (fun k x hx => hone (2 * k) (show x ∈ riemannianClosedBallOf g o (1 / 4) from
        (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (4 : ℝ)) from hx).le))
      haτ.le hτb (t := moserTimeLevel a τ)
      (fun k => ⟨moserTimeLevel_le haτ k, (moserTimeLevel_lt haτ k).le⟩)
      (hu.continuousOn.mono (fun _ hz => ⟨hJab hz.1, trivial⟩))
      (fun t ht x => (hpos t (hJab ht) x).le)
      (mul_nonneg hA (Real.rpow_nonneg hL₀ _))
      (parabolicMoserExponent_pos d hp0) (parabolicMoserExponent_tendsto_atTop d hp0)
    intro k
    simpa only [d, A, localRicciMoserBoundFactor, K, L₀, μ,
      parabolicMoserExponent_zero, moserTimeLevel_zero, mul_zero] using hiter k
  let S := riemannianBallOf g o (1 / 2)
  let T := riemannianClosedBallOf g o (1 / 2)
  have hS : IsOpen S := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hT : IsCompact T := hg.closedEBall_isCompact o (1 / 2)
  have hST : S ⊆ T := fun x hx =>
    (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ)) from hx).le
  have hup : ContinuousOn (fun z : ℝ × M => u z.1 z.2 ^ p) (Icc a b ×ˢ univ) :=
    (hu.continuousOn.rpow_const (fun z hz => Or.inl (hpos z.1 hz.1 z.2).ne')).mono
      (fun _ hz => ⟨hJab hz.1, trivial⟩)
  have hprod : Integrable (fun z : ℝ × M => u z.1 z.2 ^ p)
      ((volume.restrict (Ioc a b)).prod (μ.restrict S)) := by
    rw [Measure.prod_restrict]
    exact ((hup.mono (fun _ hz => ⟨hz.1, trivial⟩)).integrableOn_compact
      (isCompact_Icc.prod hT)).mono_set (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hST hz.2⟩)
  have hOuter : IntervalIntegrable (fun s => ∫ y in S, u s y ^ p ∂μ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hprod.integral_prod_left
  have hFc : ContinuousOn (fun s => ∫ x, χ 0 x ^ 2 * u s x ^ p ∂μ) J := by
    apply continuousOn_integral_of_compact_support (hc 0)
      ((((hχ 0).continuous.comp continuous_snd).pow 2).continuousOn.mul
        (hu.continuousOn.rpow_const (fun z hz => Or.inl (hpos z.1 hz.1 z.2).ne')))
    intro t x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hmass : L₀ ≤ ∫ s in a..b, ∫ y in S, u s y ^ p ∂μ := by
    apply intervalIntegral.integral_mono_on hab
      ((hFc.mono hJab).intervalIntegrable_of_Icc hab) hOuter
    intro t ht
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
      rw [← contMDiffOn_univ]
      exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨hJab ht, trivial⟩)
    have hui : IntegrableOn (fun y => u t y ^ p) S μ :=
      ((hs.continuous.rpow_const (fun y => Or.inl (hpos t (hJab ht) y).ne')).continuousOn
        |>.integrableOn_compact hT).mono_set hST
    have hχc : HasCompactSupport (fun x => χ 0 x ^ 2) := by
      simpa only [pow_two, Pi.mul_apply] using! (hc 0).mul_right (f' := χ 0)
    have hχi : Integrable (fun y => χ 0 y ^ 2 * u t y ^ p) μ :=
      (((hχ 0).continuous.pow 2).mul
        (hs.continuous.rpow_const (fun y => Or.inl (hpos t (hJab ht) y).ne')))
        |>.integrable_of_hasCompactSupport hχc.mul_right
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => by
      have hxχ : χ 0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp 0 h))
      simp only [hxχ, zero_pow (by decide : 2 ≠ 0), zero_mul])]
    apply setIntegral_mono_on hχi.integrableOn hui hS.measurableSet
    intro x _
    have hsq : χ 0 x ^ 2 ≤ 1 := by nlinarith [(hrange 0 x).1, (hrange 0 x).2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq
      (Real.rpow_nonneg (hpos t (hJab ht) x).le _)
  intro t ht x hx
  exact (hinner t ht x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hL₀ hmass (by positivity)) hA)
theorem local_ricci_nonnegative_heat_mean_value
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ))
    (hnonneg : ∀ t ∈ J, ∀ x, 0 ≤ u t x)
    {a τ b p : ℝ} (haτ : a < τ) (hτb : τ ≤ b) (hp : 2 ≤ p)
    (hJab : Icc a b ⊆ J)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4), u t x ≤
      localRicciMoserBoundFactor g o a τ p *
        (∫ s in a..b, ∫ y in riemannianBallOf g o (1 / 2),
          u s y ^ p ∂riemannianVolumeMeasure I M g) ^ (1 / p) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let S := riemannianBallOf g o (1 / 2)
  let T := Icc a b ×ˢ riemannianClosedBallOf g o (1 / 2)
  let Q := Ioc a b ×ˢ S
  let ν := (volume : Measure ℝ).prod μ
  let l := 𝓝[>] (0 : ℝ)
  have hab : a ≤ b := haτ.le.trans hτb
  have hp0 : 0 < p := by linarith
  have hS : IsOpen S := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hT : IsCompact T := isCompact_Icc.prod (hg.closedEBall_isCompact o (1 / 2))
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod hS.measurableSet
  have hQT : Q ⊆ T := fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩,
    (show riemannianEDistOf g o z.2 < ENNReal.ofReal (1 / (2 : ℝ)) from hz.2).le⟩
  have hTdomain : T ⊆ J ×ˢ (univ : Set M) := fun _ hz => ⟨hJab hz.1, trivial⟩
  have hfi (ε : ℝ) : IntegrableOn (fun z : ℝ × M => (ε + u z.1 z.2) ^ p) Q ν :=
    (((continuousOn_const.add hu.continuousOn).rpow_const
      (fun _ _ => Or.inr hp0.le)).mono hTdomain |>.integrableOn_compact hT).mono_set hQT
  have heq (ε : ℝ) : (∫ z in Q, (ε + u z.1 z.2) ^ p ∂ν) =
      ∫ s in a..b, ∫ y in S, (ε + u s y) ^ p ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    have hpi : Integrable (fun z : ℝ × M => (ε + u z.1 z.2) ^ p)
        ((volume.restrict (Ioc a b)).prod (μ.restrict S)) := by
      rw [Measure.prod_restrict]
      exact hfi ε
    simpa only [Measure.prod_restrict, ν, Q] using integral_prod _ hpi
  have heps : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => ∫ z in Q, (ε + u z.1 z.2) ^ p ∂ν) l
      (𝓝 (∫ z in Q, u z.1 z.2 ^ p ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ × M => (1 + u z.1 z.2) ^ p)
      (Eventually.of_forall fun ε => (hfi ε).aestronglyMeasurable) ?_ (hfi 1) ?_
    · filter_upwards [(show ∀ᶠ ε : ℝ in l, 0 < ε from self_mem_nhdsWithin),
        heps.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
        with ε hε hε1
      filter_upwards [ae_restrict_mem hQ] with z hz
      have hu0 := hnonneg z.1 (hTdomain (hQT hz)).1 z.2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
    · exact Eventually.of_forall fun z => by
        simpa only [zero_add] using (heps.add_const (u z.1 z.2)).rpow_const (Or.inr hp0.le)
  have hlim' : Tendsto (fun ε => ∫ s in a..b, ∫ y in S, (ε + u s y) ^ p ∂μ) l
      (𝓝 (∫ s in a..b, ∫ y in S, u s y ^ p ∂μ)) := by
    have h0 := heq 0
    simp only [zero_add] at h0
    simpa only [heq, h0] using hlim
  intro t ht x hx
  have hεbound : ∀ ε : ℝ, 0 < ε → ε + u t x ≤ localRicciMoserBoundFactor g o a τ p *
      (∫ s in a..b, ∫ y in S, (ε + u s y) ^ p ∂μ) ^ (1 / p) := by
    intro ε hε
    apply local_ricci_positive_heat_mean_value g hg hn o hRic hJ (contMDiffOn_const.add hu)
      (fun s hs y => add_pos_of_pos_of_nonneg hε (hnonneg s hs y)) haτ hτb hp hJab _ t ht x hx
    intro s hs y
    have hss : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
      rw [← contMDiffOn_univ]
      exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨hJab hs, trivial⟩)
    rw [deriv_const_add, laplacian_add_const (LeviCivita g) g ε
      (Eventually.of_forall (hss.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt g (hss.contMDiffAt (x := y))).mdifferentiableAt (by simp))]
    exact hheat s hs y
  have hl : Tendsto (fun ε : ℝ => ε + u t x) l (𝓝 (u t x)) := by
    simpa only [zero_add] using heps.add_const (u t x)
  exact le_of_tendsto_of_tendsto hl
    ((hlim'.rpow_const (Or.inr (by positivity))).const_mul
      (localRicciMoserBoundFactor g o a τ p))
    ((show ∀ᶠ ε : ℝ in l, 0 < ε from self_mem_nhdsWithin).mono
      fun ε hε => hεbound ε hε)
end DifferentialGeometry.Analysis.Parabolic
