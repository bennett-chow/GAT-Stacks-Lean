/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Earlier-pole entropy comparison from an actual waiting interval

The extra past in Bamler I, arXiv:2008.07093v3,
`Thm_HK_pointwise_Gaussian`, supplies a scalar lower bound at an intermediate
reference. Common-slice Nash comparison, actual center transport and
positive-scale monotonicity then compare the terminal entropy with the
original earlier-pole entropy. No scalar bound on the extra past is assumed.

The time parameter `τ` is the earlier pole's positive entropy scale. The
source's `r²` specialization is obtained by taking `τ = r²`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

/-- Dimension and relative waiting time determine the spatial entropy
comparison coefficient. -/
def earlierPoleEntropySlope (n : ℕ) (ε : ℝ) : ℝ := Real.sqrt (2 * (n : ℝ) / ε)

/-- The center variance and the ordered time-comparison logarithm determine
the entropy comparison's additive error. -/
def earlierPoleEntropyOffset (n : ℕ) (ε : ℝ) : ℝ :=
  earlierPoleEntropySlope n ε * Real.sqrt (Hn n) +
    (n : ℝ) / 2 * Real.log (1 + 2 / ε)

theorem earlierPoleEntropySlope_nonneg (n : ℕ) (ε : ℝ) :
    0 ≤ earlierPoleEntropySlope n ε := Real.sqrt_nonneg _

theorem earlierPoleEntropyOffset_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ earlierPoleEntropyOffset n ε := by
  unfold earlierPoleEntropyOffset
  apply add_nonneg (mul_nonneg (earlierPoleEntropySlope_nonneg n ε) (Real.sqrt_nonneg _))
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  have hdiv : 0 ≤ 2 / ε := div_nonneg (by norm_num) hε.le
  linarith only [hdiv]

theorem continuousOn_earlierPoleEntropySlope (n : ℕ) :
    ContinuousOn (earlierPoleEntropySlope n) (Ioi 0) := by
  unfold earlierPoleEntropySlope
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.div continuousOn_id (fun ε hε => ne_of_gt hε))

theorem continuousOn_earlierPoleEntropyOffset (n : ℕ) :
    ContinuousOn (earlierPoleEntropyOffset n) (Ioi 0) := by
  have hlog : ContinuousOn (fun ε : ℝ => Real.log (1 + 2 / ε)) (Ioi 0) := by
    have harg : ContinuousOn (fun ε : ℝ => 1 + 2 / ε) (Ioi 0) :=
      continuousOn_const.add
        (continuousOn_const.div continuousOn_id (fun ε hε => ne_of_gt hε))
    apply harg.log
    intro ε hε
    have he : 0 < ε := hε
    positivity
  exact ((continuousOn_earlierPoleEntropySlope n).mul continuousOn_const).add
    (continuousOn_const.mul hlog)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual extra past compares the terminal Nash weight with an earlier
pole's original entropy, for every actual center and every earlier pole.
No scalar, energy, or entropy comparison assumption is required. -/
theorem neg_pointedNashEntropy_le_earlier_pole
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t τ ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hpast : a ≤ s - τ) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (hε : 0 < ε) (hscale : ε * (t - s) ≤ τ)
    {x z : M} (hz : IsHnCenter S.family.metric K x t s z) (y : M) :
    -pointedNashEntropy S.family.metric K s t x ≤
      -pointedNashEntropy S.family.metric K (s - τ) s y +
        earlierPoleEntropySlope (Module.finrank ℝ E) ε *
          (riemannianEDistOf (S.family.metric s) z y).toReal / Real.sqrt (t - s) +
        earlierPoleEntropyOffset (Module.finrank ℝ E) ε := by
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨x⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let : PseudoMetricSpace M := (S.family.metric s).toPseudoMetricSpace
  let Δ := t - s
  let σ := s - ε * Δ / 2
  let q := s - ε * Δ
  let n : ℝ := Module.finrank ℝ E
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hwait : 0 < ε * Δ := mul_pos hε hΔ
  have hτ : 0 < τ := hwait.trans_le hscale
  have haq : a ≤ q := by dsimp [q]; linarith only [hpast, hscale]
  have hqσ : q < σ := by dsimp [q, σ]; linarith only [hwait]
  have hσs : σ < s := by dsimp [σ]; linarith only [hwait]
  have haσ : a ≤ σ := haq.trans hqσ.le
  have has : a ≤ s := haσ.trans hσs.le
  have hsb : s ≤ b := hst.le.trans htb
  have hR (w : M) :
      -n / (ε * Δ) ≤ metricScalarAt (S.family.metric σ) w := by
    have hh := scalar_lower_bound_from_earlier_slice S hS hqσ
      (fun r hr => hcarrier ⟨haq.trans hr.1, hr.2.trans (hσs.le.trans hsb)⟩)
      (fun r hr => hflow ⟨haq.trans_lt hr.1, hr.2.trans_le (hσs.le.trans hsb)⟩) w
    rw [show 2 * (σ - q) = ε * Δ by dsimp [σ, q]; ring] at hh
    exact hh.le
  have hc := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    haσ hσs le_rfl hst.le hsb htb hn (-n / (ε * Δ)) hR z x
  have hd : conjugateKernelProbability S.family.metric K hK
      (haσ.trans hσs.le) le_rfl hsb z = (Measure.dirac z).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self S.family.metric K s z
  rw [hd] at hc
  have hw := hz.wassersteinOne_dirac_le hK has htb
  have hc' := hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)) le_rfl)
  have hl := pointedNashEntropy_lipschitz S hS hK hg hflow hcarrier
    haσ hσs hsb hn (-n / (ε * Δ)) hR
  have hl' := hl.dist_le_mul y z
  change |pointedNashEntropy S.family.metric K σ s y -
      pointedNashEntropy S.family.metric K σ s z| ≤
    Real.sqrt (n / (2 * (s - σ)) - (-n / (ε * Δ))) *
      (riemannianEDistOf (S.family.metric s) y z).toReal at hl'
  rw [riemannianEDistOf_comm (S.family.metric s) y z] at hl'
  have hdiff := (le_abs_self _).trans hl'
  have hcompare :
      pointedNashEntropy S.family.metric K σ s y -
          pointedNashEntropy S.family.metric K σ t x ≤
        Real.sqrt (n / (2 * (s - σ)) - (-n / (ε * Δ))) *
          (Real.sqrt (Hn (Module.finrank ℝ E) * Δ) +
            (riemannianEDistOf (S.family.metric s) z y).toReal) +
        n / 2 * Real.log ((t - σ) / (s - σ)) := by
    nlinarith only [hc', hdiff]
  have hcoefficient :
      n / (2 * (s - σ)) - (-n / (ε * Δ)) = (2 * n / ε) / Δ := by
    dsimp [σ]
    rw [sub_sub_cancel]
    field_simp [hε.ne', hΔ.ne']
    ring
  have hlog : (t - σ) / (s - σ) = 1 + 2 / ε := by
    rw [show t - σ = Δ + ε * Δ / 2 by dsimp [σ, Δ]; ring,
      show s - σ = ε * Δ / 2 by dsimp [σ]; ring]
    field_simp [hε.ne', hΔ.ne']
    ring
  have hsqrt :
      Real.sqrt (n / (2 * (s - σ)) - (-n / (ε * Δ))) =
        earlierPoleEntropySlope (Module.finrank ℝ E) ε / Real.sqrt Δ := by
    rw [hcoefficient, Real.sqrt_div (show 0 ≤ 2 * n / ε by dsimp [n]; positivity)]
    rfl
  rw [hsqrt, hlog, Real.sqrt_mul (Hn_pos _).le] at hcompare
  have hnormal :
      earlierPoleEntropySlope (Module.finrank ℝ E) ε / Real.sqrt Δ *
          (Real.sqrt (Hn (Module.finrank ℝ E)) * Real.sqrt Δ +
            (riemannianEDistOf (S.family.metric s) z y).toReal) +
        n / 2 * Real.log (1 + 2 / ε) =
      earlierPoleEntropySlope (Module.finrank ℝ E) ε *
          (riemannianEDistOf (S.family.metric s) z y).toReal / Real.sqrt Δ +
        earlierPoleEntropyOffset (Module.finrank ℝ E) ε := by
    unfold earlierPoleEntropyOffset
    dsimp [n]
    field_simp [(Real.sqrt_pos.mpr hΔ).ne']
    ring
  rw [hnormal] at hcompare
  have hNt := pointedNashEntropy_antitoneOn_scale S hS hK hg htb
    (fun r hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
    (fun r hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hn x
    (show t - s ∈ Ioc 0 (t - a) from ⟨sub_pos.mpr hst, by linarith only [has]⟩)
    (show t - σ ∈ Ioc 0 (t - a) from
      ⟨sub_pos.mpr (hσs.trans hst), by linarith only [haσ]⟩)
    (show t - s ≤ t - σ by linarith only [hσs])
  have hNy := pointedNashEntropy_antitoneOn_scale S hS hK hg hsb
    (fun r hr => hflow ⟨hr.1, hr.2.trans_le hsb⟩)
    (fun r hr => hcarrier ⟨hr.1, hr.2.trans hsb⟩) hn y
    (show s - σ ∈ Ioc 0 (s - a) from ⟨sub_pos.mpr hσs, by linarith only [haσ]⟩)
    (show τ ∈ Ioc 0 (s - a) from ⟨hτ, by linarith only [hpast]⟩)
    (show s - σ ≤ τ by dsimp [σ]; linarith only [hscale, hwait])
  simp only [sub_sub_cancel] at hNt hNy
  linarith only [hcompare, hNt, hNy]

end RicciFlow.Bamler.Entropy
