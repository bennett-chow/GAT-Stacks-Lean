module

public import GenericTypeI.Defs.PendingBamEntropy
public import DGExt.Analysis.Measure.Wasserstein.Basic
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison
public import DifferentialGeometry.Geometry.Metric.Comparison.LocalDistanceComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Bamler's Corollary 3.8 from Corollary 3.7

Formalizes the deduction of R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow
background*, arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 516, label `Cor_HK_monotone_Hn`),
Corollary 3.8, from Corollary 3.7 (`HK08-arxiv-3.tex`, line 506, label `Cor_conj_HK_monotone`):

`Var_t(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d²_{t₀}(x₁, x₂) + H_n (t₀ - t)` and
`Var_t(ν_{x₁,t₀;t}) ≤ H_n (t₀ - t)` for every `t ≤ t₀`.

The proof applies Corollary 3.7 to the two conjugate heat densities
`v_i(s, y) = K(x_i, t₀; y, s)` on the time set `J = [t, t₀)` and passes to the limit `s ↗ t₀`,
where `ν_{x_i,t₀;s} ⇀ δ_{x_i}` and `g_s → g_{t₀}`.

## References

* Bamler, arXiv:2008.07093v3, Corollary 3.7 and Corollary 3.8.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open Filter MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff _root_.Topology

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

local instance instMeasurableSpaceBamCor38 : MeasurableSpace M := borel M
local instance instBorelSpaceBamCor38 : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] [ConnectedSpace M] in
/-- At `s = t` the conjugate heat kernel probability measure `conjHeatKernelProba` is the Dirac
measure `δ_x`.  This is the bundled-probability-measure form of
`conjHeatKernelMeasure_self` (Bamler, arXiv:2008.07093v3, §2.3, lines 358–361). -/
theorem conjHeatKernelProba_self
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t : Real} (ht : t ∈ D.carrier) :
    conjHeatKernelProba (I := I) S K hK hpos hmass x t t ht ht le_rfl = diracProba x := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [conjHeatKernelProba, diracProba, conjHeatKernelMeasure_self]

omit [BoundarylessManifold I M] in
/-- The variance of two conjugate heat kernel measures at the base time `t₀` is the squared
`t₀`-distance of the base points: `Var_{t₀}(ν_{x₁,t₀;t₀}, ν_{x₂,t₀;t₀}) = d²_{t₀}(x₁, x₂)`.
This is the `t = t₀` case of Bamler, arXiv:2008.07093v3, Corollary 3.8. -/
theorem variance_conjHeatKernelProba_self
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
    variance
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t₀ ht₀ ht₀ le_rfl)
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t₀ ht₀ ht₀ le_rfl) =
      ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2) := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
  rw [conjHeatKernelProba_self S K hK hpos hmass x₁ ht₀,
    conjHeatKernelProba_self S K hK hpos hmass x₂ ht₀, variance_dirac]
  rw [distSqKernel, inducedMetricSpace_dist]

omit [BoundarylessManifold I M] in
/-- The self-variance of a conjugate heat kernel measure at the base time `t₀` vanishes:
`Var_{t₀}(ν_{x,t₀;t₀}) = 0`.  This is the `t = t₀` case of the second bound of Bamler,
arXiv:2008.07093v3, Corollary 3.8. -/
theorem varianceSelf_conjHeatKernelProba_self
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
    varianceSelf
        (conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ t₀ ht₀ ht₀ le_rfl) = 0 := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
  rw [conjHeatKernelProba_self S K hK hpos hmass x ht₀, varianceSelf_dirac]

/-- The variance `Var_s(ν_{x₁,t₀;s}, ν_{x₂,t₀;s})` of the two conjugate heat kernel measures
based at `(x₁, t₀)` and `(x₂, t₀)`, evaluated at the earlier time `s ≤ t₀`, computed with the
Riemannian distance of the time-`s` metric. -/
abbrev conjHeatKernelVarianceAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) (t₀ s : Real) (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s ≤ t₀) :
    ℝ≥0∞ :=
  letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  variance
    (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ hs hst)
    (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ hs hst)

/-- The terminal limit used in the proof of Corollary 3.8: as `s ↗ t₀`, the variance of the two
conjugate heat kernel measures converges to `d²_{t₀}(x₁, x₂)` together with the `H_n` correction,
i.e. the monotone quantity `s ↦ Var_s(ν_{x₁,t₀;s}, ν_{x₂,t₀;s}) + H_n s` tends to
`d²_{t₀}(x₁, x₂) + H_n t₀` at `t₀`.

This is the analytic input of the deduction of Corollary 3.8 from Corollary 3.7; it combines the
weak convergence `ν_{x,t₀;s} ⇀ δ_x` as `s ↗ t₀` (`IsHeatKernel.conj_heat_terminal`) with the
convergence of the time-`s` Riemannian distance to the time-`t₀` distance. -/
def ConjHeatKernelVarianceTerminalLimit : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → Real → M → Real → Real), ∀ (hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (hpos : IsHeatKernelPositive D K), ∀ (hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x₁ x₂ : M), ∀ (t₀ : Real), ∀ (ht₀ : t₀ ∈ D.carrier),
  ∀ (ε : ℝ≥0), 0 < ε →
    ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Iio t₀] t₀,
      ∀ (hs : s ∈ D.carrier), ∀ (hst : s < t₀),
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le ≤
          ENNReal.ofReal
              (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (t₀ - s)) +
            (ε : ℝ≥0∞)

/-- **Endpoint lower semicontinuity of the variance — ASSUMED, NOT PROVED.**

For a non-regular time `t ∈ D.carrier` with `t < t₀` (necessarily a left endpoint of the carrier,
where `IsConjHeatDensityOn.jointSmooth` is not available and Corollary 3.7 cannot be applied with
`t ∈ J`), the variance at `t` is required to be bounded, up to `ε`, by its value at regular times
`s > t` arbitrarily close to `t`, plus the `H_n` correction.

This is the one missing analytic input of the reduction; it is used as a hypothesis in
`variance_conjHeatKernelProba_le` and in `bamEntropy_cor3_8_of_cor3_7`, which are therefore
**conditional**.  Nothing in this file proves this statement.  `the project notes` §4 records the intended
reduction (weak convergence of `ν_{x,t₀;s}` at interior times via the volume comparison
`lintegral_ofReal_le_mul_of_inner_le`, `integral_le_mul_integral_of_inner_le` and
`IsHeatKernelSmooth.jointCont_right`, followed by a portmanteau for the variance), which is
unfinished. -/
def ConjHeatKernelVarianceEndpointLowerSemicontinuous : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → Real → M → Real → Real), ∀ (hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (hpos : IsHeatKernelPositive D K), ∀ (hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x₁ x₂ : M), ∀ (t₀ : Real), ∀ (ht₀ : t₀ ∈ D.carrier),
  ∀ (t : Real), ∀ (ht : t ∈ D.carrier), ∀ (hlt : t < t₀),
  ∀ (ε : ℝ≥0), 0 < ε →
    ∃ s : Real, ∃ (hsc : s ∈ D.carrier), ∃ (_hreg : s ∈ D.regular), ∃ (_h1 : t < s),
      ∃ (h2 : s < t₀),
      conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hlt.le ≤
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc (le_of_lt h2) +
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) + (ε : ℝ≥0∞)

omit [BoundarylessManifold I M] [ConnectedSpace M] in
/-- The conjugate heat densities `v_i(s, y) = K(x_i, t₀; y, s)` are conjugate heat densities on
the time set `J = [t, t₀)`, provided `t` is a regular time of `D`.

This is the hypothesis of Bamler's Corollary 3.7 for the pair of heat kernels based at
`(x₁, t₀)` and `(x₂, t₀)` (arXiv:2008.07093v3, §2.3 and Corollary 3.7). -/
theorem isConjHeatDensityOn_conjHeatKernel
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {t : Real} (ht : t ∈ D.carrier)
    (hreg : t ∈ D.regular) (_hle : t ≤ t₀) :
    IsConjHeatDensityOn (I := I) S (Set.Ico t t₀) (fun s y => K x t₀ y s) where
  subset_carrier := by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact fun s hs => hsub ⟨hs.1, hs.2.le⟩
  ordConnected := ordConnected_iff.mpr
    (fun a ha b hb hab z hz => ⟨le_trans ha.1 hz.1, lt_of_le_of_lt hz.2 hb.2⟩)
  jointSmooth := by
    have hreg' : t ∈ interior D.carrier := by
      rw [hD.regular_eq] at hreg
      exact hreg
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hreg')
    have hIoo : Set.Ioo (t - δ) t₀ ⊆ interior D.carrier := by
      refine interior_maximal ?_ isOpen_Ioo
      intro u hu
      by_cases hut : u ≤ t
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hδ, hut]
      · exact hD.ordConnected.out (interior_subset hreg') ht₀ ⟨le_of_lt (not_le.mp hut), hu.2.le⟩
    have hsub : Set.Ico t t₀ ⊆ D.regular ∩ Set.Iio t₀ := by
      intro s hs
      refine ⟨?_, hs.2⟩
      rw [hD.regular_eq]
      rcases eq_or_lt_of_le hs.1 with hst | hst
      · rw [← hst]
        exact hreg'
      · exact hIoo ⟨by linarith, hs.2⟩
    exact (hsm.jointSmooth_right x t₀ ht₀).mono (Set.prod_mono hsub (Set.subset_univ _))
  contMDiff := fun s hs => by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact hK.sliceSmooth_right x t₀ ht₀ s (hsub ⟨hs.1, hs.2.le⟩) hs.2
  nonneg := fun s hs y => by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact (hpos x t₀ ht₀ y s (hsub ⟨hs.1, hs.2.le⟩) hs.2).le
  equation := fun s hs y => by
    have hsub : Set.Ico t t₀ ⊆ D.carrier := by
      intro u hu
      exact hD.ordConnected.out ht ht₀ ⟨hu.1, hu.2.le⟩
    exact (hK.conj_heat_eq x t₀ ht₀ s (hsub hs) hs.2 y).mono hsub
  isProbability := fun s hs => by
    have hsub : Set.Ico t t₀ ⊆ D.carrier := by
      intro u hu
      exact hD.ordConnected.out ht ht₀ ⟨hu.1, hu.2.le⟩
    have hlt : s < t₀ := hs.2
    have heq : volumeDensityMeasure (I := I) S s (fun y => K x t₀ y s) =
        conjHeatKernelMeasure (I := I) S K x t₀ s := by
      rw [conjHeatKernelMeasure_of_lt S K x hlt]
      rfl
    rw [heq]
    exact isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt' => (hpos x' t' ht' y' s' hs' hlt').le) hmass ht₀
      (hsub hs) hlt.le

omit [BoundarylessManifold I M] [ConnectedSpace M] in
/-- The probability measure with density `K(x, t₀; ·, s)` with respect to the time-`s` volume
measure is the conjugate heat kernel probability measure `ν_{x,t₀;s}`. -/
theorem volumeDensityProbabilityMeasure_eq_conjHeatKernelProba
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ s : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀)
    (hprob : IsProbabilityMeasure
      (volumeDensityMeasure (I := I) S s (fun y => K x t₀ y s))) :
    volumeDensityProbabilityMeasure (I := I) S s (fun y => K x t₀ y s) hprob =
      conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [volumeDensityProbabilityMeasure, conjHeatKernelProba, volumeDensityMeasure,
    conjHeatKernelMeasure_of_lt S K x hst]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Sharp comparison of the metrics near the base time.**  For every `ε > 0` the time-`s` metric
is within a factor `exp ε` of the time-`t₀` metric, as quadratic forms, for `s` in the carrier
close to `t₀` from below.  This is `eventually_uniform_pullback_comparison` with `f = id`. -/
theorem eventually_inner_comparison
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {ε : Real} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀, ∀ (p : M) (w : TangentSpace I p),
      Real.exp (-ε) * (S.base.metric t₀).inner p w w ≤ (S.base.metric s).inner p w w ∧
        (S.base.metric s).inner p w w ≤ Real.exp ε * (S.base.metric t₀).inner p w w := by
  by_cases hex : ∃ t : Real, t ∈ D.carrier ∧ t < t₀
  · obtain ⟨t, ht, hlt⟩ := hex
    have hJ : UniqueDiffOn ℝ (Set.Icc t t₀) := uniqueDiffOn_Icc hlt
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    have ht₀J : t₀ ∈ Set.Icc t t₀ := ⟨hlt.le, le_rfl⟩
    have h := eventually_uniform_pullback_comparison (I := I) (M := M)
      (G := S.base.metric) (D := D) hS.smoothMetric hJ hsub ht₀J
      (fun q : Real × M => q.2) contMDiff_snd.contMDiffOn (fun x => rfl) hε
    have h' : ∀ᶠ s in 𝓝[Set.Icc t t₀] t₀, ∀ (p : M) (w : TangentSpace I p),
        Real.exp (-ε) * (S.base.metric t₀).inner p w w ≤ (S.base.metric s).inner p w w ∧
          (S.base.metric s).inner p w w ≤ Real.exp ε * (S.base.metric t₀).inner p w w := by
      filter_upwards [h] with s hs p w
      obtain ⟨h1, h2⟩ := hs p w
      have e : mfderiv I I (fun x : M => (s, x).2) p w = w := by
        rw [show (fun x : M => (s, x).2) = id from rfl, mfderiv_id,
          ContinuousLinearMap.id_apply]
      rw [e] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨u, hu, hsub'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h'
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨u ∩ Set.Ioi t, ?_, ?_⟩
    · exact Filter.inter_mem hu (isOpen_Ioi.mem_nhds hlt)
    · rintro s ⟨⟨hsu, hst'⟩, ⟨hsc, hst⟩⟩
      exact hsub' ⟨hsu, ⟨hst'.le, hst.le⟩⟩
  · have hempty : D.carrier ∩ Set.Iio t₀ = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hs hst => hex ⟨s, hs, hst⟩
    rw [hempty, nhdsWithin_empty]
    exact Filter.eventually_bot


omit [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Conjugate heat densities on the open interval `(t, t₀)`.**  Unlike
`isConjHeatDensityOn_conjHeatKernel`, this needs no regularity of `t` itself: every time strictly
between two carrier points is an interior point of the carrier, hence regular.  Consequently
Corollary 3.7 applies to every pair `t < s₁ ≤ s₂ < t₀`, including the case where `t` is a left
endpoint of `D.carrier`. -/
theorem isConjHeatDensityOn_conjHeatKernel_Ioo
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {t : Real} (ht : t ∈ D.carrier) (_hlt : t ≤ t₀) :
    IsConjHeatDensityOn (I := I) S (Set.Ioo t t₀) (fun s y => K x t₀ y s) where
  subset_carrier := by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact fun s hs => hsub ⟨hs.1.le, hs.2.le⟩
  ordConnected := ordConnected_iff.mpr
    (fun a ha b hb hab z hz => ⟨lt_of_lt_of_le ha.1 hz.1, lt_of_le_of_lt hz.2 hb.2⟩)
  jointSmooth := by
    have hsub : Set.Ioo t t₀ ⊆ D.regular ∩ Set.Iio t₀ := by
      intro s hs
      refine ⟨?_, hs.2⟩
      rw [hD.regular_eq]
      have hIoo : Set.Ioo t t₀ ⊆ interior D.carrier := by
        refine interior_maximal ?_ isOpen_Ioo
        intro u hu
        exact hD.ordConnected.out ht ht₀ ⟨hu.1.le, hu.2.le⟩
      exact hIoo hs
    exact (hsm.jointSmooth_right x t₀ ht₀).mono (Set.prod_mono hsub (Set.subset_univ _))
  contMDiff := fun s hs => by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact hK.sliceSmooth_right x t₀ ht₀ s (hsub ⟨hs.1.le, hs.2.le⟩) hs.2
  nonneg := fun s hs y => by
    have hsub : Set.Icc t t₀ ⊆ D.carrier := hD.ordConnected.out ht ht₀
    exact (hpos x t₀ ht₀ y s (hsub ⟨hs.1.le, hs.2.le⟩) hs.2).le
  equation := fun s hs y => by
    have hsub : Set.Ioo t t₀ ⊆ D.carrier := by
      intro u hu
      exact hD.ordConnected.out ht ht₀ ⟨hu.1.le, hu.2.le⟩
    exact (hK.conj_heat_eq x t₀ ht₀ s (hsub hs) hs.2 y).mono hsub
  isProbability := fun s hs => by
    have hsub : Set.Ioo t t₀ ⊆ D.carrier := by
      intro u hu
      exact hD.ordConnected.out ht ht₀ ⟨hu.1.le, hu.2.le⟩
    have hlt' : s < t₀ := hs.2
    have heq : volumeDensityMeasure (I := I) S s (fun y => K x t₀ y s) =
        conjHeatKernelMeasure (I := I) S K x t₀ s := by
      rw [conjHeatKernelMeasure_of_lt S K x hlt']
      rfl
    rw [heq]
    exact isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hslt => (hpos x' t' ht' y' s' hs' hslt).le) hmass ht₀
      (hsub hs) hlt'.le


omit [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Sharp comparison of the metrics, from above.**  For `t < t₁` in the carrier, the time-`s`
metric is within a factor `exp ε` of the time-`t` metric, as quadratic forms, for `s` close to `t`
from above (within `Icc t t₁`). -/
theorem eventually_inner_comparison_above
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t : Real} (ht : t ∈ D.carrier) {t₁ : Real} (ht₁ : t₁ ∈ D.carrier) (htt₁ : t < t₁)
    {ε : Real} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Set.Icc t t₁] t, ∀ (p : M) (w : TangentSpace I p),
      Real.exp (-ε) * (S.base.metric t).inner p w w ≤ (S.base.metric s).inner p w w ∧
        (S.base.metric s).inner p w w ≤ Real.exp ε * (S.base.metric t).inner p w w := by
  have hJ : UniqueDiffOn ℝ (Set.Icc t t₁) := uniqueDiffOn_Icc htt₁
  have hsub : Set.Icc t t₁ ⊆ D.carrier := hD.ordConnected.out ht ht₁
  have htJ : t ∈ Set.Icc t t₁ := ⟨le_rfl, htt₁.le⟩
  have h := eventually_uniform_pullback_comparison (I := I) (M := M)
    (G := S.base.metric) (D := D) hS.smoothMetric hJ hsub htJ
    (fun q : Real × M => q.2) contMDiff_snd.contMDiffOn (fun x => rfl) hε
  filter_upwards [h] with s hs p w
  obtain ⟨h1, h2⟩ := hs p w
  have e : mfderiv I I (fun x : M => (s, x).2) p w = w := by
    rw [show (fun x : M => (s, x).2) = id from rfl, mfderiv_id,
      ContinuousLinearMap.id_apply]
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

omit [BoundarylessManifold I M] in
/-- **The second moment of `d²_{t₀}(x, ·)` under `ν_{x,t₀;s}` tends to zero** as `s ↗ t₀`
(the weak convergence `ν_{x,t₀;s} ⇀ δ_x` of `IsHeatKernel.conj_heat_terminal` against the
bounded continuous test function `d²_{t₀}(x, ·)`). -/
theorem tendsto_lintegral_riemannianEDistOf_sq
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {γ : Real} (hγ : 0 < γ) :
    ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀, ∀ (hs : s ∈ D.carrier) (hst : s < t₀),
      ∫⁻ y, ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
          ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M) ≤
        ENNReal.ofReal γ := by
  set φ : M → Real := fun y => ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2
  have hφcont : Continuous φ := by
    let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
    have h2 : (fun y : M => ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2) =
        fun y : M => dist x y ^ 2 := by
      funext y
      rw [inducedMetricSpace_dist (I := I) (S.base.metric t₀) x y]
    change Continuous
      (fun y : M => ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
    rw [h2]
    exact (continuous_const.dist continuous_id).pow 2
  have hφnonneg : ∀ y, 0 ≤ φ y := fun y => sq_nonneg _
  have hφx : φ x = 0 := by
    simp only [φ, riemannianEDistOf_self, ENNReal.toReal_zero]
    norm_num
  have hterm := hK.conj_heat_terminal x t₀ ht₀ φ hφcont
  rw [hφx] at hterm
  have hev : ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀,
      (∫ y, φ y * K x t₀ y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) ≤ (γ : Real) :=
    hterm.eventually (eventually_le_nhds hγ)
  filter_upwards [hev] with s hs hsc hst
  have hcont : Continuous (fun y => K x t₀ y s) :=
    (hK.sliceSmooth_right x t₀ ht₀ s hsc hst).continuous
  have hnonneg : ∀ y, 0 ≤ K x t₀ y s := fun y => (hpos x t₀ ht₀ y s hsc hst).le
  have hprob : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t₀ s) :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt' => (hpos x' t' ht' y' s' hs' hlt').le) hmass ht₀ hsc hst.le
  have hint : Integrable φ (conjHeatKernelMeasure (I := I) S K x t₀ s) :=
    hφcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  calc ∫⁻ y, ENNReal.ofReal (φ y)
        ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hsc hst.le : Measure M)
      = ∫⁻ y, ENNReal.ofReal (φ y) ∂conjHeatKernelMeasure (I := I) S K x t₀ s := rfl
    _ = ENNReal.ofReal (∫ y, φ y ∂conjHeatKernelMeasure (I := I) S K x t₀ s) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hφnonneg)).symm
    _ = ENNReal.ofReal
          (∫ y, φ y * K x t₀ y s
            ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) := by
      rw [integral_conjHeatKernelMeasure_of_lt (I := I) S K hst hcont hnonneg φ]
    _ ≤ ENNReal.ofReal γ := ENNReal.ofReal_le_ofReal hs

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Comparison of the Riemannian distances near the base time.**  For every `ε > 0` the
time-`s` distance is within a factor `exp (ε/2)` of the time-`t₀` distance, uniformly on `M × M`,
for `s` in the carrier close to `t₀` from below. -/
theorem eventually_edist_comparison
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {ε : Real} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀, ∀ x y : M,
      riemannianEDistOf (I := I) (S.base.metric s) x y ≤
          ENNReal.ofReal (Real.exp (ε / 2)) *
            riemannianEDistOf (I := I) (S.base.metric t₀) x y ∧
        riemannianEDistOf (I := I) (S.base.metric t₀) x y ≤
          ENNReal.ofReal (Real.exp (ε / 2)) *
            riemannianEDistOf (I := I) (S.base.metric s) x y := by
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt : Real.sqrt (Real.exp ε) = Real.exp (ε / 2) := by
    have hsq : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsq, Real.sqrt_mul_self (Real.exp_pos (ε / 2)).le]
  filter_upwards [eventually_inner_comparison (I := I) hD S hS ht₀ hε] with s hs x y
  have hstep1 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
    (g := S.base.metric s) (h := S.base.metric t₀) (c := Real.exp ε)
    (Real.exp_pos ε) (fun p w => (hs p w).2) x y
  refine ⟨?_, ?_⟩
  · calc riemannianEDistOf (I := I) (S.base.metric s) x y ≤
        ENNReal.ofReal (Real.sqrt (Real.exp ε)) *
          riemannianEDistOf (I := I) (S.base.metric t₀) x y :=
      hstep1
    _ = ENNReal.ofReal (Real.exp (ε / 2)) *
          riemannianEDistOf (I := I) (S.base.metric t₀) x y := by rw [hsqrt]
  · have hrev : ∀ (p : M) (w : TangentSpace I p),
        (S.base.metric t₀).inner p w w ≤ Real.exp ε * (S.base.metric s).inner p w w := by
      intro p w
      have h1 := (hs p w).1
      have hx : Real.exp ε * (Real.exp (-ε) * (S.base.metric t₀).inner p w w) =
          (S.base.metric t₀).inner p w w := by
        rw [← mul_assoc, hexp, one_mul]
      rw [← hx]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
    have hstep2 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
      (g := S.base.metric t₀) (h := S.base.metric s) (c := Real.exp ε)
      (Real.exp_pos ε) hrev x y
    calc riemannianEDistOf (I := I) (S.base.metric t₀) x y ≤
        ENNReal.ofReal (Real.sqrt (Real.exp ε)) *
          riemannianEDistOf (I := I) (S.base.metric s) x y := hstep2
    _ = ENNReal.ofReal (Real.exp (ε / 2)) *
          riemannianEDistOf (I := I) (S.base.metric s) x y := by rw [hsqrt]



omit [BoundarylessManifold I M] in
/-- **Variance against a Dirac mass under a distance comparison.**  If the time-`s` distance from
`x` is dominated by `C` times the time-`t₀` distance, then
`Var_s(ν_{x,t₀;s}, δ_x) ≤ C² ∫ d²_{t₀}(x,·) dν_{x,t₀;s}`. -/
theorem variance_conjHeatKernelProba_dirac_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) {t₀ s : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀)
    {C : Real} (_hC : 0 ≤ C)
    (hx : ∀ y : M, (riemannianEDistOf (I := I) (S.base.metric s) x y).toReal ≤
      C * (riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
    variance (conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le)
        (diracProba x) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ y, ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
          ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M) := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  have hstep : variance (conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le)
      (diracProba x) =
      ∫⁻ y, ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2)
        ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M) := by
    rw [variance_comm, variance_dirac_left]
    refine lintegral_congr fun y => ?_
    rw [distSqKernel, inducedMetricSpace_dist]
  rw [hstep]
  have hpoint : ∀ y : M, ENNReal.ofReal
      (((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2) ≤
      ENNReal.ofReal (C ^ 2) * ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2) := by
    intro y
    have hy := hx y
    have h1 : ((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2 ≤
        C ^ 2 * ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2 :=
      calc ((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2
          ≤ (C * (riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hy 2
        _ = C ^ 2 * ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2 :=
            mul_pow C _ 2
    calc ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2)
        ≤ ENNReal.ofReal
            (C ^ 2 * ((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal
            (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg C)
  calc ∫⁻ y, ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric s) x y).toReal) ^ 2)
        ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M)
      ≤ ∫⁻ y, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
          ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (C ^ 2) *
          ∫⁻ y, ENNReal.ofReal
            (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
            ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hs hst.le : Measure M) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top



omit [CompleteSpace E] [IsManifold I 1 M] [CompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] in
/-- **Integral-level comparison of Riemannian volume measures.**  If the metric `g` is dominated by
`Q` times the metric `h` as quadratic forms, then the integral of `f ≥ 0` against `dg` is at most
`sqrt (Q ^ n)` times its integral against `dh` (layer cake plus the set-wise volume comparison
`riemannianVolumeMeasure_apply_le_of_inner_le_on`). -/
theorem lintegral_ofReal_le_mul_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    (hcomp : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ Q * h.inner x v v)
    (f : M → Real) (hf : Measurable f) (hfnn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure (I := I) (M := M) h) := by
  have hfnn' : 0 ≤ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] f :=
    Filter.Eventually.of_forall hfnn
  have hfnn'' : 0 ≤ᵐ[riemannianVolumeMeasure (I := I) (M := M) h] f :=
    Filter.Eventually.of_forall hfnn
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g)
      = ∫⁻ t in Set.Ioi 0,
          riemannianVolumeMeasure (I := I) (M := M) g {a : M | t < f a} :=
        lintegral_eq_lintegral_meas_lt _ hfnn' hf.aemeasurable
    _ ≤ ∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
            riemannianVolumeMeasure (I := I) (M := M) h {a : M | t < f a} := by
        refine lintegral_mono fun t => ?_
        exact riemannianVolumeMeasure_apply_le_of_inner_le_on (I := I) (M := M)
          (A := {a : M | t < f a}) h g (measurableSet_lt measurable_const hf) hQ
          (fun x _ v => hcomp x v)
    _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
          ∫⁻ t in Set.Ioi 0,
            riemannianVolumeMeasure (I := I) (M := M) h {a : M | t < f a} :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
          ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure (I := I) (M := M) h) := by
        rw [lintegral_eq_lintegral_meas_lt _ hfnn'' hf.aemeasurable]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] in
/-- **Dimension zero.**  If the model space `E` is a subsingleton then every tangent space is a
subsingleton, every path has length zero, and hence every Riemannian distance vanishes. -/
theorem riemannianEDistOf_eq_zero_of_subsingleton [Subsingleton E]
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y = 0 := by
  have htop : riemannianEDistOf (I := I) g x y ≠ ⊤ := riemannianEDistOf_ne_top g x y
  obtain ⟨γ, hγ0, hγ1, hγ, -⟩ :=
    exists_lt_of_edistOf_lt (I := I) g (r := ⊤) (lt_top_iff_ne_top.mpr htop)
  have hzero : metricPathELength (I := I) g γ 0 1 = 0 := by
    rw [metricPathELength_eq]
    have h0 : ∀ t : Real, g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1) = 0 := by
      intro t
      have hsub : Subsingleton (TangentSpace I (γ t)) := ‹Subsingleton E›
      rw [Subsingleton.elim (mfderiv% γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) 0]
      simp
    simp only [h0, Real.sqrt_zero, ENNReal.ofReal_zero, lintegral_zero]
  rw [← hγ0, ← hγ1]
  exact le_antisymm (hzero ▸ edistOf_le_metricPathELength g zero_le_one hγ) (by simp)


omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **Dimension zero: both variances vanish.**  In the metric space induced by any Riemannian
metric, all distances are zero when the model space is a subsingleton, so the variance of any two
probability measures is zero. -/
theorem variance_eq_zero_of_subsingleton [Subsingleton E]
    (g : SmoothRiemannianMetric I M) (μ ν : ProbabilityMeasure M) :
    letI : MetricSpace M := inducedMetricSpace (I := I) g
    variance μ ν = 0 := by
  let : MetricSpace M := inducedMetricSpace (I := I) g
  have hdist : ∀ x y : M, dist x y = 0 := by
    intro x y
    rw [inducedMetricSpace_dist, riemannianEDistOf_eq_zero_of_subsingleton (E := E) g x y]
    rfl
  have hker : ∀ x y : M, distSqKernel x y = 0 := by
    intro x y
    simp [distSqKernel, hdist x y]
  simp only [variance, hker, lintegral_zero]

omit [BoundarylessManifold I M] in
/-- **The terminal limit of the variance**: for every `δ > 0`, eventually
`Var_s(ν_{x₁,t₀;s}, ν_{x₂,t₀;s}) ≤ (d_{t₀}(x₁,x₂) + δ)²`. -/
theorem eventually_variance_conjHeatKernelProba_le
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (_hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀, ∀ (hs : s ∈ D.carrier) (hst : s < t₀),
      conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le ≤
        ENNReal.ofReal ((((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) +
          (δ : Real)) ^ 2) := by
  set dR : Real := ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) with hdRdef
  have hdR0 : 0 ≤ dR := ENNReal.toReal_nonneg
  set η : Real := min (1 / 2) (min (Real.log 2) (Real.log (1 + (δ : Real) / (2 * (dR + 1)))))
  have harg : 0 < 1 + (δ : Real) / (2 * (dR + 1)) := by positivity
  have hδpos : (0 : Real) < (δ : Real) := by exact_mod_cast hδ
  have hquot : (0 : Real) < (δ : Real) / (2 * (dR + 1)) := by positivity
  have hη0 : 0 < η :=
    lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num))
      (Real.log_pos (by linarith : (1:Real) < 1 + (δ : Real) / (2 * (dR + 1)))))
  have hηlog : η ≤ Real.log (1 + (δ : Real) / (2 * (dR + 1))) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hηlog2 : η ≤ Real.log 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hexp1 : Real.exp η ≤ 1 + (δ : Real) / (2 * (dR + 1)) := by
    calc Real.exp η ≤ Real.exp (Real.log (1 + (δ : Real) / (2 * (dR + 1)))) :=
          Real.exp_le_exp.mpr hηlog
      _ = 1 + (δ : Real) / (2 * (dR + 1)) := Real.exp_log harg
  have hexp2 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hηlog2
      _ = 2 := Real.exp_log (by norm_num)
  set γ : Real := (δ : Real) ^ 2 / 64 with hγdef
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hsqrtγ : Real.sqrt (Real.exp η * γ) ≤ (δ : Real) / 4 := by
    have h1 : Real.exp η * γ ≤ ((δ : Real) / 4) ^ 2 := by
      rw [hγdef]
      nlinarith [hexp2, sq_nonneg (δ : Real)]
    calc Real.sqrt (Real.exp η * γ) ≤ Real.sqrt (((δ : Real) / 4) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (δ : Real) / 4 := Real.sqrt_sq (by positivity)
  have hexpη' : Real.exp (η / 2) * dR ≤ dR + (δ : Real) / 2 := by
    have h1 : Real.exp (η / 2) ≤ 1 + (δ : Real) / (2 * (dR + 1)) :=
      (Real.exp_le_exp.mpr (by linarith : η / 2 ≤ η)).trans hexp1
    have h2 : (1 + (δ : Real) / (2 * (dR + 1))) * dR ≤ dR + (δ : Real) / 2 := by
      have h4 : (δ : Real) * dR / (2 * (dR + 1)) ≤ (δ : Real) / 2 := by
        rw [div_le_iff₀ (by positivity : (0:Real) < 2 * (dR + 1))]
        nlinarith
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 hdR0) h2
  have hexpη2 : Real.exp (η / 2) ^ 2 = Real.exp η := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hevdist := eventually_edist_comparison (I := I) hD S hS ht₀ hη0
  have hev1 := tendsto_lintegral_riemannianEDistOf_sq (I := I) S K hK hpos hmass x₁ ht₀ hγ0
  have hev2 := tendsto_lintegral_riemannianEDistOf_sq (I := I) S K hK hpos hmass x₂ ht₀ hγ0
  filter_upwards [hevdist, hev1, hev2] with s hdist h1 h2
  intro hsc hst
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  have hdists : ∀ (x x' : M),
      (riemannianEDistOf (I := I) (S.base.metric s) x x').toReal ≤
        Real.exp (η / 2) * (riemannianEDistOf (I := I) (S.base.metric t₀) x x').toReal := by
    intro x x'
    have hfin : riemannianEDistOf (I := I) (S.base.metric t₀) x x' ≠ ⊤ :=
      riemannianEDistOf_ne_top _ _ _
    calc (riemannianEDistOf (I := I) (S.base.metric s) x x').toReal
        ≤ (ENNReal.ofReal (Real.exp (η / 2)) *
            riemannianEDistOf (I := I) (S.base.metric t₀) x x').toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hdist x x').1
      _ = Real.exp (η / 2) * (riemannianEDistOf (I := I) (S.base.metric t₀) x x').toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  -- the two conjugate heat kernel measures
  set ν₁ : ProbabilityMeasure M :=
    conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ hsc hst.le with hν₁
  set ν₂ : ProbabilityMeasure M :=
    conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ hsc hst.le with hν₂
  -- bound on `√Var(ν, δ_x)`
  have hb : ∀ (x : M) (ν : ProbabilityMeasure M), ν = conjHeatKernelProba (I := I) S K hK hpos
        hmass x t₀ s ht₀ hsc hst.le →
      (∫⁻ y, ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
          ∂(ν : Measure M) ≤ ENNReal.ofReal γ) →
      (variance ν (diracProba x)) ^ ((1 : Real) / 2) ≤ ENNReal.ofReal ((δ : Real) / 4) := by
    intro x ν hν hγ
    subst hν
    refine (ENNReal.rpow_le_rpow
      (variance_conjHeatKernelProba_dirac_le (S := S) (K := K) (hK := hK) (hpos := hpos)
        (hmass := hmass) (x := x) (ht₀ := ht₀) (hs := hsc) (hst := hst)
        (C := Real.exp (η / 2)) (Real.exp_pos (η / 2)).le (fun y => hdists x y))
      (by norm_num)).trans ?_
    have hC : ENNReal.ofReal (Real.exp (η / 2) ^ 2) = ENNReal.ofReal (Real.exp η) := by
      rw [hexpη2]
    rw [hC]
    have hmono : ENNReal.ofReal (Real.exp η) *
        ∫⁻ y, ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x y).toReal) ^ 2)
          ∂(conjHeatKernelProba (I := I) S K hK hpos hmass x t₀ s ht₀ hsc hst.le : Measure M) ≤
        ENNReal.ofReal (Real.exp η) * ENNReal.ofReal γ :=
      mul_le_mul_of_nonneg_left hγ (by positivity)
    refine (ENNReal.rpow_le_rpow hmono (by norm_num)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos η).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal hsqrtγ
  have hb1 := hb x₁ ν₁ hν₁ (h1 hsc hst)
  have hb3 : (variance ν₂ (diracProba x₂)) ^ ((1 : Real) / 2) ≤ ENNReal.ofReal ((δ : Real) / 4) :=
    hb x₂ ν₂ hν₂ (h2 hsc hst)
  -- bound on `√Var(δ_{x₁}, δ_{x₂})`
  have hb2 : (variance (diracProba x₁) (diracProba x₂)) ^ ((1 : Real) / 2) ≤
      ENNReal.ofReal (dR + (δ : Real) / 2) := by
    have hEq : variance (diracProba x₁) (diracProba x₂) =
        ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric s) x₁ x₂).toReal) ^ 2) := by
      rw [variance_dirac, distSqKernel, inducedMetricSpace_dist]
    have hsq : (((riemannianEDistOf (I := I) (S.base.metric s) x₁ x₂).toReal) ^ 2) ^
        ((1 : Real) / 2) = (riemannianEDistOf (I := I) (S.base.metric s) x₁ x₂).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    rw [hEq]
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0:Real) ≤ 1 / 2)]
    rw [hsq]
    exact ENNReal.ofReal_le_ofReal (le_trans (hdists x₁ x₂) hexpη')
  -- combine with the triangle inequality for `√Var`
  have htri : (variance ν₁ ν₂) ^ ((1 : Real) / 2) ≤ ENNReal.ofReal (dR + (δ : Real)) := by
    have ht1 := sqrt_variance_triangle ν₁ (diracProba x₁) ν₂
    have ht2 := sqrt_variance_triangle (diracProba x₁) (diracProba x₂) ν₂
    have ht2' : (variance (diracProba x₁) ν₂) ^ ((1 : Real) / 2) ≤
        ENNReal.ofReal (dR + (δ : Real) / 2) + ENNReal.ofReal ((δ : Real) / 4) := by
      refine ht2.trans ?_
      gcongr
      rw [variance_comm]
      exact hb3
    calc (variance ν₁ ν₂) ^ ((1 : Real) / 2)
        ≤ (variance ν₁ (diracProba x₁)) ^ ((1 : Real) / 2) +
            (variance (diracProba x₁) ν₂) ^ ((1 : Real) / 2) := ht1
      _ ≤ ENNReal.ofReal ((δ : Real) / 4) +
            (ENNReal.ofReal (dR + (δ : Real) / 2) + ENNReal.ofReal ((δ : Real) / 4)) := by
          gcongr
      _ = ENNReal.ofReal ((δ : Real) / 4 + (dR + (δ : Real) / 2 + (δ : Real) / 4)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (dR + (δ : Real)) := by
          congr 1
          ring
  -- square
  have hsq : variance ν₁ ν₂ ≤ ENNReal.ofReal ((dR + (δ : Real)) ^ 2) := by
    have h2 : ((variance ν₁ ν₂) ^ ((1 : Real) / 2)) ^ (2 : ℕ) = variance ν₁ ν₂ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h1 : variance ν₁ ν₂ ≤ (ENNReal.ofReal (dR + (δ : Real))) ^ (2 : ℕ) := by
      calc variance ν₁ ν₂ = ((variance ν₁ ν₂) ^ ((1 : Real) / 2)) ^ (2 : ℕ) := h2.symm
        _ ≤ (ENNReal.ofReal (dR + (δ : Real))) ^ (2 : ℕ) := by
            rw [pow_two, pow_two]
            exact mul_le_mul htri htri (by positivity) (by positivity)
    calc variance ν₁ ν₂ ≤ (ENNReal.ofReal (dR + (δ : Real))) ^ (2 : ℕ) := h1
      _ = ENNReal.ofReal ((dR + (δ : Real)) ^ 2) := by
          rw [ENNReal.ofReal_pow (by positivity)]
  simpa only [hdRdef] using hsq


omit [BoundarylessManifold I M] in
/-- **The terminal limit of the variance** in the form used by the deduction of Corollary 3.8
from Corollary 3.7, with the `H_n` correction. -/
theorem conjHeatKernelVarianceTerminalLimit
    (hHn : 0 ≤ bamlerHn (Module.finrank ℝ E)) :
    ConjHeatKernelVarianceTerminalLimit (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x₁ x₂ t₀ ht₀ ε hε
  set dR : Real := ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) with hdRdef
  have hdR0 : 0 ≤ dR := ENNReal.toReal_nonneg
  have hεpos : (0 : Real) < (ε : Real) := by exact_mod_cast hε
  set δ : ℝ≥0 := ⟨min (1 / 2) ((ε : Real) / (16 * (dR + 1))), by positivity⟩
  have hδle : (δ : Real) ≤ 1 / 2 := min_le_left _ _
  have hδle2 : (δ : Real) ≤ (ε : Real) / (16 * (dR + 1)) := min_le_right _ _
  have hδpos : 0 < δ := by
    rw [← NNReal.coe_pos]
    change (0 : Real) < min (1 / 2) ((ε : Real) / (16 * (dR + 1)))
    exact lt_min (by norm_num) (by positivity)
  have hsq : (dR + (δ : Real)) ^ 2 ≤ dR ^ 2 + (ε : Real) / 2 := by
    have h1 : 0 < dR + 1 := by linarith
    have h2 : (δ : Real) * (dR + 1) ≤ (ε : Real) / 16 := by
      calc (δ : Real) * (dR + 1) ≤ (ε : Real) / (16 * (dR + 1)) * (dR + 1) := by
            exact mul_le_mul_of_nonneg_right hδle2 (by linarith)
        _ = (ε : Real) / 16 := by field_simp
    have h3 : (δ : Real) ^ 2 ≤ (δ : Real) * (1 / 2) := by nlinarith
    have h4 : (δ : Real) ≤ 1 := by linarith
    nlinarith [sq_nonneg ((δ:Real) - 0)]
  have hev := eventually_variance_conjHeatKernelProba_le (I := I) hD S hS K hK hsm hpos hmass
    x₁ x₂ ht₀ hδpos
  filter_upwards [hev] with s hs
  intro hsc hst
  refine (hs hsc hst).trans ?_
  have hH : 0 ≤ bamlerHn (Module.finrank ℝ E) * (t₀ - s) := mul_nonneg hHn (by linarith)
  have hε2 : ENNReal.ofReal ((ε : Real) / 2) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal ((dR + (δ : Real)) ^ 2)
      ≤ ENNReal.ofReal (dR ^ 2 + (ε : Real) / 2) := ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (dR ^ 2) + ENNReal.ofReal ((ε : Real) / 2) :=
        ENNReal.ofReal_add (sq_nonneg dR) (by positivity)
    _ ≤ ENNReal.ofReal (dR ^ 2) + (ε : ℝ≥0∞) := by gcongr
    _ ≤ ENNReal.ofReal (dR ^ 2 + bamlerHn (Module.finrank ℝ E) * (t₀ - s)) + (ε : ℝ≥0∞) := by
        gcongr
        exact le_add_of_nonneg_right hH


/-- **Corollary 3.8 for regular times.**  If `t < t₀` is a regular time of the genuine interval
`D`, then Corollary 3.7 applied to the conjugate heat densities `s ↦ K(x_i, t₀; ·, s)` on
`[t, t₀)` and the terminal limit `ConjHeatKernelVarianceTerminalLimit` give
`Var_t(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d²_{t₀}(x₁, x₂) + H_n (t₀ - t)`. -/
theorem variance_conjHeatKernelProba_le_of_regular
    (h37 : BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M))
    (hHn : 0 ≤ bamlerHn (Module.finrank ℝ E))
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ t : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier)
    (hreg : t ∈ D.regular) (hle : t ≤ t₀) (hlt : t < t₀) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle ≤
      ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
        bamlerHn (Module.finrank ℝ E) * (t₀ - t)) := by
  have hsub : Set.Ico t t₀ ⊆ D.carrier :=
    fun s hs => hD.ordConnected.out ht ht₀ ⟨hs.1, hs.2.le⟩
  have hd₁ := isConjHeatDensityOn_conjHeatKernel (I := I) hD S K hK hsm hpos hmass x₁ ht₀ ht
    hreg hle
  have hd₂ := isConjHeatDensityOn_conjHeatKernel (I := I) hD S K hK hsm hpos hmass x₂ ht₀ ht
    hreg hle
  have key : ∀ t₂ (ht₂ : t₂ ∈ Set.Ico t t₀),
      conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle ≤
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t₂ ht₀ (hsub ht₂) ht₂.2.le +
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t)) := by
    intro t₂ ht₂
    have htJ : t ∈ Set.Ico t t₀ := by
      have h : t ≤ t ∧ t < t₀ := ⟨le_rfl, hlt⟩
      exact h
    have ht₂J : t₂ ∈ Set.Ico t t₀ := ht₂
    have happ := h37 D hD S hS (Set.Ico t t₀) hsub (fun s y => K x₁ t₀ y s)
      (fun s y => K x₂ t₀ y s) hd₁ hd₂ t htJ t₂ ht₂J ht₂.1
    rw [volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
        ht₀ ht hlt (hd₁.isProbability t ⟨le_rfl, hlt⟩),
      volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
        ht₀ ht hlt (hd₂.isProbability t ⟨le_rfl, hlt⟩),
      volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
        ht₀ (hsub ht₂) ht₂.2 (hd₁.isProbability t₂ ht₂),
      volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
        ht₀ (hsub ht₂) ht₂.2 (hd₂.isProbability t₂ ht₂)] at happ
    exact happ
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro δ hδ _
  have hlimδ := (conjHeatKernelVarianceTerminalLimit (I := I) hHn) D hD S hS K hK hsm hpos hmass
    x₁ x₂ t₀ ht₀ δ hδ
  have hev : ∀ᶠ t₂ : Real in 𝓝[Set.Ico t t₀] t₀,
      ∀ (h1 : t₂ ∈ D.carrier) (h2 : t₂ < t₀),
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t₂ ht₀ h1 h2.le ≤
          ENNReal.ofReal
              (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (t₀ - t₂)) +
            (δ : ℝ≥0∞) := by
    have hmono : Set.Ico t t₀ ⊆ D.carrier ∩ Set.Iio t₀ := fun s hs => ⟨hsub hs, hs.2⟩
    exact hlimδ.filter_mono (nhdsWithin_mono t₀ hmono)
  have hmain : ∀ᶠ t₂ : Real in 𝓝[Set.Ico t t₀] t₀,
      conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle ≤
        ENNReal.ofReal
            (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
              bamlerHn (Module.finrank ℝ E) * (t₀ - t)) + (δ : ℝ≥0∞) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t₂ h1 ht₂
    calc
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle ≤
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t₂ ht₀ (hsub ht₂) ht₂.2.le +
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t)) := key t₂ ht₂
    _ ≤ (ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t₂)) + (δ : ℝ≥0∞)) +
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t)) := by
      gcongr
      exact h1 (hsub ht₂) ht₂.2
    _ = ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t₂) +
            bamlerHn (Module.finrank ℝ E) * (t₂ - t)) + (δ : ℝ≥0∞) := by
      have hA : (0 : ℝ) ≤ ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
          bamlerHn (Module.finrank ℝ E) * (t₀ - t₂) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hHn (by linarith [ht₂.2]))
      have hB : (0 : ℝ) ≤ bamlerHn (Module.finrank ℝ E) * (t₂ - t) :=
        mul_nonneg hHn (by linarith [ht₂.1])
      rw [add_right_comm (ENNReal.ofReal _) (δ : ℝ≥0∞) (ENNReal.ofReal _),
        ← ENNReal.ofReal_add hA hB,
        show ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
              bamlerHn (Module.finrank ℝ E) * (t₀ - t₂) +
              bamlerHn (Module.finrank ℝ E) * (t₂ - t) =
            ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
              bamlerHn (Module.finrank ℝ E) * (t₀ - t) from by ring]
    _ = ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t)) + (δ : ℝ≥0∞) := by
      rw [show
        ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t₂) +
            bamlerHn (Module.finrank ℝ E) * (t₂ - t) =
          ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t) from by ring]
    _ ≤ ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t₀ - t)) + δ := le_rfl
  have hNeBot : NeBot (𝓝[Set.Ico t t₀] t₀) := by
    refine nhdsWithin_neBot.mpr ?_
    intro u hu
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
    have hx : max t (t₀ - ε / 2) < t₀ := max_lt hlt (by linarith)
    refine ⟨max t (t₀ - ε / 2), hball ?_, le_max_left t (t₀ - ε / 2), hx⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right t (t₀ - ε / 2), hε]
    · linarith
  have hinst : NeBot (𝓝[Set.Ico t t₀] t₀) := hNeBot
  obtain ⟨t₂, ht₂⟩ := hmain.exists
  exact ht₂

/-- **Corollary 3.7 for interior pairs at an arbitrary carrier time.**  For any carrier time
`t < t₀` — in particular for a non-regular `t`, such as a left endpoint of `D.carrier`, where
`IsConjHeatDensityOn` is not available on `Set.Ico t t₀` — the variance is monotone on the open
interval `(t, t₀)`: for `t < s₁ ≤ s₂ < t₀` one has
`Var_{s₁} ≤ Var_{s₂} + H_n (s₂ - s₁)`. -/
theorem variance_monotone_Ioo
    (h37 : BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M))
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ t s₁ s₂ : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier)
    (hlt : t < t₀) (h₁ : s₁ ∈ Set.Ioo t t₀) (h₂ : s₂ ∈ Set.Ioo t t₀) (hle : s₁ ≤ s₂) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s₁ ht₀
        (hD.ordConnected.out ht ht₀ ⟨h₁.1.le, h₁.2.le⟩) h₁.2.le ≤
      conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s₂ ht₀
        (hD.ordConnected.out ht ht₀ ⟨h₂.1.le, h₂.2.le⟩) h₂.2.le +
        ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s₂ - s₁)) := by
  have hsub : Set.Ioo t t₀ ⊆ D.carrier := fun s hs =>
    hD.ordConnected.out ht ht₀ ⟨hs.1.le, hs.2.le⟩
  have hd₁ := isConjHeatDensityOn_conjHeatKernel_Ioo (I := I) hD S K hK hsm hpos hmass x₁ ht₀ ht
    hlt.le
  have hd₂ := isConjHeatDensityOn_conjHeatKernel_Ioo (I := I) hD S K hK hsm hpos hmass x₂ ht₀ ht
    hlt.le
  have happ := h37 D hD S hS (Set.Ioo t t₀) hsub (fun s y => K x₁ t₀ y s) (fun s y => K x₂ t₀ y s)
    hd₁ hd₂ s₁ h₁ s₂ h₂ hle
  rw [volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
      ht₀ (hsub h₁) h₁.2 (hd₁.isProbability s₁ h₁),
    volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
      ht₀ (hsub h₁) h₁.2 (hd₂.isProbability s₁ h₁),
    volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
      ht₀ (hsub h₂) h₂.2 (hd₁.isProbability s₂ h₂),
    volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
      ht₀ (hsub h₂) h₂.2 (hd₂.isProbability s₂ h₂)] at happ
  exact happ

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Real form of the volume comparison.**  For a continuous nonnegative `f` and metrics with
`g ≤ Q h` as quadratic forms, `∫ f dg ≤ sqrt (Q ^ n) * ∫ f dh`. -/
theorem integral_le_mul_integral_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    (hcomp : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ Q * h.inner x v v)
    (f : M → Real) (hf : Continuous f) (hfnn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      Real.sqrt (Q ^ Module.finrank ℝ E) *
        ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) h) := by
  have hg : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hh : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) h
  have hintg : Integrable f (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have inth : Integrable f (riemannianVolumeMeasure (I := I) (M := M) h) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 := lintegral_ofReal_le_mul_of_inner_le (I := I) (M := M) g h hQ hcomp
      f hf.measurable hfnn
  rw [← ofReal_integral_eq_lintegral_ofReal hintg (Filter.Eventually.of_forall hfnn),
    ← ofReal_integral_eq_lintegral_ofReal inth (Filter.Eventually.of_forall hfnn)] at h1
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h1
  have hnn : (0 : Real) ≤ ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) h) :=
    integral_nonneg hfnn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1


omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M] [ConnectedSpace M] in
/-- **Difference of integrals against two comparable volume measures.**  For nonnegative continuous
`f` and metrics with `g ≤ Q h` and `h ≤ Q g` (`Q ≥ 1`), the integrals against `dg` and `dh` differ
by at most `(sqrt (Q ^ n) - 1) * sqrt (Q ^ n)` times the integral against `dh`. -/
theorem abs_integral_sub_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 1 ≤ Q)
    (hgh : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ Q * h.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ Q * g.inner x v v)
    (f : M → Real) (hf : Continuous f) (hfnn : ∀ x, 0 ≤ f x) :
    |∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) -
        ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) h)| ≤
      (Real.sqrt (Q ^ Module.finrank ℝ E) - 1) * Real.sqrt (Q ^ Module.finrank ℝ E) *
        ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) h) := by
  have hQ0 : (0 : Real) < Q := lt_of_lt_of_le zero_lt_one hQ
  have hC1 : (1 : Real) ≤ Real.sqrt (Q ^ Module.finrank ℝ E) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ hQ)
  set C : Real := Real.sqrt (Q ^ Module.finrank ℝ E) with hCdef
  set A : Real := ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) with hAdef
  set B : Real := ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) h) with hBdef
  have h1 : A ≤ C * B :=
    integral_le_mul_integral_of_inner_le (I := I) (M := M) g h hQ0 hgh f hf hfnn
  have h2 : B ≤ C * A :=
    integral_le_mul_integral_of_inner_le (I := I) (M := M) h g hQ0 hhg f hf hfnn
  have hCn : 0 ≤ C - 1 := by linarith
  have hB0 : 0 ≤ B := integral_nonneg hfnn
  have hA : A - B ≤ (C - 1) * C * B := by
    have h1' : A - B ≤ (C - 1) * B := by
      have hring : C * B - B = (C - 1) * B := by ring
      linarith
    have hCB : B ≤ C * B := by nlinarith
    have hstep : (C - 1) * B ≤ (C - 1) * (C * B) := mul_le_mul_of_nonneg_left hCB hCn
    have he : (C - 1) * (C * B) = (C - 1) * C * B := by ring
    linarith
  have hB : B - A ≤ (C - 1) * C * B := by
    have h2' : B - A ≤ (C - 1) * A := by
      have hring : C * A - A = (C - 1) * A := by ring
      linarith
    have hstep : (C - 1) * A ≤ (C - 1) * (C * B) := mul_le_mul_of_nonneg_left h1 hCn
    have he : (C - 1) * (C * B) = (C - 1) * C * B := by ring
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hA, hB⟩


omit [BoundarylessManifold I M] in
/-- **Weak convergence of the conjugate heat kernel measures at an interior evaluation time.**
For `t < t₁ < t₀` in the carrier, as `s ↓ t` within `D.carrier ∩ (t, t₁)` the measures
`ν_{x,t₀;s} = K(x,t₀;·,s) dg_s` converge against continuous nonnegative test functions `ψ` to
`ν_{x,t₀;t}`. -/
theorem tendsto_integral_conjHeatKernelMeasure
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K)
    {t₀ t t₁ : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier) (htt₀ : t < t₀) (htt₁ : t < t₁)
    (ht₁ : t₁ ∈ D.carrier) (ht₁t₀ : t₁ < t₀) (x : M)
    (ψ : M → Real) (hψ : Continuous ψ) (hψ0 : ∀ y, 0 ≤ ψ y) :
    Tendsto (fun s : Real => ∫ y, ψ y ∂conjHeatKernelMeasure (I := I) S K x t₀ s)
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝 (∫ y, ψ y ∂conjHeatKernelMeasure (I := I) S K x t₀ t)) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
  obtain ⟨B, hBψ⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_bound_of_continuousOn hψ.continuousOn
  have hB : (0 : Real) ≤ B :=
    le_trans (norm_nonneg _) (hBψ (Classical.arbitrary M) (Set.mem_univ _))
  have hBψ' : ∀ y : M, |ψ y| ≤ B := fun y => hBψ y (Set.mem_univ y)
  have hKcontOn : ContinuousOn (fun q : Real × M => K x t₀ q.2 q.1)
      ((D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M)) := hsm.jointCont_right x t₀ ht₀
  have hsub : (Set.Icc t t₁) ×ˢ (Set.univ : Set M) ⊆
      (D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M) := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    exact ⟨⟨hD.ordConnected.out ht ht₁ hs, lt_of_le_of_lt hs.2 ht₁t₀⟩, Set.mem_univ y⟩
  obtain ⟨Mk, hMkbound⟩ :=
    ((isCompact_Icc (a := t) (b := t₁)).prod isCompact_univ).exists_bound_of_continuousOn
      (hKcontOn.mono hsub)
  have hval : ∫ y, ψ y ∂conjHeatKernelMeasure (I := I) S K x t₀ t =
      ∫ y, ψ y * K x t₀ y t ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) :=
    integral_conjHeatKernelMeasure_of_lt (I := I) S K htt₀
      (hK.sliceSmooth_right x t₀ ht₀ t ht htt₀).continuous
      (fun y => (hpos x t₀ ht₀ y t ht htt₀).le) ψ
  have hKtend : ∀ y : M,
      Tendsto (fun s : Real => K x t₀ y s) (𝓝[D.carrier ∩ Set.Iio t₀] t) (𝓝 (K x t₀ y t)) := by
    intro y
    have hcurve : Tendsto (fun s : Real => (s, y)) (𝓝[D.carrier ∩ Set.Iio t₀] t)
        (𝓝[(D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M)] (t, y)) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact tendsto_id.prodMk tendsto_const_nhds
    have hmem : (t, y) ∈ (D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M) :=
      ⟨⟨ht, htt₀⟩, Set.mem_univ y⟩
    have hcw : Tendsto (fun q : Real × M => K x t₀ q.2 q.1)
        (𝓝[((D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M))] (t, y)) (𝓝 (K x t₀ y t)) :=
      hKcontOn (t, y) hmem
    have hres := hcw.comp hcurve
    exact hres
  have hKtend' : ∀ y : M, Tendsto (fun s : Real => K x t₀ y s)
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t) (𝓝 (K x t₀ y t)) := fun y =>
    (hKtend y).mono_left (nhdsWithin_mono _ (fun s hs => ⟨hs.1.1, lt_trans hs.2 ht₁t₀⟩))
  have hslice : ∀ s : Real, s ∈ D.carrier → s < t₀ →
      Continuous (fun y : M => ψ y * K x t₀ y s) := fun s hs hst =>
    hψ.mul (hK.sliceSmooth_right x t₀ ht₀ s hs hst).continuous
  -- first dominated-convergence limit, against the fixed measure at time `t`
  have hdc : Tendsto (fun s : Real => ∫ y, ψ y * K x t₀ y s
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝 (∫ y, ψ y * K x t₀ y t
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * Mk) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hslice s hs.1.1 (lt_trans hs.2 ht₁t₀)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBψ' y)
        (hMkbound ⟨s, y⟩ ⟨⟨hs.1.2.le, hs.2.le⟩, Set.mem_univ y⟩) (abs_nonneg _) hB
    · exact MeasureTheory.integrable_const _
    · filter_upwards with y
      simpa only [mul_comm] using (hKtend' y).const_mul (ψ y)
  -- second: the absolute differences tend to zero
  have habs : Tendsto (fun s : Real => ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t) (𝓝 0) := by
    have hmeas : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
        AEStronglyMeasurable (fun y => |ψ y * K x t₀ y s - ψ y * K x t₀ y t|)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((hψ.mul (hK.sliceSmooth_right x t₀ ht₀ s hs.1.1 (lt_trans hs.2 ht₁t₀)).continuous).sub
        (hψ.mul (hK.sliceSmooth_right x t₀ ht₀ t ht htt₀).continuous)).abs.aestronglyMeasurable
    have hbound : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
        ∀ᵐ y ∂(riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)),
          ‖|ψ y * K x t₀ y s - ψ y * K x t₀ y t|‖ ≤ 2 * (B * Mk) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards with y
      have h1 : |ψ y * K x t₀ y s| ≤ B * Mk := by
        rw [abs_mul]
        exact mul_le_mul (hBψ' y)
          (hMkbound ⟨s, y⟩ ⟨⟨hs.1.2.le, hs.2.le⟩, Set.mem_univ y⟩) (abs_nonneg _) hB
      have h2 : |ψ y * K x t₀ y t| ≤ B * Mk := by
        rw [abs_mul]
        exact mul_le_mul (hBψ' y)
          (hMkbound ⟨t, y⟩ ⟨⟨le_rfl, htt₁.le⟩, Set.mem_univ y⟩) (abs_nonneg _) hB
      rw [Real.norm_eq_abs, abs_abs]
      calc |ψ y * K x t₀ y s - ψ y * K x t₀ y t| ≤
            |ψ y * K x t₀ y s| + |ψ y * K x t₀ y t| := abs_sub _ _
        _ ≤ B * Mk + B * Mk := by linarith
        _ = 2 * (B * Mk) := by ring
    have hlim : ∀ᵐ y ∂(riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)),
        Tendsto (fun s : Real => |ψ y * K x t₀ y s - ψ y * K x t₀ y t|)
          (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t) (𝓝 0) := by
      filter_upwards with y
      have h := ((hKtend' y).sub (tendsto_const_nhds (x := K x t₀ y t))).const_mul (ψ y)
      have h0 : ψ y * (K x t₀ y t - K x t₀ y t) = 0 := by ring
      rw [h0] at h
      have h2 := h.abs
      simpa only [abs_zero, mul_sub] using h2
    have hres := tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * (B * Mk)) hmeas hbound (MeasureTheory.integrable_const _) hlim
    simpa using hres
  -- choose `ε` so that the volume comparison is sharp enough
  have hCcont : Tendsto (fun ε : Real => Real.sqrt (Real.exp ε ^ Module.finrank ℝ E))
      (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun ε : Real => Real.sqrt (Real.exp ε ^ Module.finrank ℝ E)) := by
      fun_prop
    simpa using hc.tendsto 0
  set A : Real := ∫ y, ψ y * K x t₀ y t
    ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) with hAdef
  have hAnn : 0 ≤ A := by
    rw [hAdef]
    exact integral_nonneg (fun y => mul_nonneg (hψ0 y) (hpos x t₀ ht₀ y t ht htt₀).le)
  refine Metric.tendsto_nhds.mpr (fun η hη => ?_)
  have hchoose : ∀ᶠ ε : Real in 𝓝[>] (0 : Real),
      (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) * (|A| + 1) ≤ η / 4 := by
    have h2 : Tendsto (fun ε : Real => (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) * (|A| + 1)) (𝓝 0) (𝓝 0) := by
      have hsub : Tendsto (fun ε : Real => Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1)
          (𝓝 0) (𝓝 (1 - 1)) := hCcont.sub (tendsto_const_nhds (x := (1 : Real)))
      have h := (hsub.mul hCcont).mul (tendsto_const_nhds (x := |A| + 1))
      simpa using h
    exact (h2.eventually (eventually_le_nhds (by linarith : (0 : Real) < η / 4))).filter_mono
      nhdsWithin_le_nhds
  have hposmem : ∀ᶠ ε : Real in 𝓝[>] (0 : Real), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε2, hεpos⟩ := (hchoose.and hposmem).exists
  have hexp1 : (1 : Real) ≤ Real.exp ε := Real.one_le_exp hεpos.le
  have hC1 : (1 : Real) ≤ Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ hexp1)
  have hcomp : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
      ∀ (p : M) (v : TangentSpace I p),
        (S.base.metric s).inner p v v ≤ Real.exp ε * (S.base.metric t).inner p v v ∧
          (S.base.metric t).inner p v v ≤ Real.exp ε * (S.base.metric s).inner p v v := by
    have h := (eventually_inner_comparison_above (I := I) hD S hS ht ht₁ htt₁ hεpos).filter_mono
      (nhdsWithin_mono _ (fun s hs => (⟨hs.1.2.le, hs.2.le⟩ : s ∈ Set.Icc t t₁)) :
        𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t ≤ 𝓝[Set.Icc t t₁] t)
    filter_upwards [h] with s hs p v
    refine ⟨(hs p v).2, ?_⟩
    have h1 := (hs p v).1
    have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (S.base.metric t).inner p v v =
        (Real.exp ε * Real.exp (-ε)) * (S.base.metric t).inner p v v := by rw [hexp, one_mul]
      _ = Real.exp ε * (Real.exp (-ε) * (S.base.metric t).inner p v v) := by ring
      _ ≤ Real.exp ε * (S.base.metric s).inner p v v :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
  have hsmall : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
      Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) *
        ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) ≤ η / 4 := by
    have h := habs.const_mul (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E))
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds (by linarith : (0 : Real) < η / 4))
  have hevent : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
      ∫ y, ψ y ∂conjHeatKernelMeasure (I := I) S K x t₀ s =
        ∫ y, ψ y * K x t₀ y s
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact integral_conjHeatKernelMeasure_of_lt (I := I) S K (lt_trans hs.2 ht₁t₀)
      (hK.sliceSmooth_right x t₀ ht₀ s hs.1.1 (lt_trans hs.2 ht₁t₀)).continuous
      (fun y => (hpos x t₀ ht₀ y s hs.1.1 (lt_trans hs.2 ht₁t₀)).le) ψ
  filter_upwards [self_mem_nhdsWithin, hevent, hcomp, hsmall] with s hs_mem hs_int hs_comp hs_small
  rw [hs_int, hval, Real.dist_eq]
  set C : Real := Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) with hCdef
  set As : Real := ∫ y, ψ y * K x t₀ y s
    ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) with hAsdef
  set Bs : Real := ∫ y, ψ y * K x t₀ y t
    ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) with hBsdef
  have h1 : |As - Bs| ≤ C * ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by
    let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric s)
    have hsub : As - Bs = ∫ y, (ψ y * K x t₀ y s - ψ y * K x t₀ y t)
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
      rw [hAsdef, hBsdef, ← integral_sub]
      · exact (hslice s hs_mem.1.1 (lt_trans hs_mem.2 ht₁t₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (hslice t ht htt₀).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hcabs : Continuous (fun y => |ψ y * K x t₀ y s - ψ y * K x t₀ y t|) :=
      ((hslice s hs_mem.1.1 (lt_trans hs_mem.2 ht₁t₀)).sub (hslice t ht htt₀)).abs
    calc |As - Bs| = |∫ y, (ψ y * K x t₀ y s - ψ y * K x t₀ y t)
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)| := by rw [hsub]
      _ ≤ ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
            ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) *
            ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
              ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) :=
          integral_le_mul_integral_of_inner_le (I := I) (M := M) (S.base.metric s)
            (S.base.metric t) (Real.exp_pos ε) (fun p v => (hs_comp p v).1)
            (fun y => |ψ y * K x t₀ y s - ψ y * K x t₀ y t|) hcabs (fun y => abs_nonneg _)
      _ = C * ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
              ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by rw [hCdef]
  have h2 : |Bs - A| ≤ (C - 1) * C * (|A| + 1) := by
    have hb := abs_integral_sub_le_of_inner_le (I := I) (M := M) (S.base.metric s)
      (S.base.metric t) hexp1 (fun p v => (hs_comp p v).1) (fun p v => (hs_comp p v).2)
      (fun y => ψ y * K x t₀ y t) (hψ.mul (hK.sliceSmooth_right x t₀ ht₀ t ht htt₀).continuous)
      (fun y => mul_nonneg (hψ0 y) (hpos x t₀ ht₀ y t ht htt₀).le)
    rw [hBsdef, hAdef]
    refine hb.trans ?_
    have h3 : (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) * A ≤
        (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1) *
          Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) * (|A| + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [hC1] : (0:Real) ≤
        (Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) - 1) *
          Real.sqrt (Real.exp ε ^ Module.finrank ℝ E))
      linarith [le_abs_self A]
    exact h3
  have htri : |As - A| ≤ |As - Bs| + |Bs - A| := by
    have h : As - A = (As - Bs) + (Bs - A) := by ring
    rw [h]; exact abs_add_le _ _
  have hAs' : C = Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) := hCdef
  have hfin : |As - A| ≤ η / 4 + η / 4 := by
    have h1' : |As - Bs| ≤ η / 4 := by
      calc |As - Bs| ≤ C * ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
            ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := h1
        _ = Real.sqrt (Real.exp ε ^ Module.finrank ℝ E) *
              ∫ y, |ψ y * K x t₀ y s - ψ y * K x t₀ y t|
                ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by rw [hCdef]
        _ ≤ η / 4 := hs_small
    have h2'' : (C - 1) * C * (|A| + 1) ≤ η / 4 := by
      rw [hCdef]; exact hε2
    linarith
  linarith


omit [BoundarylessManifold I M] in
/-- Unfolding of the variance at time `s` as a double integral of the squared time-`s`
Riemannian distance against the two conjugate heat kernel measures. -/
theorem conjHeatKernelVarianceAt_eq
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ s : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le =
      ∫⁻ y, ∫⁻ z,
          ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ^ 2)
        ∂(conjHeatKernelMeasure (I := I) S K x₂ t₀ s)
        ∂(conjHeatKernelMeasure (I := I) S K x₁ t₀ s) := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  simp only [conjHeatKernelVarianceAt, variance, distSqKernel, conjHeatKernelProba,
    ProbabilityMeasure.coe_mk, inducedMetricSpace_dist]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **Joint continuity of the Riemannian distance** in its two arguments, as a real-valued
function on `M × M`. -/
theorem continuous_riemannianEDistOf_toReal (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : M × M => (riemannianEDistOf (I := I) g p.1 p.2).toReal) := by
  let : MetricSpace M := inducedMetricSpace (I := I) g
  have h : Continuous (fun p : M × M => dist p.1 p.2) := continuous_dist
  simpa only [inducedMetricSpace_dist] using h

omit [CompleteSpace E] [IsManifold I 1 M] [CompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] in
/-- **Volume comparison, `ℝ≥0∞`-valued form.**  For a measurable finite nonnegative `F` and
metrics with `g ≤ Q h` as quadratic forms, `∫⁻ F dg ≤ sqrt (Q ^ n) * ∫⁻ F dh`. -/
theorem lintegral_le_mul_lintegral_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    (hcomp : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ Q * h.inner x v v)
    (F : M → ℝ≥0∞) (hF : Measurable F) (hFfin : ∀ x, F x ≠ ⊤) :
    ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) h) := by
  have key : ∀ x : M, ENNReal.ofReal ((F x).toReal) = F x := fun x =>
    ENNReal.ofReal_toReal (hFfin x)
  simpa only [key] using
    lintegral_ofReal_le_mul_of_inner_le (I := I) (M := M) g h hQ hcomp
      (fun x => (F x).toReal) (ENNReal.measurable_toReal.comp hF) fun x =>
        ENNReal.toReal_nonneg

omit [BoundarylessManifold I M] in
/-- Unfolding of the variance at time `s` as a single integral over `M × M` against the product
of the time-`s` volume measure with itself, with the two heat kernel densities. -/
theorem conjHeatKernelVarianceAt_eq_prod
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ s : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le =
      ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
  rw [conjHeatKernelVarianceAt_eq (I := I) S K hK hpos hmass x₁ x₂ ht₀ hs hst]
  have hf₁ : Measurable (fun y : M => ENNReal.ofReal (K x₁ t₀ y s)) :=
    ENNReal.measurable_ofReal.comp (hK.sliceSmooth_right x₁ t₀ ht₀ s hs hst).continuous.measurable
  have hf₂ : Measurable (fun z : M => ENNReal.ofReal (K x₂ t₀ z s)) :=
    ENNReal.measurable_ofReal.comp (hK.sliceSmooth_right x₂ t₀ ht₀ s hs hst).continuous.measurable
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x₁ t₀ s) :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt => (hpos x' t' ht' y' s' hs' hlt).le) hmass ht₀ hs hst.le
  let _ : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x₂ t₀ s) :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt => (hpos x' t' ht' y' s' hs' hlt).le) hmass ht₀ hs hst.le
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M)
      (S.base.metric s)
  have hcont : Continuous (fun p : M × M =>
      (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2) :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric s)).pow 2
  have hd : Measurable (fun p : M × M =>
      ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  calc ∫⁻ y, ∫⁻ z,
        ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ^ 2)
        ∂(conjHeatKernelMeasure (I := I) S K x₂ t₀ s)
        ∂(conjHeatKernelMeasure (I := I) S K x₁ t₀ s)
      = ∫⁻ p : M × M, ENNReal.ofReal
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)
          ∂((conjHeatKernelMeasure (I := I) S K x₁ t₀ s).prod
            (conjHeatKernelMeasure (I := I) S K x₂ t₀ s)) := by
        rw [MeasureTheory.lintegral_prod _ hd.aemeasurable]
    _ = ∫⁻ p : M × M, ENNReal.ofReal
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)
          ∂(((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
              (fun y => ENNReal.ofReal (K x₁ t₀ y s))).prod
            ((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
              (fun z => ENNReal.ofReal (K x₂ t₀ z s)))) := by
        rw [conjHeatKernelMeasure_of_lt S K x₁ hst, conjHeatKernelMeasure_of_lt S K x₂ hst]
    _ = ∫⁻ p : M × M, ENNReal.ofReal
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)
          ∂(((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
              (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))).withDensity
            (fun p : M × M =>
              ENNReal.ofReal (K x₁ t₀ p.1 s) * ENNReal.ofReal (K x₂ t₀ p.2 s))) := by
        rw [MeasureTheory.prod_withDensity hf₁ hf₂]
    _ = ∫⁻ p : M × M,
          (ENNReal.ofReal (K x₁ t₀ p.1 s) * ENNReal.ofReal (K x₂ t₀ p.2 s)) *
            ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)
          ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
        rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul
          (μ := (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)))
          (f := fun p : M × M =>
            ENNReal.ofReal (K x₁ t₀ p.1 s) * ENNReal.ofReal (K x₂ t₀ p.2 s))
          (g := fun p : M × M =>
            ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
          ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd))]
        all_goals first | exact hd | simp only [Pi.mul_apply]
    _ = ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
          ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
        refine lintegral_congr fun p => ?_
        rw [show K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
              ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2) =
            (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s) *
              ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2) from rfl,
          ENNReal.ofReal_mul (mul_nonneg (hpos x₁ t₀ ht₀ p.1 s hs hst).le
            (hpos x₂ t₀ ht₀ p.2 s hs hst).le),
          ENNReal.ofReal_mul (hpos x₁ t₀ ht₀ p.1 s hs hst).le]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] in
/-- **Pointwise convergence of a heat kernel slice at a carrier time**, tested against the filter
`𝓝[D.carrier ∩ (t, t₁)] t`. -/
theorem tendsto_heatKernel_slice
    {D : RealTimeInterval} (K : M → Real → M → Real → Real)
    (hsm : IsHeatKernelSmooth (I := I) D K) {t₀ t t₁ : Real} (ht₀ : t₀ ∈ D.carrier)
    (ht : t ∈ D.carrier) (htt₁ : t < t₁) (ht₁t₀ : t₁ < t₀) (x y : M) :
    Tendsto (fun s : Real => K x t₀ y s) (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝 (K x t₀ y t)) := by
  have hKcontOn : ContinuousOn (fun q : Real × M => K x t₀ q.2 q.1)
      ((D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M)) := hsm.jointCont_right x t₀ ht₀
  have hcurve : Tendsto (fun s : Real => (s, y)) (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝[(D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M)] (t, y)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    refine Tendsto.prodMk ?_ (tendsto_const_nhds (x := y))
    exact tendsto_id.mono_left (nhdsWithin_mono t (fun s hs =>
      (⟨hs.1.1, lt_trans hs.2 ht₁t₀⟩ : s ∈ D.carrier ∩ Set.Iio t₀)))
  have hmem : (t, y) ∈ (D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M) :=
    ⟨⟨ht, lt_trans htt₁ ht₁t₀⟩, Set.mem_univ y⟩
  have hcw : Tendsto (fun q : Real × M => K x t₀ q.2 q.1)
      (𝓝[((D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M))] (t, y)) (𝓝 (K x t₀ y t)) :=
    hKcontOn (t, y) hmem
  exact hcw.comp hcurve

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- **Pointwise convergence of the time-`s` distances.** -/
theorem tendsto_riemannianEDistOf_toReal
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ t t₁ : Real} (_ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier) (htt₁ : t < t₁)
    (ht₁ : t₁ ∈ D.carrier) (_ht₁t₀ : t₁ < t₀) (y z : M) :
    Tendsto (fun s : Real => (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal)
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝 ((riemannianEDistOf (I := I) (S.base.metric t) y z).toReal)) := by
  set l := 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t with hl
  set dt : Real := (riemannianEDistOf (I := I) (S.base.metric t) y z).toReal with hdt
  refine Metric.tendsto_nhds.mpr (fun η hη => ?_)
  have hdt_nonneg : 0 ≤ dt := ENNReal.toReal_nonneg
  have hdt_ne_top : riemannianEDistOf (I := I) (S.base.metric t) y z ≠ ⊤ :=
    riemannianEDistOf_ne_top (S.base.metric t) y z
  have hcontF : Continuous (fun δ : Real =>
      (Real.sqrt (Real.exp δ) - 1) * (dt + 1)) := by fun_prop
  have hsmall : ∀ᶠ δ : Real in 𝓝 (0 : Real),
      (Real.sqrt (Real.exp δ) - 1) * (dt + 1) < η :=
    hcontF.continuousAt.eventually (Iio_mem_nhds (by simpa using hη))
  have hposmem : ∀ᶠ δ : Real in 𝓝[>] (0 : Real), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδsmall, hδpos⟩ := (hsmall.filter_mono nhdsWithin_le_nhds).and hposmem |>.exists
  have hmono : 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t ≤ 𝓝[Set.Icc t t₁] t :=
    nhdsWithin_mono t (fun s hs => (⟨hs.1.2.le, hs.2.le⟩ : s ∈ Set.Icc t t₁))
  have hcomp := (eventually_inner_comparison_above (I := I) hD S hS ht ht₁ htt₁ hδpos).filter_mono
    hmono
  filter_upwards [hcomp] with s hs
  have hc1 : (1 : Real) ≤ Real.sqrt (Real.exp δ) :=
    Real.one_le_sqrt.mpr (Real.one_le_exp hδpos.le)
  have htoReal : ∀ (g : SmoothRiemannianMetric I M),
      (ENNReal.ofReal (Real.sqrt (Real.exp δ)) * riemannianEDistOf (I := I) g y z).toReal =
        Real.sqrt (Real.exp δ) * (riemannianEDistOf (I := I) g y z).toReal := by
    intro g
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hstep1 : (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ≤
      Real.sqrt (Real.exp δ) * dt := by
    have h1 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
      (g := S.base.metric s) (h := S.base.metric t) (c := Real.exp δ) (Real.exp_pos δ)
      (fun p w => (hs p w).2) y z
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdt_ne_top) h1
    rwa [htoReal] at h2
  have hrev : ∀ (p : M) (w : TangentSpace I p),
      (S.base.metric t).inner p w w ≤ Real.exp δ * (S.base.metric s).inner p w w := by
    intro p w
    have h1 := (hs p w).1
    have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp δ * (Real.exp (-δ) * (S.base.metric t).inner p w w) ≤
        Real.exp δ * (S.base.metric s).inner p w w :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
    rwa [← mul_assoc, hexp, one_mul] at h2
  have hstep2 : dt ≤ Real.sqrt (Real.exp δ) *
      (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal := by
    have h1 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
      (g := S.base.metric t) (h := S.base.metric s) (c := Real.exp δ) (Real.exp_pos δ) hrev y z
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (riemannianEDistOf_ne_top (S.base.metric s) y z)) h1
    rwa [← hdt, htoReal] at h2
  have hds : (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ≤
      Real.sqrt (Real.exp δ) * dt := hstep1
  have hkey : |(riemannianEDistOf (I := I) (S.base.metric s) y z).toReal - dt| ≤
      (Real.sqrt (Real.exp δ) - 1) * (dt + 1) := by
    have hsnn : 0 ≤ (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal :=
      ENNReal.toReal_nonneg
    rw [abs_le]
    constructor
    · nlinarith [hstep2, hstep1, hc1, hdt_nonneg, hsnn]
    · nlinarith [hstep1, hc1, hdt_nonneg]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hkey hδsmall

omit [BoundarylessManifold I M] in
/-- **Dominated convergence of the variance integrands against the fixed time-`t` volume
measure.**  As `s ↓ t`, the integrals of the heat kernel densities against the product of the
time-`t` volume measure with itself converge to the value at `s = t`. -/
theorem tendsto_lintegral_varianceIntegrand
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K) (hpos : IsHeatKernelPositive D K)
    (x₁ x₂ : M) {t₀ t t₁ : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier)
    (htt₁ : t < t₁) (ht₁ : t₁ ∈ D.carrier) (ht₁t₀ : t₁ < t₀) :
    Tendsto (fun s : Real => ∫⁻ p : M × M,
        ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))))
      (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
      (𝓝 (∫⁻ p : M × M,
        ENNReal.ofReal (K x₁ t₀ p.1 t * K x₂ t₀ p.2 t *
          ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))))) := by
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
  -- bounds for the kernel on the time window
  have hKsub : (Set.Icc t t₁) ×ˢ (Set.univ : Set M) ⊆
      (D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M) := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    exact ⟨⟨hD.ordConnected.out ht ht₁ hs, lt_of_le_of_lt hs.2 ht₁t₀⟩, Set.mem_univ y⟩
  obtain ⟨Bk₁, hBk₁⟩ := ((isCompact_Icc (a := t) (b := t₁)).prod isCompact_univ)
    |>.exists_bound_of_continuousOn ((hsm.jointCont_right x₁ t₀ ht₀).mono hKsub)
  obtain ⟨Bk₂, hBk₂⟩ := ((isCompact_Icc (a := t) (b := t₁)).prod isCompact_univ)
    |>.exists_bound_of_continuousOn ((hsm.jointCont_right x₂ t₀ ht₀).mono hKsub)
  -- diameter bound for the time-`t` metric
  obtain ⟨Diam, hDiam⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t)).continuousOn
  have hDiam' : ∀ y z : M, (riemannianEDistOf (I := I) (S.base.metric t) y z).toReal ≤ Diam := by
    intro y z
    have h := hDiam (y, z) (by simp)
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h
  have hDiam0 : 0 ≤ Diam :=
    le_trans ENNReal.toReal_nonneg (hDiam' (Classical.arbitrary M) (Classical.arbitrary M))
  -- the comparison with `exp 1` on the whole window
  have hmono : 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t ≤ 𝓝[Set.Icc t t₁] t :=
    nhdsWithin_mono t (fun s hs => (⟨hs.1.2.le, hs.2.le⟩ : s ∈ Set.Icc t t₁))
  have hcmp1 : ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t,
      ∀ (p : M) (v : TangentSpace I p),
        (S.base.metric s).inner p v v ≤ Real.exp 1 * (S.base.metric t).inner p v v :=
    ((eventually_inner_comparison_above (I := I) hD S hS ht ht₁ htt₁ (by norm_num)).filter_mono
      hmono).mono fun s hs p v => (hs p v).2
  refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence
    (fun _ => ENNReal.ofReal (Bk₁ * Bk₂ * (Real.exp 1 * Diam ^ 2))) ?_ ?_ ?_ ?_
  · -- measurability
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsc : s ∈ D.carrier := hD.ordConnected.out ht ht₁ ⟨hs.1.2.le, hs.2.le⟩
    have hst : s < t₀ := lt_trans hs.2 ht₁t₀
    have hcont : Continuous (fun p : M × M => K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
        ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2)) :=
      (((hK.sliceSmooth_right x₁ t₀ ht₀ s hsc hst).continuous.comp continuous_fst).mul
        ((hK.sliceSmooth_right x₂ t₀ ht₀ s hsc hst).continuous.comp continuous_snd)).mul
        ((continuous_riemannianEDistOf_toReal (I := I) (S.base.metric s)).pow 2)
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  · -- domination
    filter_upwards [self_mem_nhdsWithin, hcmp1] with s hs hcmp
    refine Filter.Eventually.of_forall fun p => ?_
    have hsc : s ∈ D.carrier := hD.ordConnected.out ht ht₁ ⟨hs.1.2.le, hs.2.le⟩
    have hst : s < t₀ := lt_trans hs.2 ht₁t₀
    have hKs : s ∈ Set.Icc t t₁ := ⟨hs.1.2.le, hs.2.le⟩
    have hK₁ : K x₁ t₀ p.1 s ≤ Bk₁ := by
      have h := hBk₁ (s, p.1) ⟨hKs, Set.mem_univ _⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (hpos x₁ t₀ ht₀ p.1 s hsc hst).le] at h
    have hK₂ : K x₂ t₀ p.2 s ≤ Bk₂ := by
      have h := hBk₂ (s, p.2) ⟨hKs, Set.mem_univ _⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (hpos x₂ t₀ ht₀ p.2 s hsc hst).le] at h
    have hK₁0 : 0 ≤ K x₁ t₀ p.1 s := (hpos x₁ t₀ ht₀ p.1 s hsc hst).le
    have hK₂0 : 0 ≤ K x₂ t₀ p.2 s := (hpos x₂ t₀ ht₀ p.2 s hsc hst).le
    have hds : (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ≤
        Real.sqrt (Real.exp 1) * Diam := by
      have h1 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
        (g := S.base.metric s) (h := S.base.metric t) (c := Real.exp 1) (Real.exp_pos 1)
        (fun q w => hcmp q w) p.1 p.2
      have htoReal : (ENNReal.ofReal (Real.sqrt (Real.exp 1)) *
          riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal =
          Real.sqrt (Real.exp 1) *
            (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (riemannianEDistOf_ne_top (S.base.metric t) p.1 p.2)) h1
      rw [htoReal] at h2
      calc (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal
          ≤ Real.sqrt (Real.exp 1) *
              (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal := h2
        _ ≤ Real.sqrt (Real.exp 1) * Diam := by
            exact mul_le_mul_of_nonneg_left (hDiam' p.1 p.2) (Real.sqrt_nonneg _)
    have hsq : ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2) ≤
        Real.exp 1 * Diam ^ 2 := by
      have h1 : Real.sqrt (Real.exp 1) * Diam = Real.sqrt (Real.exp 1 * Diam ^ 2) := by
        rw [Real.sqrt_mul (Real.exp_pos 1).le, Real.sqrt_sq hDiam0]
      have hnn : 0 ≤ (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal :=
        ENNReal.toReal_nonneg
      nlinarith [hds, hnn, Real.sqrt_nonneg (Real.exp 1), Real.exp_pos 1, hDiam0,
        Real.sq_sqrt (Real.exp_pos 1).le]
    have hprod : K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
        ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2) ≤
        Bk₁ * Bk₂ * (Real.exp 1 * Diam ^ 2) := by
      have h1 : K x₁ t₀ p.1 s * K x₂ t₀ p.2 s ≤ Bk₁ * Bk₂ :=
        mul_le_mul hK₁ hK₂ hK₂0 (le_trans hK₁0 hK₁)
      have hBk0 : 0 ≤ Bk₁ * Bk₂ := mul_nonneg (le_trans hK₁0 hK₁) (le_trans hK₂0 hK₂)
      exact mul_le_mul h1 hsq (sq_nonneg _) hBk0
    exact ENNReal.ofReal_le_ofReal hprod
  · -- the bound is finite
    have hle : ∫⁻ a : M × M, ENNReal.ofReal (Bk₁ * Bk₂ * (Real.exp 1 * Diam ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) =
        ENNReal.ofReal (Bk₁ * Bk₂ * (Real.exp 1 * Diam ^ 2)) *
          ((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) Set.univ :=
      lintegral_const _
    rw [hle]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · -- pointwise convergence
    refine Filter.Eventually.of_forall fun p => ?_
    have hK₁ := tendsto_heatKernel_slice (I := I) K hsm ht₀ ht htt₁ ht₁t₀ x₁ p.1
    have hK₂ := tendsto_heatKernel_slice (I := I) K hsm ht₀ ht htt₁ ht₁t₀ x₂ p.2
    have hd := tendsto_riemannianEDistOf_toReal (I := I) hD S hS ht₀ ht htt₁ ht₁ ht₁t₀ p.1 p.2
    have hprod : Tendsto (fun s : Real => K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
        ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        (𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t)
        (𝓝 (K x₁ t₀ p.1 t * K x₂ t₀ p.2 t *
          ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2))) :=
      (hK₁.mul hK₂).mul (hd.pow 2)
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp hprod

omit [BoundarylessManifold I M] in
/-- **A uniform bound on the variance from a uniform bound on the distance.** -/
theorem conjHeatKernelVarianceAt_le_of_dist_le
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ s Q : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀)
    (hQ : 0 ≤ Q)
    (hbound : ∀ y z : M, (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ≤ Q) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le ≤
      ENNReal.ofReal (Q ^ 2) := by
  let _ : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x₁ t₀ s) :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt => (hpos x' t' ht' y' s' hs' hlt).le) hmass ht₀ hs hst.le
  let _ : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x₂ t₀ s) :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt => (hpos x' t' ht' y' s' hs' hlt).le) hmass ht₀ hs hst.le
  rw [conjHeatKernelVarianceAt_eq (I := I) S K hK hpos hmass x₁ x₂ ht₀ hs hst]
  calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ^ 2)
        ∂(conjHeatKernelMeasure (I := I) S K x₂ t₀ s)
        ∂(conjHeatKernelMeasure (I := I) S K x₁ t₀ s)
      ≤ ∫⁻ _y, ∫⁻ _z, ENNReal.ofReal (Q ^ 2)
        ∂(conjHeatKernelMeasure (I := I) S K x₂ t₀ s)
        ∂(conjHeatKernelMeasure (I := I) S K x₁ t₀ s) := by
        refine lintegral_mono fun y => lintegral_mono fun z => ?_
        have h1 : (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ≤ Q := hbound y z
        have h2 : 0 ≤ (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal :=
          ENNReal.toReal_nonneg
        exact ENNReal.ofReal_le_ofReal (by nlinarith [h1, h2, hQ])
    _ = ENNReal.ofReal (Q ^ 2) := by
        rw [lintegral_const, lintegral_const, measure_univ, measure_univ, mul_one, mul_one]

omit [BoundarylessManifold I M] in
/-- **Squeeze between the reference integral and the variance.**  If `g_t ≤ Q g_s` as quadratic
forms, then the integral of the time-`s` variance integrand against the product of the time-`t`
volume measure with itself is at most `Q ^ n` times the variance at time `s`. -/
theorem lintegral_varianceIntegrand_le_mul_variance
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ t s Q : Real} (ht₀ : t₀ ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s < t₀)
    (hQ : 1 ≤ Q)
    (hcmp : ∀ (p : M) (v : TangentSpace I p),
      (S.base.metric t).inner p v v ≤ Q * (S.base.metric s).inner p v v) :
    (∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
        ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))))
      ≤ ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E) *
          Real.sqrt (Q ^ Module.finrank ℝ E)) *
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hs hst.le := by
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric s)
  have hC0 : (0 : ℝ) ≤ Real.sqrt (Q ^ Module.finrank ℝ E) := Real.sqrt_nonneg _
  -- the measure comparison
  have hle : riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) •
        riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact riemannianVolumeMeasure_apply_le_of_inner_le_on (I := I) (M := M)
      (S.base.metric s) (S.base.metric t) hA hQ0 (fun x _ v => hcmp x v)
  -- the product measure comparison
  have hprod : (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) ≤
      (ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
          ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))) •
        ((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
    have h := Measure.prod_mono hle hle
    rwa [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at h
  rw [conjHeatKernelVarianceAt_eq_prod (I := I) S K hK hpos hmass x₁ x₂ ht₀ hs hst]
  calc ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
        ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)))
      ≤ ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
            ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))) •
          ((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)))) :=
        lintegral_mono' hprod le_rfl
    _ = (ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
          ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))) *
        ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E) *
          Real.sqrt (Q ^ Module.finrank ℝ E)) *
        ∫⁻ p : M × M, ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
          ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))) := by
        rw [ENNReal.ofReal_mul hC0]

omit [BoundarylessManifold I M] in
/-- **Endpoint lower semicontinuity of the variance** (the last analytic input of the reduction):
for every carrier time `t < t₀` and every `ε > 0` there is `s ∈ (t, t₀)` with
`Var_t ≤ Var_s + H_n (s - t) + ε`. -/
theorem conjHeatKernelVarianceEndpointLowerSemicontinuous :
    ConjHeatKernelVarianceEndpointLowerSemicontinuous (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x₁ x₂ t₀ ht₀ t ht hlt ε hε
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨t₁, ht₁, htt₁, ht₁t₀⟩ : ∃ t₁ : ℝ, t₁ ∈ D.carrier ∧ t < t₁ ∧ t₁ < t₀ := by
    have hsub : Set.Ioo t t₀ ⊆ D.carrier := fun s hs =>
      hD.ordConnected.out ht ht₀ ⟨hs.1.le, hs.2.le⟩
    exact ⟨((t + t₀) / 2 : ℝ), hsub ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsubC : Set.Ioo t t₀ ⊆ D.carrier := fun s hs =>
    hD.ordConnected.out ht ht₀ ⟨hs.1.le, hs.2.le⟩
  have hsubR : Set.Ioo t t₀ ⊆ D.regular := by
    intro s hs
    rw [hD.regular_eq]
    exact interior_maximal (fun u hu => hD.ordConnected.out ht ht₀ ⟨hu.1.le, hu.2.le⟩)
      isOpen_Ioo hs
  set l := 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t with hl
  have hlne : NeBot l := by
    have h1 : NeBot (𝓝[Set.Ioo t t₁] t) := by
      rw [nhdsWithin_neBot]
      intro U hU
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hmin : 0 < min (ρ / 2) ((t₁ - t) / 2) := lt_min (by linarith) (by linarith)
      refine ⟨t + min (ρ / 2) ((t₁ - t) / 2), hball ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left (ρ / 2) ((t₁ - t) / 2), hmin]
      · linarith
      · linarith [min_le_right (ρ / 2) ((t₁ - t) / 2)]
    refine Filter.NeBot.mono h1 (nhdsWithin_mono t fun s hs => ?_)
    exact ⟨⟨hsubC ⟨hs.1, lt_trans hs.2 ht₁t₀⟩, hs.1⟩, hs.2⟩
  obtain ⟨Diam, hDiam⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t)).continuousOn
  have hDiam' : ∀ y z : M, (riemannianEDistOf (I := I) (S.base.metric t) y z).toReal ≤ Diam := by
    intro y z
    have h := hDiam (y, z) (by simp)
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h
  have hDiam0 : 0 ≤ Diam :=
    le_trans ENNReal.toReal_nonneg (hDiam' (Classical.arbitrary M) (Classical.arbitrary M))
  have hε0 : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hcontC : Continuous (fun δ : ℝ =>
      (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) * Real.sqrt (Real.exp δ ^ Module.finrank ℝ E)
        - 1) * (Real.exp δ * Diam ^ 2)) := by fun_prop
  have hδev : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
      (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) * Real.sqrt (Real.exp δ ^ Module.finrank ℝ E)
        - 1) * (Real.exp δ * Diam ^ 2) ≤ (ε : ℝ) / 2 :=
    hcontC.continuousAt.eventually (eventually_le_nhds (by simpa using by positivity))
  have hposmem : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδsmall, hδpos⟩ := (hδev.filter_mono nhdsWithin_le_nhds).and hposmem |>.exists
  have hmono : l ≤ 𝓝[Set.Icc t t₁] t :=
    nhdsWithin_mono t (fun s hs => (⟨hs.1.2.le, hs.2.le⟩ : s ∈ Set.Icc t t₁))
  have hcmp : ∀ᶠ s : ℝ in l, ∀ (p : M) (v : TangentSpace I p),
      (S.base.metric s).inner p v v ≤ Real.exp δ * (S.base.metric t).inner p v v ∧
        (S.base.metric t).inner p v v ≤ Real.exp δ * (S.base.metric s).inner p v v := by
    have h := (eventually_inner_comparison_above (I := I) hD S hS ht ht₁ htt₁ hδpos).filter_mono
      hmono
    filter_upwards [h] with s hs p v
    refine ⟨(hs p v).2, ?_⟩
    have h1 := (hs p v).1
    have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp δ * (Real.exp (-δ) * (S.base.metric t).inner p v v) ≤
        Real.exp δ * (S.base.metric s).inner p v v :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
    rwa [← mul_assoc, hexp, one_mul] at h2
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
  set Isf : ℝ → ℝ≥0∞ := fun s => ∫⁻ (p : M × M), ENNReal.ofReal (K x₁ t₀ p.1 s * K x₂ t₀ p.2 s *
      ((riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2))
      ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) with hIsf
  have hVart_eq : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hlt.le =
      Isf t := conjHeatKernelVarianceAt_eq_prod (I := I) S K hK hpos hmass x₁ x₂ ht₀ ht hlt
  have hVart_fin : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht
      hlt.le ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (conjHeatKernelVarianceAt_le_of_dist_le (I := I) S K hK hpos hmass x₁ x₂ ht₀ ht hlt
        hDiam0 hDiam')
  have hIt_fin : Isf t ≠ ⊤ := by
    rw [← hVart_eq]
    exact hVart_fin
  have hIlim : Tendsto Isf l (𝓝 (Isf t)) := by
    rw [hIsf]
    exact tendsto_lintegral_varianceIntegrand (I := I) hD S hS K hK hsm hpos x₁ x₂ ht₀ ht
      htt₁ ht₁ ht₁t₀
  have hIreal : Tendsto (fun s : ℝ => (Isf s).toReal) l (𝓝 ((Isf t).toReal)) :=
    (ENNReal.tendsto_toReal hIt_fin).comp hIlim
  have hIclose : ∀ᶠ s : ℝ in l, |(Isf s).toReal - (Isf t).toReal| < (ε : ℝ) / 2 := by
    have h := Metric.tendsto_nhds.mp hIreal ((ε : ℝ) / 2) (by linarith)
    simpa only [Real.dist_eq] using h
  have hsmem : ∀ᶠ s : ℝ in l, s ∈ (D.carrier ∩ Set.Ioi t) ∩ Set.Iio t₁ := self_mem_nhdsWithin
  have hev : ∀ᶠ s : ℝ in l, s ∈ (D.carrier ∩ Set.Ioi t) ∩ Set.Iio t₁ ∧
      (∀ (p : M) (v : TangentSpace I p),
        (S.base.metric s).inner p v v ≤ Real.exp δ * (S.base.metric t).inner p v v ∧
          (S.base.metric t).inner p v v ≤ Real.exp δ * (S.base.metric s).inner p v v) ∧
      |(Isf s).toReal - (Isf t).toReal| < (ε : ℝ) / 2 :=
    hsmem.and (hcmp.and hIclose)
  obtain ⟨s, hs_mem, hs_cmp, hs_close⟩ := hev.exists
  have hsc : s ∈ D.carrier := hsubC ⟨hs_mem.1.2, lt_trans hs_mem.2 ht₁t₀⟩
  have hst : s < t₀ := lt_trans hs_mem.2 ht₁t₀
  have hqs : (0 : ℝ) ≤ Real.sqrt (Real.exp δ) * Diam := by positivity
  have hVs_le : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le ≤
      ENNReal.ofReal (Real.exp δ * Diam ^ 2) := by
    have hid : (Real.sqrt (Real.exp δ) * Diam) ^ 2 = Real.exp δ * Diam ^ 2 :=
      (by rw [mul_pow, Real.sq_sqrt (Real.exp_pos δ).le])
    have hdist : ∀ y z : M, (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal ≤
        Real.sqrt (Real.exp δ) * Diam := by
      intro y z
      have h1 := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
        (g := S.base.metric s) (h := S.base.metric t) (c := Real.exp δ) (Real.exp_pos δ)
        (fun p v => (hs_cmp p v).1) y z
      have h2 : (ENNReal.ofReal (Real.sqrt (Real.exp δ)) *
          riemannianEDistOf (I := I) (S.base.metric t) y z).toReal =
          Real.sqrt (Real.exp δ) * (riemannianEDistOf (I := I) (S.base.metric t) y z).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (riemannianEDistOf_ne_top (S.base.metric t) y z)) h1
      rw [h2] at h3
      calc (riemannianEDistOf (I := I) (S.base.metric s) y z).toReal
          ≤ Real.sqrt (Real.exp δ) *
              (riemannianEDistOf (I := I) (S.base.metric t) y z).toReal := h3
        _ ≤ Real.sqrt (Real.exp δ) * Diam :=
            mul_le_mul_of_nonneg_left (hDiam' y z) (Real.sqrt_nonneg _)
    have hmain := conjHeatKernelVarianceAt_le_of_dist_le (I := I) S K hK hpos hmass x₁ x₂ ht₀
      hsc hst hqs hdist
    rwa [hid] at hmain
  have hVs_ne : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
      hst.le ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVs_le
  have hsq : Isf s ≤ ENNReal.ofReal (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
      Real.sqrt (Real.exp δ ^ Module.finrank ℝ E)) *
        conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le := by
    rw [hIsf]
    exact lintegral_varianceIntegrand_le_mul_variance (I := I) S K hK hpos hmass x₁ x₂
      ht₀ hsc hst (Real.one_le_exp hδpos.le) (fun p v => (hs_cmp p v).2)
  have hstep : (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht
      hlt.le).toReal ≤
      (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le).toReal +
        (ε : ℝ) := by
    have h1 : (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht
        hlt.le).toReal = (Isf t).toReal := by rw [hVart_eq]
    rw [h1]
    have h2 : (Isf t).toReal < (Isf s).toReal + (ε : ℝ) / 2 := by
      have h3 := abs_lt.mp hs_close
      linarith [h3.2]
    have h3 : (Isf s).toReal ≤ Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
          Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
            (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
              hst.le).toReal := by
      have h4 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVs_ne) hsq
      have h5 : (ENNReal.ofReal (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
          Real.sqrt (Real.exp δ ^ Module.finrank ℝ E)) *
          conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le).toReal =
          Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
            Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
            (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
              hst.le).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rwa [h5] at h4
    have h6 : (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
        hst.le).toReal ≤ Real.exp δ * Diam ^ 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVs_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hC1 : (1 : ℝ) ≤ Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) :=
      Real.one_le_sqrt.mpr (one_le_pow₀ (Real.one_le_exp hδpos.le))
    have hCn : 0 ≤ Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
        Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) - 1 := by nlinarith
    have h7 : (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
        Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) - 1) *
          (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
            hst.le).toReal ≤
        (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
          Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) - 1) *
            (Real.exp δ * Diam ^ 2) :=
      mul_le_mul_of_nonneg_left h6 hCn
    have h8 : Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
        Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
          (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
            hst.le).toReal =
        (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le).toReal +
          (Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) *
            Real.sqrt (Real.exp δ ^ Module.finrank ℝ E) - 1) *
            (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
              hst.le).toReal := by ring
    linarith [h2, h3, h7, h8, hδsmall]
  refine ⟨s, hsc, hsubR ⟨hs_mem.1.2, hst⟩, hs_mem.1.2, hst, ?_⟩
  have hfin : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hlt.le =
      ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht
        hlt.le).toReal := (ENNReal.ofReal_toReal hVart_fin).symm
  have hfin_s : conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc hst.le =
      ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
        hst.le).toReal := (ENNReal.ofReal_toReal hVs_ne).symm
  rw [hfin, hfin_s]
  calc ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht
        hlt.le).toReal
      ≤ ENNReal.ofReal ((conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
          hst.le).toReal + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hstep
    _ = ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
          hst.le).toReal + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc
          hst.le).toReal + ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) +
            (ε : ℝ≥0∞) := by
        rw [show ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s
              ht₀ hsc hst.le).toReal + ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) +
              (ε : ℝ≥0∞) =
            (ENNReal.ofReal (conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s
              ht₀ hsc hst.le).toReal + (ε : ℝ≥0∞)) +
              ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) from by ac_rfl]
        exact le_add_of_nonneg_right bot_le

/-- **Corollary 3.8, first clause.**  The variance of two conjugate heat kernel measures at any
time `t ≤ t₀` is bounded by the squared `t₀`-distance of the base points plus `H_n (t₀ - t)`. -/
theorem variance_conjHeatKernelProba_le
    (h37 : BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M))
    (hHn : 0 ≤ bamlerHn (Module.finrank ℝ E))
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ t : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier) (hle : t ≤ t₀) :
    conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle ≤
      ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
        bamlerHn (Module.finrank ℝ E) * (t₀ - t)) := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · by_cases hreg : t ∈ D.regular
    · exact variance_conjHeatKernelProba_le_of_regular (I := I) h37 hHn hD S hS K hK hsm
        hpos hmass x₁ x₂ ht₀ ht hreg hle hlt
    · refine ENNReal.le_of_forall_pos_le_add ?_
      intro δ hδ _
      obtain ⟨s, hsc, hreg, h1, h2, hineq⟩ :=
        conjHeatKernelVarianceEndpointLowerSemicontinuous (E := E) (H := H) (I := I) (M := M)
          D hD S hS K hK hsm hpos hmass x₁ x₂ t₀ ht₀ t ht hlt δ hδ
      have hsreg := variance_conjHeatKernelProba_le_of_regular (I := I) h37 hHn hD S hS K hK hsm
        hpos hmass x₁ x₂ ht₀ hsc hreg (le_of_lt h2) h2
      have hH1 : (0 : Real) ≤ ((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
          bamlerHn (Module.finrank ℝ E) * (t₀ - s) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hHn (by linarith))
      have hH2 : (0 : Real) ≤ bamlerHn (Module.finrank ℝ E) * (s - t) :=
        mul_nonneg hHn (by linarith)
      calc conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ t ht₀ ht hle
          ≤ conjHeatKernelVarianceAt (I := I) S K hK hpos hmass x₁ x₂ t₀ s ht₀ hsc (le_of_lt h2) +
              ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) + (δ : ℝ≥0∞) := hineq
        _ ≤ ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (t₀ - s)) +
              ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s - t)) + (δ : ℝ≥0∞) := by
            gcongr
        _ = ENNReal.ofReal (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (t₀ - t)) + (δ : ℝ≥0∞) := by
            conv_lhs => rw [← ENNReal.ofReal_add hH1 hH2]
            congr 1
            ring_nf
  · rw [sub_self, mul_zero, add_zero]
    exact le_of_eq (variance_conjHeatKernelProba_self (I := I) S K hK hpos hmass x₁ x₂ ht₀)

/-- **Bamler's Corollary 3.8 from Corollary 3.7** (arXiv:2008.07093v3, line 516).  Both variance
bounds for conjugate heat kernel measures follow from the variance monotonicity of Corollary 3.7
plus the terminal limit `ConjHeatKernelVarianceTerminalLimit` (proved) and, for non-regular times,
the endpoint lower semicontinuity `ConjHeatKernelVarianceEndpointLowerSemicontinuous` (the
remaining analytic input).  The degenerate case `Module.finrank ℝ E = 0` is handled separately. -/
theorem bamEntropy_cor3_8_of_cor3_7
    (h37 : BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyCor3_8Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x₁ x₂ t₀ ht₀ t ht hle
  by_cases hfin : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    constructor
    · let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
      have hz : variance
          (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle)
          (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t ht₀ ht hle) = 0 :=
        variance_eq_zero_of_subsingleton (E := E) (S.base.metric t) _ _
      rw [hz]
      exact zero_le
    · let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
      have hz : varianceSelf
          (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle) = 0 :=
        variance_eq_zero_of_subsingleton (E := E) (S.base.metric t) _ _
      rw [hz]
      exact zero_le
  · have hHn : 0 ≤ bamlerHn (Module.finrank ℝ E) :=
      (bamlerHn_pos (Nat.one_le_iff_ne_zero.mpr hfin)).le
    constructor
    · exact variance_conjHeatKernelProba_le (I := I) h37 hHn hD S hS K hK hsm hpos hmass
        x₁ x₂ ht₀ ht hle
    · have h := variance_conjHeatKernelProba_le (I := I) h37 hHn hD S hS K hK hsm hpos
        hmass x₁ x₁ ht₀ ht hle
      simpa only [varianceSelf, riemannianEDistOf_self, ENNReal.toReal_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] using h

end FixedManifold

end GenericTypeI.PendingPreview
