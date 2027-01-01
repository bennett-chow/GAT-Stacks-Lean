/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationCommonTime
import RicciFlow.Bamler.Structure.PotentialSeparationErrorTransfer
import RicciFlow.Bamler.Structure.SplittingCenterMass
import RicciFlow.Bamler.Structure.SplittingWeightedMeasureComparison
import RicciFlow.Bamler.Structure.SplittingCommonWeightedComparison
import RicciFlow.Bamler.Structure.PotentialSublevelMass
import RicciFlow.Bamler.Entropy.KernelPotentialLower
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.MeasureTheory.Integral.SublevelComparison

/-! # Common-time transport and original Wasserstein separation force energy separation

The ordered-pole mass argument and symmetry prove Bamler III `Cl_nabzizj_geq_la2`
in the current unit-scale, compact connected positive-dimensional setting.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Tensor0SBundle RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

namespace IsAlmostSelfsimilar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two ordered original poles whose conjugate measures are sufficiently
separated at the original earlier slice have separated test gradients on
the fixed base band. The separation threshold depends only on dimension
and entropy, and the selfsimilarity threshold also on transport and scale. -/
private theorem kernelPotentialDifference_gradient_energy_ge_of_ordered_common_poles
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D β ρ D₀ w : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hβ : β ∈ Icc (1 / 2 : ℝ) 1) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hVU : V ≤ U)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hsmall : δ ≤ potentialSeparationCommonThreshold (Module.finrank ℝ E) Y D β ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ w := by
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hβ.1
      norm_num at hi
      linarith only [hav, hw.1, hi]
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTU) hUb q)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTV) hVb z)).toReal ≤ D →
    let havρ : a ≤ T - 2 * ρ := hav.trans (by linarith only [hρ.2])
    let hvρT : T - 2 * ρ ≤ T := by linarith only [hρ.1]
    D₀ * Real.sqrt ρ ≤ (riemannianWassersteinOne (S.base.metric (T - 2 * ρ))
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTV) hVb z)).toReal →
    ρ ≤ ∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (S.base.metric t)
        (fun y => kernelPotentialDifference S.base.metric K T U 1 p q t y -
          kernelPotentialDifference S.base.metric K T V 1 p z t y) x
            ∂conjugateKernelMeasure S.base.metric K T p t := by
  dsimp only
  intro hDU hDV hsep
  by_contra henergy
  have henergy' := lt_of_not_ge henergy
  obtain ⟨c, hc, s, hs, herr⟩ := h.exists_separation_time_of_small_energy_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb hβ hρ hTU hTV hsmall
    hanchor hanchorU hanchorV hgapU hgapV hw hDU hDV henergy'
  let n := Module.finrank ℝ E
  let g := S.base.metric
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let B := max 0 (Y + 1 + Real.log (kernelBound n 2) + (n : ℝ) / 2 * Real.log (4 * Real.pi))
  let C := Real.exp Z * splittingWeightedComparisonBound n Y (D / 2) ρ (-1) 0
  let μ := conjugateKernelMeasure g K U q s
  let ν := conjugateKernelMeasure g K V z s
  let ν₀ := conjugateKernelMeasure g K T p s
  let fi := kernelPotential g K s U q
  have hC : 0 < C := mul_pos (Real.exp_pos _)
    (splittingWeightedComparisonBound_pos _ _ _ _ _ _)
  obtain ⟨_, _, hερ, hcomp, _, hscalar, _, _⟩ :=
    potentialSeparationCommonThreshold_spec n Y D β hρ hsmall
  have hδ10 : δ ≤ 1 / 10 := (hcomp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ / 4 := by
    have hh := hscalar.trans (min_le_left _ _)
    linarith only [hh, hερ]
  have hδinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hδinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have hav : a ≤ T - 2 * ρ := by linarith only [ha', hδinv, hρ.2]
  have hvs : T - 2 * ρ ≤ s := by linarith only [hs.1, hρ.1]
  have has : a ≤ s := hav.trans hvs
  have hsT : s < T := by linarith only [hs.2, hρ.1]
  have hsU : s < U := hsT.trans_le hTU
  have hsV : s < V := hsT.trans_le hTV
  have hcap : potentialSeparationPoleGap n ≤ 1 / 10 := min_le_left _ _
  have hUT : U - T ≤ ρ / 10 := by
    have hh := hgapU.trans (mul_le_mul_of_nonneg_right hcap hρ.1.le)
    linarith only [hh]
  have hVT : V - T ≤ ρ / 10 := by
    have hh := hgapV.trans (mul_le_mul_of_nonneg_right hcap hρ.1.le)
    linarith only [hh]
  have hτU : U - s ≤ 2 * ρ := by linarith only [hs.1, hUT, hρ.1]
  have hτV : V - s ≤ 2 * ρ := by linarith only [hs.1, hVT, hρ.1]
  have hρV : ρ ≤ V - s := by linarith only [hs.2, hTV]
  have hsδ : s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith only [hs.1, hs.2, hδinv, hδρ, hρ.1, hρ.2]
  have hsUδ : s ∈ Icc (splittingStart U δ 1) (splittingEnd U δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith only [hs.1, hs.2, hδinv, hδρ, hρ.1, hρ.2, hUT, hTU]
  have haU : a ≤ splittingStart U δ 1 := ha.trans (sub_le_sub_right hTU _)
  have hR (x : M) : -1 ≤ metricScalarAt (g s) x := by
    have hh := h.scalar_lower s hsδ x
    simp only [SolutionOn.family_metric, inv_one, one_pow, mul_one] at hh
    exact (by linarith only [h.epsilon_lt_one] : (-1 : ℝ) ≤ -δ).trans hh
  have hN := hU.pointedNashEntropy_ge hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩)
    (by simpa only [one_pow, SolutionOn.family_metric] using hanchorU) hsUδ
  have hNs : -(Y + 1) ≤ pointedNashEntropy g K s U q := by
    have hh : -(Y + δ) ≤ pointedNashEntropy g K s U q := hN
    linarith only [hh, h.epsilon_lt_one]
  have hflo (x : M) : -B ≤ fi x := by
    have hh := kernelPotential_ge_neg_entropy_bound S hS hK hg hflow hcarrier has hsU hUb
      (Nat.pos_of_ne_zero (NeZero.ne n)) (-1) hR 2 (by norm_num)
      (by linarith only [hτU, hρ.2]) q hNs x
    simpa only [SolutionOn.family_metric] using hh
  have hWj : pointedNashEntropy g K (V - 1) V z ≤ 0 := by
    have hh := pointedNashEntropy_nonpos S hS hK hg hVb (τ := 1)
      (fun t ht => hflow ⟨ht.1, ht.2.trans_le hVb⟩)
      (fun t ht => hcarrier ⟨ht.1, ht.2.trans hVb⟩)
      ⟨by norm_num, by linarith only [ha', hδinv, hTV]⟩ z
    simpa only [SolutionOn.family_metric] using hh
  have hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun r => (g r).inner x v v) t := by
    intro t ht x v
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ x v v
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 v v)) t at hh
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hh.deriv.ge
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
  have hsqrt2 : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.1.le
  obtain ⟨_, hDcenter, hDmass⟩ := potentialSeparationDistanceThreshold_spec n Y hDsep
  obtain ⟨zi, _, _, _, _, hmass, hother⟩ :=
    exists_centers_mass_bounds_of_wasserstein_separation hK hg hSR hav hvs hsU.le hsV.le
      hUb hVb hsqrt hDcenter (by simpa only [hsqrt2] using hτU)
      (by simpa only [hsqrt2] using hτV) q z hsep
  let ball := riemannianBallOf (g s) zi (2 * Real.sqrt (Hn n) * Real.sqrt ρ)
  let A := ball ∩ {x | fi x ≤ Z}
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hsU.le hUb q
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsV.le hVb z
  have hfic : Continuous fi := (kernelPotential_contMDiff hK has hsU hUb q).continuous
  have hball : MeasurableSet ball := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    have he : ball = Metric.ball zi (2 * Real.sqrt (Hn n) * Real.sqrt ρ) := by
      ext y
      change edist zi y < ENNReal.ofReal _ ↔ dist y zi < _
      rw [edist_lt_ofReal, dist_comm]
    rw [he]
    exact measurableSet_ball
  have hA : MeasurableSet A := hball.inter
    (measurableSet_le hfic.measurable measurable_const)
  have hretain := hU.kernelPotential_sublevel_inter_mass_ge hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩) le_rfl hsUδ ball Z
  have htail : Real.exp ((n : ℝ) + 1 - Z / 2) = 1 / 8 := by
    rw [show (n : ℝ) + 1 - Z / 2 = -Real.log 8 by dsimp only [Z]; ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    norm_num
  change μ.real ball - Real.exp ((n : ℝ) + 1 - Z / 2) ≤ μ.real A at hretain
  rw [htail] at hretain
  have hAmass : (3 / 8 : ℝ) ≤ μ.real A := by
    change (1 / 2 : ℝ) ≤ μ.real ball at hmass
    linarith only [hmass, hretain]
  have hAother : ν.real A ≤ 32 * Hn n / D₀ ^ 2 :=
    (measureReal_mono inter_subset_left (measure_ne_top _ _)).trans hother
  have hκ : potentialSeparationPoleGap n ≤ splittingWeightedComparisonGap n (-1) 0 :=
    min_le_right _ _
  have hgapU' : U - T ≤ splittingWeightedComparisonGap n (-1) 0 * ρ :=
    hgapU.trans (mul_le_mul_of_nonneg_right hκ hρ.1.le)
  have hgapV' : V - T ≤ splittingWeightedComparisonGap n (-1) 0 * ρ :=
    hgapV.trans (mul_le_mul_of_nonneg_right hκ hρ.1.le)
  have hgapT : T - T ≤ splittingWeightedComparisonGap n (-1) 0 * ρ := by
    rw [sub_self]
    exact mul_nonneg (splittingWeightedComparisonGap_spec n (-1) 0).1.le hρ.1.le
  have hscomp : s ∈ Icc (T - 2 * ρ) (T - ρ) := ⟨hvs, hs.2⟩
  have hβinv2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hβ.1
  norm_num at hβinv2
  have hw2 : w ∈ Icc (T - 2) T := ⟨by linarith only [hw.1, hβinv2], hw.2⟩
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans hDU
  have hcmpj := h.weighted_kernel_comparison_of_common_transport hU hS hK hg hflow hcarrier
    ha hTb hUb hVb hρ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    hTU hTV hgapU' hgapV' hcomp hanchor hanchorU hw2 hDU hDV s hscomp
  have hcmp0 := h.weighted_kernel_comparison_of_common_transport (z := p)
    hU hS hK hg hflow hcarrier
    ha hTb hUb hTb hρ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    hTU le_rfl hgapU' hgapT hcomp hanchor hanchorU hw2 hDU
    (by simpa only [riemannianWassersteinOne, ProbabilityMeasure.wassersteinOne_self,
      ENNReal.toReal_zero] using hD) s hscomp
  simp only [neg_one_mul, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    withDensity_const, one_smul] at hcmpj hcmp0
  have hsubj := restrict_sublevel_le_of_exp_neg_withDensity_le hfic.measurable hcmpj Z
  have hsub0 := restrict_sublevel_le_of_exp_neg_withDensity_le hfic.measurable hcmp0 Z
  have hrestrict : μ.restrict A ≤ μ.restrict {x | fi x ≤ Z} :=
    Measure.restrict_mono inter_subset_right le_rfl
  have htransj : μ.restrict A ≤ ENNReal.ofReal C • ν := by
    simpa only [C, ENNReal.ofReal_mul (Real.exp_pos Z).le] using hrestrict.trans hsubj
  have htrans0 : μ.restrict A ≤ ENNReal.ofReal C • ν₀ := by
    simpa only [C, ENNReal.ofReal_mul (Real.exp_pos Z).le] using hrestrict.trans hsub0
  have hover := kernel_mass_overlap_of_transferred_separation_errors (r := 1)
    hK has hsT hTb hUb
    p q z hρ hρV hVU hτU hA (fun x _ => hR x)
    (by simpa only [one_pow] using hanchorU)
    (by simpa only [one_pow] using hWj) (fun x _ => hflo x)
    (fun x hx => hx.2) hc hC.le htransj htrans0
  simp only [one_pow] at hover
  have hupper := mul_le_mul_of_nonneg_left hAother
    (Real.exp_pos (22 * (1 + |Y| + |Z|) + B)).le
  have hfinal : Real.exp (22 * (1 + |Y| + |Z|) + B) * ν.real A ≤ 1 / 8 := by
    apply hupper.trans
    convert hDmass using 1
    ring
  change μ.real A - _ ≤ Real.exp (22 * (1 + |Y| + |Z|) + B) * ν.real A at hover
  linarith only [hover, herr, hAmass, hfinal]

/-- The original pairwise Wasserstein separation forces the actual
base-band test-gradient energy to be at least rho, with no ordering of
the two pole times. All good times, centers, retained sets and comparison
constants are constructed from the original data. -/
theorem kernelPotentialDifference_gradient_energy_ge_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D β ρ D₀ w : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hβ : β ∈ Icc (1 / 2 : ℝ) 1) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hsmall : δ ≤ potentialSeparationCommonThreshold (Module.finrank ℝ E) Y D β ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ w := by
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hβ.1
      norm_num at hi
      linarith only [hav, hw.1, hi]
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTU) hUb q)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTV) hVb z)).toReal ≤ D →
    let havρ : a ≤ T - 2 * ρ := hav.trans (by linarith only [hρ.2])
    let hvρT : T - 2 * ρ ≤ T := by linarith only [hρ.1]
    D₀ * Real.sqrt ρ ≤ (riemannianWassersteinOne (S.base.metric (T - 2 * ρ))
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTV) hVb z)).toReal →
    ρ ≤ ∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (S.base.metric t)
        (fun y => kernelPotentialDifference S.base.metric K T U 1 p q t y -
          kernelPotentialDifference S.base.metric K T V 1 p z t y) x
            ∂conjugateKernelMeasure S.base.metric K T p t := by
  dsimp only
  intro hDU hDV hsep
  by_cases hVU : V ≤ U
  · exact h.kernelPotentialDifference_gradient_energy_ge_of_ordered_common_poles hU hV hS hK hg
      hflow hcarrier ha hTb hUb hVb hβ hρ hTU hTV hVU hDsep hsmall
      hanchor hanchorU hanchorV hgapU hgapV hw hDU hDV hsep
  have hUV : U ≤ V := le_of_not_ge hVU
  have hsep' := hsep
  rw [riemannianWassersteinOne_comm] at hsep'
  have hb := h.kernelPotentialDifference_gradient_energy_ge_of_ordered_common_poles hV hU hS hK hg
    hflow hcarrier ha hTb hVb hUb hβ hρ hTV hTU hUV hDsep hsmall
    hanchor hanchorV hanchorU hgapV hgapU hw hDV hDU hsep'
  have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  convert hb using 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (T - 2) (T - 1) := by
    simpa only [uIcc_of_le (by linarith : T - 2 ≤ T - 1)] using ht
  have hat : a ≤ t := by linarith only [ht'.1, ha', hinv]
  have htU : t < U := by linarith only [ht'.2, hTU]
  have htV : t < V := by linarith only [ht'.2, hTV]
  apply integral_congr_ae
  filter_upwards with x
  rw [normGradSq_kernelPotentialDifference_sub_eq hK hat htU htV hUb hVb T 1 p q z x,
    normGradSq_kernelPotentialDifference_sub_eq hK hat htV htU hVb hUb T 1 p z q x]
  have hi : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (U - t) * kernelPotential S.base.metric K t U q y) x :=
    (contMDiff_const.mul (kernelPotential_contMDiff hK hat htU hUb q)).mdifferentiableAt
      (by simp)
  have hj : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (V - t) * kernelPotential S.base.metric K t V z y) x :=
    (contMDiff_const.mul (kernelPotential_contMDiff hK hat htV hVb z)).mdifferentiableAt
      (by simp)
  rw [normGradSqFun_sub_eq (S.base.metric t) hi hj,
    normGradSqFun_sub_eq (S.base.metric t) hj hi, (S.base.metric t).symm x]
  ring

end IsAlmostSelfsimilar

end RicciFlow.Bamler.Structure
