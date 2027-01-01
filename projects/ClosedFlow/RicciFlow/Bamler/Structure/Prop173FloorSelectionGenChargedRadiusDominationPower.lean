/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusDominationCenter
import RicciFlow.Bamler.Structure.TransportMassKernelPowerComparison

/-! # The stopping-window kernel power bound, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_x_pp` (e). The port of
`uniform_actual_stopping_window_kernel_power_bound` from `finrank ℝ E = 4` to
`0 < finrank ℝ E = n`: for a window age `t - s ∈ [c₀ ρ², 2ρ²]` at a pole `(q, t)` of
potential `≤ F`, `ρⁿ K(q, t; z, s) ≤ C K(p, 0; z, s)^λ`, with `C` chosen before the row.

The inputs are the general-`n` normalized two-pole comparison
(`normalized_kernel_power_comparison_bound`), averaged over the intermediate center ball of
`crDom_exists_transport_center_ball`, and the small-scale entropy obtained from
`entropy_lower_on_potential_sublevel_gen` by scale monotonicity. The normalization `(u - s)²`
of dimension four becomes `(u - s)^{n/2}`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section TransportSlice
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Dimension `n` form of `normalized_kernel_power_bound_of_transport_slice_mass`. -/
private theorem crDom_kernel_power_of_transport_slice_mass
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s u v T Tmacro : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsu : s < u) (huv : u ≤ v) (huT : u ≤ T)
    (hvb : v ≤ b) (hTb : T ≤ b) (hvMacro : v < Tmacro) (hMacro : Tmacro ≤ b)
    (p q : M) {B : Set M} (hB : MeasurableSet B)
    (hmass : 0 < (conjugateKernelMeasure S.family.metric K Tmacro p v).real B)
    (hR : ∀ z, R / (u - s) ≤ metricScalarAt (S.family.metric s) z)
    (hL0 : v - u ≤ L0 * (u - s)) (hL1 : T - u ≤ L1 * (u - s))
    (hW : ∀ x ∈ B, (riemannianWassersteinOne (S.family.metric u)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsu.le) huv hvb x)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsu.le) huT hTb q)).toReal
        ≤ D * Real.sqrt (u - s))
    (hN : -Y ≤ pointedNashEntropy S.family.metric K s T q) (z : M) :
    (u - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K q T z s ≤
      kernelPowerComparisonConstant (Module.finrank ℝ E) l R Y D L0 L1 *
      ((u - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K p Tmacro z s /
        (conjugateKernelMeasure S.family.metric K Tmacro p v).real B) ^ l := by
  let μ := conjugateKernelMeasure S.family.metric K Tmacro p v
  let F : M → ℝ := fun x => K x v z s
  have hav : a ≤ v := (has.trans hsu.le).trans huv
  have hsv : s < v := hsu.trans_le huv
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav hvMacro.le hMacro p
  have hFcont : Continuous F :=
    (hK.smooth.contMDiff_spatial has hsv hvb).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hFi : Integrable F μ :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFpos (x : M) : 0 ≤ F x := (hK.positive s v has hsv hvb x z).le
  have hcomp : (∫ x, F x ∂μ) = K p Tmacro z s := by
    rw [← hK.kernelEvolution_eq_integral hav hvMacro.le hMacro p F]
    rw [kernelEvolution, ite_eq_right hvMacro.ne']
    exact (hK.composition s v Tmacro has hsv hvMacro hMacro p z).symm
  have hpoint (x : M) (hx : x ∈ B) :
      (u - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K q T z s ≤
        kernelPowerComparisonConstant (Module.finrank ℝ E) l R Y D L0 L1 *
        ((u - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * F x) ^ l :=
    normalized_kernel_power_comparison_bound hl0 hl1 R Y D L0 L1 hsmall
      S hS hK hg hflow hcarrier has hsu huv huT hvb hTb x q hR hL0 hL1 (hW x hx) hN z
  have hh := RicciFlow.MeasureTheory.constant_le_power_average_of_pointwise hB hmass
    hFi hFpos (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hsu).le _) (hK.positive s T has
      (hsu.trans_le huT) hTb q z).le)
    (kernelPowerComparisonConstant_pos _ l R Y D L0 L1)
    (Real.rpow_nonneg (sub_pos.mpr hsu).le _) hl0 hpoint
  rw [hcomp] at hh
  exact hh

end TransportSlice

/-- A transport fraction `ζ` for the window, dimension `n`. -/
private theorem crDom_exists_transport_fraction (n : ℕ) {c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ ζ : ℝ, ζ ∈ Ioc (0 : ℝ) 1 ∧ ζ ^ 2 ≤ c₀ / 2 ∧
      64 * (lam / (1 - lam)) * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * ζ ^ 2 / c₀ ≤ 1 := by
  let B := 64 * (lam / (1 - lam)) * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hlam.1.le (sub_pos.mpr hlam.2).le)) (sq_nonneg _)
  have hden : 0 < 2 * (B + 1) := by positivity
  let ζ := min (1 / 2 : ℝ) (Real.sqrt (c₀ / (2 * (B + 1))))
  have hζ : 0 < ζ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hc₀ hden))
  have hsq : ζ ^ 2 ≤ c₀ / (2 * (B + 1)) := by
    have hh := (sq_le_sq₀ hζ.le (Real.sqrt_nonneg _)).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (div_nonneg hc₀.le hden.le)] at hh
  have hsq' : ζ ^ 2 ≤ c₀ / 2 := hsq.trans
    (div_le_div_of_nonneg_left hc₀.le (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hB] : 2 ≤ 2 * (B + 1)))
  refine ⟨ζ, ⟨hζ, (min_le_left _ _).trans (by norm_num)⟩, hsq', ?_⟩
  have hh := (le_div_iff₀ hden).mp hsq
  have hprod : B * ζ ^ 2 ≤ c₀ := by
    nlinarith only [hh, mul_nonneg hB (sq_nonneg ζ), sq_nonneg ζ]
  exact (div_le_iff₀ hc₀).mpr (by simpa only [B, one_mul] using hprod)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Small-scale entropy, dimension `n`.** At a pole of potential `≤ F`, the entropy at
every scale `τ ∈ (0, 1/10]` is `≥ -potentialSublevelEntropyBudgetGen n A F`. -/
theorem ClosedUnitRicciSource.crDom_entropy_lower_small_scale
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M)
    (hy : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4))
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10) :
    -potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (t - τ) t y := by
  have hNu := X.entropy_lower_on_potential_sublevel_gen hn A F htime hδ ha hJ hN hstatic ht y hy
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hmaxage : (1 / 10 : ℝ) ≤ t - X.kernelStart := by linarith only [ht.1, ha4]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart t ⊆ X.domain.regular :=
    fun _ hs => hJ ⟨hs.1.le, hs.2.le.trans htT⟩
  have hcarrier : Icc X.kernelStart t ⊆ X.domain.carrier :=
    fun _ hs => X.domain.regular_subset (hJ ⟨hs.1, hs.2.trans htT⟩)
  have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution X.isKernel hg
    htT hflow hcarrier hn y
  exact hNu.trans (hanti ⟨hτ, hτ1.trans hmaxage⟩ ⟨by norm_num, hmaxage⟩ hτ1)

/-- **The window kernel power bound, dimension `n`.** For `c₀ ∈ (0, 1]` and `λ ∈ (0, 1)` there
is `C > 0`, chosen before the row, with `ρⁿ K(q, t; z, s) ≤ C K(p, 0; z, s)^λ` whenever
`t - s ∈ [c₀ ρ², 2ρ²]` at a pole `(q, t)` of potential `≤ F`. -/
theorem crDom_uniform_window_kernel_power_bound
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {c₀ lam : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 8) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular →
      -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) →
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ z : X.data.M, ρ ^ Module.finrank ℝ E * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ lam := by
  let d := Module.finrank ℝ E
  let e : ℝ := (d : ℝ) / 2
  have he : 0 ≤ e := by positivity
  obtain ⟨ζ, hζ, hζsq, hsmall⟩ := crDom_exists_transport_fraction d hc₀.1 hlam
  let L : ℝ≥0 := ⟨2 * ζ ^ 2 / c₀, div_nonneg (by positivity) hc₀.1.le⟩
  let Y := potentialSublevelEntropyBudgetGen d A F
  let m := crDomTransportMassConstant d A F ζ
  let Cstar := kernelPowerComparisonConstant d lam (-1) Y 1 L L
  let C := (2 / c₀) ^ e * Cstar * (2 ^ e / m) ^ lam
  have hm : 0 < m := crDomTransportMassConstant_pos hn A F hζ.1
  have hCstar : 0 < Cstar := kernelPowerComparisonConstant_pos _ _ _ _ _ _ _
  have hC : 0 < C :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hc₀.1) _) hCstar)
      (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hm) _)
  refine ⟨C, hC, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential z
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let β := crDomTimeScale d ζ
  let v := t - (β * ρ) ^ 2
  let u := t - (ζ * ρ) ^ 2
  have hβ : 0 < β := crDomTimeScale_pos d hζ.1
  have hρ1 : ρ ≤ 1 := hρ.2.trans (by norm_num)
  have hvt : v < t := by
    dsimp only [v]
    exact sub_lt_self _ (sq_pos_of_pos (mul_pos hβ hρ.1))
  have hvages : t - v ∈ Icc ((crDomTimeScale d ζ * ρ) ^ 2 / 2)
      ((crDomTimeScale d ζ * ρ) ^ 2) := by
    dsimp only [v, β]
    constructor <;> nlinarith only [sq_nonneg (crDomTimeScale d ζ * ρ)]
  obtain ⟨w, _, hB, hsub, hmass⟩ := X.crDom_exists_transport_center_ball
    hn A F hζ htime hδ ha hJ hN hstatic ht ⟨hρ.1, hρ1⟩ hvages q hpotential
  let B := riemannianBallOf (S.base.metric v) w (Real.sqrt (4 * (Hn d * (t - v))))
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, a, K, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hsband : s ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hage.1, hage.2, hρsq,
      mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have has : a ≤ s := by linarith only [ha4, hsband.1]
  have hsu : s < u := by
    dsimp only [u]
    have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
    nlinarith only [hage.1, hh, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have huT : u ≤ t := sub_le_self _ (sq_nonneg _)
  have huvb : u ≤ v ∧ v ≤ 0 := by
    obtain ⟨_, _, huv, hvb, _⟩ := hsub (show w ∈ B from by
      change riemannianEDistOf (S.base.metric v) w w < ENNReal.ofReal _
      rw [riemannianEDistOf_self]
      have hH := Hn_pos d
      have hdv := sub_pos.mpr hvt
      exact ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    exact ⟨huv, by simpa only [htime] using hvb⟩
  have hΔlo : c₀ / 2 * ρ ^ 2 ≤ u - s := by
    dsimp only [u]
    have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
    nlinarith only [hage.1, hh]
  have hΔhi : u - s ≤ 2 * ρ ^ 2 := by
    dsimp only [u]
    nlinarith only [hage.2, sq_nonneg (ζ * ρ)]
  have hΔ1 : u - s ≤ 1 := by linarith only [hΔhi, hρsq]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hav : a ≤ v := (has.trans hsu.le).trans huvb.1
  let μ := conjugateKernelMeasure S.base.metric K 0 X.data.basepoint v
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav huvb.2 le_rfl _
  have hmassReal : m * ρ ^ d ≤ μ.real B := by
    have hh := ENNReal.toReal_mono (measure_ne_top μ B) hmass
    change (ENNReal.ofReal (m * ρ ^ d)).toReal ≤ (μ B).toReal at hh
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hm.le (pow_nonneg hρ.1.le _)),
      Measure.real] using hh
  have hmasspos : 0 < μ.real B := (mul_pos hm (pow_pos hρ.1 _)).trans_le hmassReal
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    have hsδ : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hsband.1, hsband.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hsδ x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hR (x : X.data.M) : -1 / (u - s) ≤ metricScalarAt (S.base.metric s) x :=
    ((div_le_iff₀ (sub_pos.mpr hsu)).mpr (by linarith only [hΔ1])).trans (hscalar x)
  have hgap (b : ℝ) (hbt : b ≤ t) : b - u ≤ L * (u - s) := by
    change b - u ≤ (2 * ζ ^ 2 / c₀) * (u - s)
    have hh := mul_le_mul_of_nonneg_left hΔlo
      (div_nonneg (by positivity) hc₀.1.le : 0 ≤ 2 * ζ ^ 2 / c₀)
    have hid : (2 * ζ ^ 2 / c₀) * (c₀ / 2 * ρ ^ 2) = (ζ * ρ) ^ 2 := by
      field_simp [hc₀.1.ne']
    rw [hid] at hh
    dsimp only [u] at *
    linarith only [hh, hbt]
  have hW (x : X.data.M) (hx : x ∈ B) :
      (riemannianWassersteinOne (S.base.metric u)
        (conjugateKernelProbability S.base.metric K hK (has.trans hsu.le) huvb.1 huvb.2 x)
        (conjugateKernelProbability S.base.metric K hK (has.trans hsu.le) huT ht0.le q)).toReal ≤
          (1 : ℝ≥0) * Real.sqrt (u - s) := by
    obtain ⟨_, _, _, _, _, hw⟩ := hsub hx
    rw [riemannianWassersteinOne_comm]
    have hroot : ζ * ρ ≤ Real.sqrt (u - s) := by
      apply Real.le_sqrt_of_sq_le
      have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
      nlinarith only [hh, hΔlo]
    exact hw.le.trans (by change ζ * ρ ≤ (1 : ℝ) * Real.sqrt (u - s); simpa using hroot)
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential S.base.metric K t 0 X.data.basepoint q / 4) := by
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [hpotential]))
  have hagepos : 0 < t - s := (mul_pos hc₀.1 (sq_pos_of_pos hρ.1)).trans_le hage.1
  have hageSmall : t - s ≤ 1 / 10 := by linarith only [hage.2, hρsq]
  have hNq := X.crDom_entropy_lower_small_scale hn A F htime ⟨hδ.1, by linarith only [hδ.2]⟩
    ha hJ hN hstatic ht q hcut hagepos hageSmall
  have hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q := by
    simpa only [sub_sub_cancel] using hNq
  have hsmall' : 32 * (lam / (1 - lam)) * (kernelProfileLipschitz d 1 (-1) : ℝ) ^ 2 * L ≤ 1 := by
    change 32 * (lam / (1 - lam)) * (kernelProfileLipschitz d 1 (-1) : ℝ) ^ 2 *
      (2 * ζ ^ 2 / c₀) ≤ 1
    convert hsmall using 1; ring
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hcomp := crDom_kernel_power_of_transport_slice_mass hlam.1 hlam.2
    (-1) Y 1 L L hsmall' S X.data.isSolution hK hg hflow hcarrier has hsu huvb.1 huT
    huvb.2 ht0.le (by linarith only [hvt, ht0] : v < 0) le_rfl X.data.basepoint q hB
    hmasspos hR (hgap v hvt.le) (hgap t le_rfl) hW hNq' z
  have hk0 : 0 ≤ K X.data.basepoint 0 z s :=
    (hK.positive s 0 has (by linarith only [hsband.2]) le_rfl _ _).le
  have hkq : 0 ≤ K q t z s := (hK.positive s t has (sub_pos.mp hagepos) ht0.le _ _).le
  have hus : 0 < u - s := sub_pos.mpr hsu
  have hc0 : 0 < c₀ := hc₀.1
  have hρn : 0 < ρ ^ d := pow_pos hρ.1 _
  -- the upper power of the age
  have hupPow : (u - s) ^ e ≤ 2 ^ e * ρ ^ d := by
    have hh := Real.rpow_le_rpow hus.le hΔhi he
    rwa [Real.mul_rpow (by norm_num) (sq_nonneg _), crDom_sq_rpow_half hρ.1.le d] at hh
  have hratio : (u - s) ^ e * K X.data.basepoint 0 z s / μ.real B ≤
      (2 ^ e / m) * K X.data.basepoint 0 z s := by
    apply (div_le_iff₀ hmasspos).mpr
    have hh := mul_le_mul_of_nonneg_left hmassReal
      (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e) hm.le) hk0)
    have hh' := mul_le_mul_of_nonneg_right hupPow hk0
    have hid : 2 ^ e / m * K X.data.basepoint 0 z s * (m * ρ ^ d) =
        2 ^ e * ρ ^ d * K X.data.basepoint 0 z s := by
      field_simp
    rw [hid] at hh
    exact hh'.trans hh
  have hpower := Real.rpow_le_rpow
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hus.le _) hk0) hmasspos.le) hratio hlam.1.le
  rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e) hm.le) hk0]
    at hpower
  have hmacro := hcomp.trans (mul_le_mul_of_nonneg_left hpower hCstar.le)
  -- the lower power of the age
  have hlowPow : (c₀ / 2) ^ e * ρ ^ d ≤ (u - s) ^ e := by
    have hh := Real.rpow_le_rpow (by positivity) hΔlo he
    rwa [Real.mul_rpow (by positivity) (sq_nonneg _), crDom_sq_rpow_half hρ.1.le d] at hh
  have hone : (2 / c₀) ^ e * (c₀ / 2) ^ e = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_comm, mul_comm 2 c₀, div_self (by positivity), Real.one_rpow]
  have hlow : ρ ^ d * K q t z s ≤ (2 / c₀) ^ e * ((u - s) ^ e * K q t z s) := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlowPow hkq)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c₀) e)
    calc ρ ^ d * K q t z s = (2 / c₀) ^ e * (c₀ / 2) ^ e * (ρ ^ d * K q t z s) := by
          rw [hone, one_mul]
      _ = (2 / c₀) ^ e * ((c₀ / 2) ^ e * ρ ^ d * K q t z s) := by ring
      _ ≤ _ := hh
  have hfin := hlow.trans (mul_le_mul_of_nonneg_left hmacro
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c₀) e))
  calc ρ ^ Module.finrank ℝ E * X.kernel q t z s ≤
        (2 / c₀) ^ e * (Cstar * ((2 ^ e / m) ^ lam * K X.data.basepoint 0 z s ^ lam)) := hfin
    _ = C * X.kernel X.data.basepoint 0 z s ^ lam := by
        dsimp only [C, K]
        ring

end RicciFlow.Bamler.Structure
