/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJoint
import RicciFlow.Bamler.Structure.SplittingGramBandContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Joint Markov for the weighted fiber energy

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the choice of `(a, t')` after
`eq_int_nabf_4_bound` (line 6941). We prove `SplitFiberWeightedMarkovJointStatementGen`.

Write `w_t = |∇f|⁴ min(|ω_k|², 1)` and `ρ_j = 1/(j+1)`. The cube average of side `2ρ_j` is
dominated by the continuous average `H_j(t, a) = (2ρ_j)^{-k} ∫ φ_j(|y(t,·) - a|_∞) w_t dν_t`,
where `φ_j` is `1` below `ρ_j` and `0` from `ρ_j(1 + ρ_j)`. Each `H_j` is jointly continuous
in `(t, a)` on `[-2,-1] × ℝ^k` (weak continuity of `ν_t` with a jointly continuous test), so
`liminf_j H_j` is a measurable majorant of the weighted fiber energy. By Tonelli,
`∫ H_j(t, a) da ≤ (1 + ρ_j)^k ∫ w_t dν_t`; Fatou and Markov finish.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The cutoff profile -/

/-- The cutoff profile: `1` below `c`, `0` from `c + c²`, linear in between. -/
def jointCutoff (c s : ℝ) : ℝ :=
  min 1 (max 0 ((c + c ^ 2 - s) / c ^ 2))

theorem jointCutoff_nonneg (c s : ℝ) : 0 ≤ jointCutoff c s :=
  le_min zero_le_one (le_max_left _ _)

theorem jointCutoff_le_one (c s : ℝ) : jointCutoff c s ≤ 1 :=
  min_le_left _ _

theorem jointCutoff_eq_one {c s : ℝ} (hc : 0 < c) (hs : s < c) : jointCutoff c s = 1 := by
  have h1 : 1 ≤ (c + c ^ 2 - s) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  exact min_eq_left (h1.trans (le_max_right _ _))

theorem jointCutoff_eq_zero {c s : ℝ} (hc : 0 < c) (hs : c + c ^ 2 ≤ s) :
    jointCutoff c s = 0 := by
  have h0 : (c + c ^ 2 - s) / c ^ 2 ≤ 0 := by
    rw [div_le_iff₀ (by positivity), zero_mul]
    linarith only [hs]
  rw [jointCutoff, max_eq_left h0, min_eq_right zero_le_one]

theorem continuous_jointCutoff (c : ℝ) : Continuous (jointCutoff c) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _))

theorem ofReal_jointCutoff_le_indicator {k : ℕ} {c : ℝ} (hc : 0 < c) (v a : Fin k → ℝ) :
    ENNReal.ofReal (jointCutoff c ‖v - a‖) ≤ (Metric.ball v (c + c ^ 2)).indicator 1 a := by
  by_cases ha : a ∈ Metric.ball v (c + c ^ 2)
  · rw [indicator_of_mem ha, Pi.one_apply]
    exact ENNReal.ofReal_le_one.mpr (jointCutoff_le_one _ _)
  · rw [indicator_of_notMem ha]
    have hd : c + c ^ 2 ≤ ‖v - a‖ := by
      rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at ha
      exact ha
    rw [jointCutoff_eq_zero hc hd, ENNReal.ofReal_zero]

/-- The cutoff has integral at most the volume `(2c(1+c))^k` of the cube of half-side
`c + c²`. -/
theorem lintegral_ofReal_jointCutoff_le {k : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ) :
    ∫⁻ a, ENNReal.ofReal (jointCutoff c ‖v - a‖) ≤
      ENNReal.ofReal ((2 * (c + c ^ 2)) ^ k) := by
  calc ∫⁻ a, ENNReal.ofReal (jointCutoff c ‖v - a‖)
      ≤ ∫⁻ a, (Metric.ball v (c + c ^ 2)).indicator 1 a :=
        lintegral_mono fun a => ofReal_jointCutoff_le_indicator hc v a
    _ = volume (Metric.ball v (c + c ^ 2)) := lintegral_indicator_one measurableSet_ball
    _ = ENNReal.ofReal ((2 * (c + c ^ 2)) ^ k) := by
        rw [Real.volume_pi_ball v (by positivity), Fintype.card_fin]

/-! ## Continuity on the band -/

/-- Weak continuity of the conjugate measures, with a parameter: the moving integral of a
jointly continuous test is continuous (as `continuousOn_parameter_kernel_integral`). -/
theorem ClosedUnitRicciSource.continuousOn_parameter_conjugate_integral
    (X : ClosedUnitRicciSource.{u} E) {a T : ℝ}
    (hK : IsEvolvingHeatKernel X.data.S.base.metric a T X.kernel)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric a T) (haT : a < T)
    {P : Type*} [TopologicalSpace P] {S : Set P} (τ : P → ℝ) (hτ : ContinuousOn τ S)
    (hphys : MapsTo τ S (Icc a T)) (f : P → X.data.M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ univ)) :
    ContinuousOn (fun q => ∫ x, f q x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T X.data.basepoint (τ q)) S := by
  have hμ := (hK.continuousOn_conjugateKernelFiniteFamily hg haT le_rfl
    X.data.basepoint).comp hτ hphys
  intro q hq
  have hh := FiniteMeasure.tendsto_integral_of_continuousOn (hμ q hq)
    (tendsto_id : Tendsto (fun z : P => z) (𝓝[S] q) (𝓝[S] q)) hq hf
  dsimp only [Function.comp_def, id_eq] at hh
  rw [coe_conjugateKernelFiniteFamily hK le_rfl X.data.basepoint (hphys hq)] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [coe_conjugateKernelFiniteFamily hK le_rfl X.data.basepoint (hphys hz)]

/-- The weighted integrand and the coordinates are jointly continuous on `[-2,-1] × M`. -/
theorem ClosedUnitRicciSource.splitWeightedIntegrand_continuousOn {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (ha : X.kernelStart ≤ splittingStart 0 δ 1)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {y : Fin k → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y) :
    ContinuousOn (fun z : ℝ × X.data.M => splitWeightedGradientIntegrandGen X y z.1 z.2)
      (Icc (-2 : ℝ) (-1) ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × X.data.M => fun j => y j z.1 z.2)
      (Icc (-2 : ℝ) (-1) ×ˢ univ) := by
  classical
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hwin : Icc (-2 : ℝ) (-1) ⊆ Icc X.kernelStart 0 :=
    Icc_subset_Icc (by linarith only [ha4]) (by norm_num)
  have hwin' : Icc (-2 : ℝ) (-1) ⊆ Ico X.kernelStart 0 :=
    fun t ht => ⟨(hwin ht).1, by linarith only [ht.2]⟩
  have hband : Icc (-2 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hm := hg.contMDiffOn.mono (prod_mono hwin Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hwin' Subset.rfl)
  have hq := gradient_norm_sq_continuousOn_family X.data.S.base.metric hm
    (fun t => kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) hf
  have hyi (i : Fin k) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (-2 : ℝ) (-1) ×ˢ univ) :=
    (hy.smooth i).mono (prod_mono hband Subset.rfl)
  have hdet : ContinuousOn (fun z : ℝ × X.data.M => (Matrix.of (fun i j : Fin (Fin.last k).val =>
      (X.data.S.base.metric z.1).inner z.2
        (gradientFun (X.data.S.base.metric z.1)
          (splitPrefixCoordinatesGen y (Fin.last k) i z.1) z.2)
        (gradientFun (X.data.S.base.metric z.1)
          (splitPrefixCoordinatesGen y (Fin.last k) j z.1) z.2))).det)
      (Icc (-2 : ℝ) (-1) ×ˢ univ) := by
    refine (continuous_id.matrix_det).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    exact gradient_pairing_continuousOn_family X.data.S.base.metric hm
      (splitPrefixCoordinatesGen y (Fin.last k) i) (splitPrefixCoordinatesGen y (Fin.last k) j)
      (hyi _) (hyi _)
  have hJac := Real.continuous_sqrt.comp_continuousOn hdet
  refine ⟨(hq.pow 2).mul (continuous_min.comp_continuousOn
    ((hJac.pow 2).prodMk continuousOn_const)), ?_⟩
  exact continuousOn_pi.mpr fun j => (hyi j).continuousOn

/-! ## One row -/

/-- **Joint Markov on one normalized row.** -/
theorem ClosedUnitRicciSource.splitWeightedMarkovJoint {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (ha : X.kernelStart ≤ splittingStart 0 δ 1)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {y : Fin k → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (C L : ℝ) (hL : 0 < L) (hC : splitWeightedEnergyTimeIntegralGen X y ≤ ENNReal.ofReal C) :
    volume {p : ℝ × (Fin k → ℝ) | p.1 ∈ Ioo (-2 : ℝ) (-1) ∧
      ENNReal.ofReal L < splitFiberEnergyWeightedGen X y p.1 p.2} ≤
      ENNReal.ofReal (C / L) := by
  classical
  obtain ⟨hWc, hYc⟩ := X.splitWeightedIntegrand_continuousOn htime hδ ha hJ hy
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hprob (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) :=
    hK.isProbabilityMeasure_conjugate (by linarith only [ht.1, ha4]) (by linarith only [ht.2])
      le_rfl X.data.basepoint
  -- Notation.
  let ν : ℝ → Measure X.data.M := fun t =>
    conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
  let W : ℝ → X.data.M → ℝ := fun t x => splitWeightedGradientIntegrandGen X y t x
  let Y : ℝ → X.data.M → Fin k → ℝ := fun t x j => y j t x
  have hW0 (t : ℝ) (x : X.data.M) : 0 ≤ W t x :=
    mul_nonneg (sq_nonneg _) (le_min (sq_nonneg _) zero_le_one)
  have hWt (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) : Continuous (W t) :=
    hWc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ _⟩
  have hYt (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) : Continuous (Y t) :=
    hYc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ _⟩
  let c : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hc (j : ℕ) : 0 < c j := by positivity
  let B : Set (ℝ × (Fin k → ℝ)) := Icc (-2 : ℝ) (-1) ×ˢ univ
  let G : ℕ → ℝ × (Fin k → ℝ) → X.data.M → ℝ := fun j q x =>
    jointCutoff (c j) ‖Y q.1 x - q.2‖ * W q.1 x
  let H : ℕ → ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun j => B.piecewise
    (fun q => ENNReal.ofReal (((2 * c j) ^ k)⁻¹ * ∫ x, G j q x ∂ν q.1)) (fun _ => 0)
  -- Continuity and measurability of the majorants.
  have hGc (j : ℕ) : ContinuousOn (Function.uncurry (G j)) (B ×ˢ univ) := by
    let π : (ℝ × (Fin k → ℝ)) × X.data.M → ℝ × X.data.M := fun w => (w.1.1, w.2)
    have hπ : Continuous π := continuous_fst.fst.prodMk continuous_snd
    have hmaps : MapsTo π (B ×ˢ univ) (Icc (-2 : ℝ) (-1) ×ˢ univ) :=
      fun w hw => ⟨hw.1.1, mem_univ _⟩
    have hY' := hYc.comp hπ.continuousOn hmaps
    have hW' := hWc.comp hπ.continuousOn hmaps
    exact ((continuous_jointCutoff (c j)).comp_continuousOn
      ((hY'.sub continuous_fst.snd.continuousOn).norm)).mul hW'
  have hHm (j : ℕ) : Measurable (H j) := by
    have hint := X.continuousOn_parameter_conjugate_integral hK hg (by linarith only [ha4])
      Prod.fst continuousOn_fst
      (fun q hq => ⟨by linarith only [hq.1.1, ha4], by linarith only [hq.1.2]⟩) (G j) (hGc j)
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hint))
      continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  -- The majorant as a nonnegative integral.
  have hHeq (j : ℕ) (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) (a : Fin k → ℝ) :
      H j (t, a) = ENNReal.ofReal (((2 * c j) ^ k)⁻¹) *
        ∫⁻ x, ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x)
          ∂ν t := by
    have := hprob t ht
    have hcont : Continuous (fun x => G j (t, a) x) :=
      ((continuous_jointCutoff (c j)).comp (((hYt t ht).sub continuous_const).norm)).mul
        (hWt t ht)
    have hi : Integrable (fun x => G j (t, a) x) (ν t) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[ν t] fun x => G j (t, a) x :=
      ae_of_all _ fun x => mul_nonneg (jointCutoff_nonneg _ _) (hW0 t x)
    have hp : H j (t, a) =
        ENNReal.ofReal (((2 * c j) ^ k)⁻¹ * ∫ x, G j (t, a) x ∂ν t) :=
      piecewise_eq_of_mem B _ _ (show (t, a) ∈ B from ⟨ht, mem_univ _⟩)
    rw [hp, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) _)),
      ofReal_integral_eq_lintegral_ofReal hi hnn]
    congr 1
    exact lintegral_congr fun x => ENNReal.ofReal_mul (jointCutoff_nonneg _ _)
  -- Tonelli in the parameter `a`.
  have hTon (j : ℕ) (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) :
      ∫⁻ a, H j (t, a) ≤
        ENNReal.ofReal ((1 + c j) ^ k) * ∫⁻ x, ENNReal.ofReal (W t x) ∂ν t := by
    have := hprob t ht
    have hm1 : Measurable (fun z : (Fin k → ℝ) × X.data.M =>
        ENNReal.ofReal (jointCutoff (c j) ‖Y t z.2 - z.1‖)) :=
      ENNReal.measurable_ofReal.comp ((continuous_jointCutoff (c j)).comp
        (((hYt t ht).comp continuous_snd).sub continuous_fst).norm).measurable
    have hm2 : Measurable (fun z : (Fin k → ℝ) × X.data.M => ENNReal.ofReal (W t z.2)) :=
      ENNReal.measurable_ofReal.comp ((hWt t ht).comp continuous_snd).measurable
    have hmeas : AEMeasurable (Function.uncurry fun (a : Fin k → ℝ) (x : X.data.M) =>
        ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x))
        ((volume : Measure (Fin k → ℝ)).prod (ν t)) := (hm1.mul hm2).aemeasurable
    have hkey : ((2 * c j) ^ k)⁻¹ * (2 * (c j + c j ^ 2)) ^ k = (1 + c j) ^ k := by
      rw [show 2 * (c j + c j ^ 2) = 2 * c j * (1 + c j) by ring, mul_pow (2 * c j),
        inv_mul_cancel_left₀ (pow_ne_zero _ (by positivity))]
    calc ∫⁻ a, H j (t, a)
        = ∫⁻ a, ENNReal.ofReal (((2 * c j) ^ k)⁻¹) *
            ∫⁻ x, ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x)
              ∂ν t := lintegral_congr fun a => hHeq j t ht a
      _ = ENNReal.ofReal (((2 * c j) ^ k)⁻¹) * ∫⁻ a,
            ∫⁻ x, ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x)
              ∂ν t := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (((2 * c j) ^ k)⁻¹) * ∫⁻ x,
            (∫⁻ a, ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x))
              ∂ν t := by rw [lintegral_lintegral_swap hmeas]
      _ = ENNReal.ofReal (((2 * c j) ^ k)⁻¹) * ∫⁻ x,
            (∫⁻ a, ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖)) * ENNReal.ofReal (W t x)
              ∂ν t := by
          congr 1
          exact lintegral_congr fun x => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((2 * c j) ^ k)⁻¹) * ∫⁻ x,
            ENNReal.ofReal ((2 * (c j + c j ^ 2)) ^ k) * ENNReal.ofReal (W t x) ∂ν t :=
          mul_le_mul_right (lintegral_mono fun x =>
            mul_le_mul_left (lintegral_ofReal_jointCutoff_le (hc j) (Y t x)) _) _
      _ = ENNReal.ofReal ((1 + c j) ^ k) * ∫⁻ x, ENNReal.ofReal (W t x) ∂ν t := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) _)), hkey]
  -- The cube averages along `ρ_j = c j` are below the majorants.
  have hctend : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => hc j⟩
  have hlow (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) (a : Fin k → ℝ) :
      splitFiberEnergyWeightedGen X y t a ≤ liminf (fun j => H j (t, a)) atTop := by
    have ht' : t ∈ Icc (-2 : ℝ) (-1) := Ioo_subset_Icc_self ht
    let F : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) *
      ∫⁻ x in {x | ∀ j, |y j t x - a j| < ρ}, ENNReal.ofReal (W t x) ∂ν t
    have h1 : splitFiberEnergyWeightedGen X y t a = liminf F (𝓝[>] 0) := rfl
    rw [h1]
    refine (hctend.liminf_le_liminf_comp (u := F)).trans
      (liminf_le_liminf (Eventually.of_forall fun j => ?_))
    change ENNReal.ofReal (((2 * c j) ^ k)⁻¹) *
      ∫⁻ x in {x | ∀ i, |y i t x - a i| < c j}, ENNReal.ofReal (W t x) ∂ν t ≤ H j (t, a)
    rw [hHeq j t ht' a]
    refine mul_le_mul_right ?_ _
    have hmeas : Measurable (fun x => ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) *
        ENNReal.ofReal (W t x)) :=
      (ENNReal.measurable_ofReal.comp ((continuous_jointCutoff (c j)).comp
        (((hYt t ht').sub continuous_const).norm)).measurable).mul
        (ENNReal.measurable_ofReal.comp (hWt t ht').measurable)
    refine le_trans (setLIntegral_mono hmeas fun x hx => ?_) (setLIntegral_le_lintegral _ _)
    have hn : ‖Y t x - a‖ < c j := by
      refine (pi_norm_lt_iff (hc j)).mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hx i
    change ENNReal.ofReal (W t x) ≤
      ENNReal.ofReal (jointCutoff (c j) ‖Y t x - a‖) * ENNReal.ofReal (W t x)
    rw [jointCutoff_eq_one (hc j) hn, ENNReal.ofReal_one, one_mul]
  -- Fatou, Tonelli in time and Markov.
  let h : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun p => liminf (fun j => H j p) atTop
  have hhm : Measurable h := Measurable.liminf hHm
  let μ : Measure (ℝ × (Fin k → ℝ)) := volume.restrict (Ioo (-2 : ℝ) (-1) ×ˢ univ)
  have hμ : μ = (volume.restrict (Ioo (-2 : ℝ) (-1))).prod (volume : Measure (Fin k → ℝ)) := by
    change volume.restrict _ = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint (j : ℕ) :
      ∫⁻ p, H j p ∂μ ≤ ENNReal.ofReal ((1 + c j) ^ k) * ENNReal.ofReal C := by
    rw [hμ, lintegral_prod _ (hHm j).aemeasurable]
    calc ∫⁻ t in Ioo (-2 : ℝ) (-1), ∫⁻ a, H j (t, a)
        ≤ ∫⁻ t in Ioo (-2 : ℝ) (-1),
            ENNReal.ofReal ((1 + c j) ^ k) * ∫⁻ x, ENNReal.ofReal (W t x) ∂ν t :=
          setLIntegral_mono' measurableSet_Ioo fun t ht => hTon j t (Ioo_subset_Icc_self ht)
      _ = ENNReal.ofReal ((1 + c j) ^ k) * splitWeightedEnergyTimeIntegralGen X y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 + c j) ^ k) * ENNReal.ofReal C := mul_le_mul_right hC _
  have hlim : Tendsto (fun j => ENNReal.ofReal ((1 + c j) ^ k) * ENNReal.ofReal C) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    have h0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Continuous (fun x : ℝ => (1 + x) ^ k) := by fun_prop
    have h1 : Tendsto (fun j => (1 + c j) ^ k) atTop (𝓝 1) := by
      have := (hcont.tendsto 0).comp h0
      simpa only [Function.comp_def, add_zero, one_pow] using this
    have h2 : Tendsto (fun j => ENNReal.ofReal ((1 + c j) ^ k) * ENNReal.ofReal C) atTop
        (𝓝 (ENNReal.ofReal 1 * ENNReal.ofReal C)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.ofReal_one, one_mul] at h2
  have hInt : ∫⁻ p, h p ∂μ ≤ ENNReal.ofReal C :=
    calc ∫⁻ p, h p ∂μ ≤ liminf (fun j => ∫⁻ p, H j p ∂μ) atTop := lintegral_liminf_le hHm
      _ ≤ liminf (fun j => ENNReal.ofReal ((1 + c j) ^ k) * ENNReal.ofReal C) atTop :=
          liminf_le_liminf (Eventually.of_forall hint)
      _ = ENNReal.ofReal C := hlim.liminf_eq
  have hsub : {p : ℝ × (Fin k → ℝ) | p.1 ∈ Ioo (-2 : ℝ) (-1) ∧
      ENNReal.ofReal L < splitFiberEnergyWeightedGen X y p.1 p.2} ⊆
      {p | ENNReal.ofReal L ≤ h p} ∩ (Ioo (-2 : ℝ) (-1) ×ˢ univ) :=
    fun p hp => ⟨(hp.2.trans_le (hlow p.1 hp.1 p.2)).le, hp.1, mem_univ _⟩
  calc _ ≤ volume ({p | ENNReal.ofReal L ≤ h p} ∩ (Ioo (-2 : ℝ) (-1) ×ˢ univ)) :=
        measure_mono hsub
    _ = μ {p | ENNReal.ofReal L ≤ h p} :=
        (Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)).symm
    _ ≤ (∫⁻ p, h p ∂μ) / ENNReal.ofReal L :=
        meas_ge_le_lintegral_div hhm.aemeasurable (ENNReal.ofReal_pos.mpr hL).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal L := by gcongr
    _ = ENNReal.ofReal (C / L) := (ENNReal.ofReal_div_of_pos hL).symm

/-- **Joint Markov for the weighted fiber energy.** Fatou along `ρ_j ↓ 0`, Tonelli on
`ℝ × ℝ^k`, Markov. -/
theorem splitFiberWeightedMarkovJointGen (n : ℕ) :
    SplitFiberWeightedMarkovJointStatementGen.{u} E n := by
  intro _ _ _ X δ y hrows i C L hL hC
  exact (X i).splitWeightedMarkovJoint (hrows.time_eq i)
    ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩ (hrows.kernel_start i) (hrows.regular i)
    (hrows.split i) C L hL hC

end RicciFlow.Bamler.Structure
