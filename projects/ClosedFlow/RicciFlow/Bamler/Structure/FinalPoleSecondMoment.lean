/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.ConservedMean
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Original-kernel moments at a shifted final pole

At reference time zero both conjugate probabilities are actual Dirac measures.
The native weighted comparison therefore has zero waiting gaps. The sharp
exponential moment and Cauchy--Schwarz transfer an original-pole squared error
to an L1 error at any final pole of bounded final distance. Kernel Poincare
and genuine heat reproduction then bound its coordinate second moment.
The second-moment convention agrees with Ricci Solitons in Dimensions Four
and Higher (MSM293), tex/Chapter-06.tex, Thm_Poincare and
eq_Poincare_no_average. This is a quantitative input to Bamler III, arXiv:2009.03243v2,
`Cl_x_p_i_existence` and `Lem_weak_bckwds_pseudo`, with the same supplied kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- The fixed comparison coefficient for all times in the original unit band. -/
def finalPoleL2TransferConstant (Y : ℝ) (D : ℝ≥0) : ℝ :=
  weightedKernelComparisonConstant 4 (1 / 4) 0 (-2) Y D 0 0 * Real.sqrt (Real.exp 3)

theorem finalPoleL2TransferConstant_pos (Y : ℝ) (D : ℝ≥0) :
    0 < finalPoleL2TransferConstant Y D :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.mpr (Real.exp_pos _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual shifted-pole L1 control by the original-pole L2 error. The
comparison and exponential moment are derived on the original source. -/
theorem integral_abs_le_final_pole_l2
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a 0)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (has : a ≤ s) (hs : s ∈ Icc (-2 : ℝ) (-1)) (p q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s 0 p)
    (hD : (riemannianEDistOf (S.base.metric 0) p q).toReal ≤ D)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K 0 q s) ≤
      finalPoleL2TransferConstant Y D *
        Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K 0 p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K 0 p s
  let μ := conjugateKernelMeasure g K 0 q s
  let f := kernelPotential g K s 0 p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant 4 (1 / 4) 0 (-2) Y D 0 0
  have hs0 : s < 0 := by linarith only [hs.2]
  have ha0 : a ≤ 0 := has.trans hs0.le
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hs0 le_rfl p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hR' (x : M) : -2 / (0 - s) ≤ metricScalarAt (g s) x := by
    have hτ : 0 < 0 - s := sub_pos.mpr hs0
    exact ((div_le_iff₀ hτ).mpr (by linarith only [hs.1] : (-2 : ℝ) ≤ -1 * (0 - s))).trans
      (hR x)
  have hW : (riemannianWassersteinOne (g 0)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl p)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl q)).toReal ≤
        D * Real.sqrt (0 - s) := by
    simp only [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac]
    have hroot : (1 : ℝ) ≤ Real.sqrt (0 - s) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [hs.2]
    exact hD.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hroot D.coe_nonneg)
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-2) Y D 0 0 (by simp) S hS hK hg hflow hcarrier has hs0
    le_rfl le_rfl le_rfl le_rfl p q hR' (by simp) (by simp) hW (Or.inl hN)
  have hdom : μ ≤ ENNReal.ofReal C • ν.withDensity (fun x => ENNReal.ofReal (w x)) := by
    have hh := hcomp
    simp only [SolutionOn.family_metric, hdim, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      withDensity_const, one_smul] at hh
    convert! (postTransparency := .all) hh using 1
  let _ : IsFiniteMeasureOnCompacts ν := inferInstance
  have hiw : Integrable (fun x => |ψ x|) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => |ψ x| * w x) ν := by
      convert! (postTransparency := .all)
        (hψ.abs.mul hw).integrable_of_hasCompactSupport (μ := ν)
          (HasCompactSupport.of_compactSpace _) using 1
    simpa only [ENNReal.toReal_ofReal (hw0 _)] using hi
  have hmeasure := integral_mono_measure hdom
    (Eventually.of_forall (fun x => abs_nonneg (ψ x)))
    (hiw.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hmeasure
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hmeasure
  have he : Continuous (fun x => Real.exp ((1 / 2 : ℝ) * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν)
    ((hψ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => sq_nonneg (ψ x)) (fun x => Real.exp_nonneg ((1 / 2 : ℝ) * f x))
  have hsqrt (x : M) : Real.sqrt (Real.exp ((1 / 2 : ℝ) * f x)) = w x := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs, hsqrt] at hcs
  have hexp := integral_exp_kernelPotential_le S hS hflow hg hK has hs0 le_rfl p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤ Real.exp 3 := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    simp only [hdim, Nat.cast_ofNat]
    linarith only [hs.1]
  have hcs3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp3)
    (Real.sqrt_nonneg (∫ x, ψ x ^ 2 ∂ν)))
  have hcomm : (∫ x, w x * |ψ x| ∂ν) = ∫ x, |ψ x| * w x ∂ν := by
    congr 1
    funext x
    exact mul_comm _ _
  rw [hcomm] at hmeasure
  change (∫ x, |ψ x| ∂μ) ≤ _
  calc
    _ ≤ C * (∫ x, |ψ x| * w x ∂ν) := hmeasure
    _ ≤ C * (Real.sqrt (∫ x, ψ x ^ 2 ∂ν) * Real.sqrt (Real.exp 3)) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by dsimp only [finalPoleL2TransferConstant, C]; ring

/-- A genuinely caloric coordinate through time zero has the sharp limiting
second moment at every bounded-distance final pole. Its error is measured
only at the original pole; the terminal coordinate is retained explicitly. -/
theorem caloric_second_moment_le_final_pole_error
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a 0)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (has : a ≤ s) (hs : s ∈ Icc (-2 : ℝ) (-1)) (p q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s 0 p)
    (hD : (riemannianEDistOf (S.base.metric 0) p q).toReal ≤ D)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {u : ℝ → M → ℝ}
    (hu : IsHeatSolution S.base.metric s 0 φ u) :
    (∫ x, φ x ^ 2 ∂conjugateKernelMeasure S.base.metric K 0 q s) ≤
      2 * (0 - s) * (1 + finalPoleL2TransferConstant Y D *
        Real.sqrt (∫ x, (normGradSqFun (S.base.metric s) φ x - 1) ^ 2
          ∂conjugateKernelMeasure S.base.metric K 0 p s)) + u 0 q ^ 2 := by
  let g := S.base.metric
  let μ := conjugateKernelMeasure g K 0 q s
  let G := normGradSqFun (g s) φ
  have hs0 : s < 0 := by linarith only [hs.2]
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl q
  have hG : Continuous G := (normGradSqFun_contMDiff (g s) hφ).continuous
  have hGi : Integrable G μ :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiffi : Integrable (fun x => |G x - 1|) μ :=
    (hG.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have herror := integral_abs_le_final_pole_l2 hdim Y D S hS hK hg hflow hcarrier
    has hs p q hR hN hD (fun x => G x - 1) (hG.sub continuous_const)
  have hgrad : (∫ x, G x ∂μ) ≤ 1 + ∫ x, |G x - 1| ∂μ := by
    have hh := integral_mono hGi ((integrable_const (1 : ℝ)).add hdiffi)
      (fun x => by linarith only [le_abs_self (G x - 1)] : ∀ x, G x ≤ 1 + |G x - 1|)
    simp only [Pi.add_apply] at hh
    rw [integral_add (integrable_const _) hdiffi, integral_const, probReal_univ, one_smul] at hh
    exact hh
  have hSR : ∀ t ∈ Ioo s 0, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g t) x V V ≤ deriv (fun r => (g r).inner x V V) t := by
    intro t ht x V
    have hh := (metricDerivAt S hS ⟨t, hflow ⟨has.trans_lt ht.1, ht.2⟩⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hp := (kernelEvolution_two_poincare hK hg has hs0 le_rfl φ hφ hSR q).2
  change ProbabilityTheory.variance φ μ ≤ 2 * (0 - s) * ∫ x, G x ∂μ at hp
  have hmean : (∫ x, φ x ∂μ) = u 0 q := by
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hs0 le_rfl hu
      0 ⟨hs0.le, le_rfl⟩ q
    rw [hK.kernelEvolution_eq_integral has hs0.le le_rfl q φ] at hh
    exact hh.symm
  have hLp : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.variance_eq_sub hLp] at hp
  change (∫ x, φ x ^ 2 ∂μ) - (∫ x, φ x ∂μ) ^ 2 ≤ _ at hp
  rw [hmean] at hp
  have hsum : 1 + (∫ x, |G x - 1| ∂μ) ≤ 1 +
      finalPoleL2TransferConstant Y D * Real.sqrt (∫ x, (G x - 1) ^ 2
        ∂conjugateKernelMeasure g K 0 p s) := by linarith only [herror]
  have hh := mul_le_mul_of_nonneg_left (hgrad.trans hsum)
    (by positivity : 0 ≤ 2 * (0 - s))
  linarith only [hp, hh]

/-- Actual strong-coordinate specialization on every time of the unit band.
The original diagonal Gram-square error is derived, not assumed small. -/
theorem IsStrongSplittingMap.caloric_second_moment_le_at_final_pole
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s δ : ℝ} {p : M} {k : ℕ}
    {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K 0 δ 1 p y)
    (hK : IsEvolvingHeatKernel S.base.metric a 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a 0)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (ha : a ≤ splittingStart 0 δ 1) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 128)
    (hs : s ∈ Icc (-2 : ℝ) (-1)) (q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s 0 p)
    (hD : (riemannianEDistOf (S.base.metric 0) p q).toReal ≤ D)
    (j : Fin k) (hu : IsHeatSolution S.base.metric s 0 (y j s) (y j)) :
    (∫ x, y j s x ^ 2 ∂conjugateKernelMeasure S.base.metric K 0 q s) ≤
      2 * (0 - s) * (1 + finalPoleL2TransferConstant Y D *
        Real.sqrt (9 * Real.sqrt (18 * δ))) + y j 0 q ^ 2 := by
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hsmall]
  have hsband : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hs.1, hs.2, hinv, hsmall]
  have has : a ≤ s := ha.trans hsband.1
  have hφ := splitting_component_contMDiff (hy.smooth j) hsband
  have hflow' : Ioo (splittingStart 0 δ 1) 0 ⊆ J.regular := by
    intro t ht
    exact hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hcarrier' : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ J.carrier := by
    intro t ht
    apply hcarrier
    refine ⟨ha.trans ht.1, ?_⟩
    have hh := ht.2
    simp only [splittingEnd, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hδ]
  have hsε : s ∈ Icc (splittingStart 0 (1 / 2) 1) (splittingEnd 0 (1 / 2) 1) := by
    norm_num [splittingStart, splittingEnd]
    exact ⟨hs.1, by linarith only [hs.2]⟩
  have herror := hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha le_rfl
    hflow' hcarrier' hδ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num; exact hsmall) (by norm_num : (0 : ℝ) < 1) hsε
    (by norm_num : (2 : ℝ) ∈ Icc (1 : ℝ) (1 / 2 : ℝ)⁻¹) j j
  have herror' : (∫ x, (normGradSqFun (S.base.metric s) (y j s) x - 1) ^ 2
      ∂conjugateKernelMeasure S.base.metric K 0 p s) ≤ 9 * Real.sqrt (18 * δ) := by
    have harg : 9 * δ / (1 / 2 : ℝ) = 18 * δ := by ring
    norm_num only [ite_true, harg, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
      Real.rpow_two, sq_abs] at herror
    simpa only [normGradSqFun, gradient_eq_gradFun, mul_comm] using herror
  have hh := caloric_second_moment_le_final_pole_error hdim Y D S hS hK hg
    hflow hcarrier has hs p q hR hN hD hφ hu
  apply hh.trans
  have hp := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herror')
    (finalPoleL2TransferConstant_pos Y D).le
  have hsum : 1 + finalPoleL2TransferConstant Y D * Real.sqrt
      (∫ x, (normGradSqFun (S.base.metric s) (y j s) x - 1) ^ 2
        ∂conjugateKernelMeasure S.base.metric K 0 p s) ≤
      1 + finalPoleL2TransferConstant Y D * Real.sqrt (9 * Real.sqrt (18 * δ)) := by
    linarith only [hp]
  have hm := mul_le_mul_of_nonneg_left hsum
    (by linarith only [hs.2] : 0 ≤ 2 * (0 - s))
  linarith only [hm]

end RicciFlow.Bamler.Structure
