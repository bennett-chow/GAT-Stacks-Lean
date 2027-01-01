/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CommonReferenceKernelL2Transfer

/-! # Scale-free L2-to-L1 kernel transfer at a common earlier reference

The same native two-pole comparison as `integral_abs_le_common_reference_kernel_l2`,
with the absolute scalar floor and absolute age replaced by the scale-free
scalar floor `-1 / (r - s)` and a relative age `t₀ - s ≤ 2 (r - s)`. This is the
analytic input of Bamler III (arXiv:2009.03243v2),
`Lem_splitting_map_HE_control_beyond`, at an arbitrary small scale.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A true two-pole comparison transfers an original L2 norm at an arbitrary
scale: only the scale-free scalar floor and relative age are used. -/
theorem integral_abs_le_common_reference_kernel_l2_scaled
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - (1 / 4 : ℝ)) / (1 - 0)) /
      (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) *
        (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (hage : t₀ - s ≤ 2 * (r - s)) (p q : M)
    (hRnorm : ∀ x, -1 / (r - s) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s t₀ p)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) ht₀ ht₀b p)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) ht₁ ht₁b q)).toReal
        ≤ D * Real.sqrt (r - s))
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K t₁ q s) ≤
      (weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) Y D L0 L1 *
        Real.sqrt (Real.exp 3)) *
      Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K t₀ p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K t₀ p s
  let μ := conjugateKernelMeasure g K t₁ q s
  let f := kernelPotential g K s t₀ p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) Y D L0 L1
  have hst₀ : s < t₀ := hsr.trans_le ht₀
  have hst₁ : s < t₁ := hsr.trans_le ht₁
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst₀.le ht₀b p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hst₀ ht₀b p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-1) Y D L0 L1 (by simpa only [hdim, Nat.cast_ofNat] using hsmall)
    S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b p q hRnorm hL0 hL1 hW (Or.inl hN)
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
  have hexp := integral_exp_kernelPotential_le S hS ((Ioo_subset_Ioo le_rfl ht₀b).trans hflow)
    hg hK has hst₀ ht₀b p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hRnorm
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hratio : (t₀ - s) * (1 / (r - s)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ hrs]
    exact hage
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤ Real.exp 3 := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    have hid : ((4 : ℝ) - (t₀ - s) * (-1 / (r - s))) * (1 / 2) =
        (4 + (t₀ - s) * (1 / (r - s))) / 2 := by ring
    simp only [hdim, Nat.cast_ofNat]
    rw [hid]
    linarith only [hratio]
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
    _ = _ := by dsimp only [C]; ring

end RicciFlow.Bamler.Structure
