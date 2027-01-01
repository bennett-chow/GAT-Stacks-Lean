/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedTimeSlice
import RicciFlow.MeasureTheory.Integral.WeightedInterpolation

/-! # Weighted bracket error from its unweighted error at the actual scale -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At backward scale `r²`, the weighted scalar error is controlled by the
square root of its actual unweighted error. Its other factor is explicit
and uses only the outer Nash lower bound and the arbitrary real anchor. -/
theorem integral_exp_abs_bracket_sub_at_scale_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b) (p : M) (W : ℝ)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let t := T - r ^ 2
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
    (∫ x, |w x - W| * Real.exp (α * f x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      Real.sqrt (∫ x, |w x - W| ∂conjugateKernelMeasure S.base.metric K T p t) *
        Real.sqrt (weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y +
          |W| * Real.exp (11 * (Module.finrank ℝ E : ℝ))) := by
  let n : ℝ := Module.finrank ℝ E
  let t := T - r ^ 2
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
  let R := metricScalarAt (S.base.metric t)
  let e := fun x => Real.exp (2 * α * f x)
  let ν := conjugateKernelMeasure S.base.metric K T p t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    dsimp only [t]
    constructor <;> linarith only [hr2]
  have hat : a < t := by dsimp only [t]; linarith only [ha, hr2]
  have hsmall : α * (5120 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have h2small : 2 * α ∈ Icc (0 : ℝ) (1 / (2560 * (n + 2))) := by
    refine ⟨mul_nonneg (by norm_num) hα.1, (le_div_iff₀ (by positivity)).mpr ?_⟩
    nlinarith only [hsmall]
  have h2half : 2 * α ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨h2small.1, ?_⟩
    nlinarith only [hsmall, mul_nonneg hn hα.1]
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hw : Continuous w :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t) hf).continuous
  have hR : Continuous R := (metricScalar_smooth (S.base.metric t)).continuous
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ x, e x ∂ν) ≤ Real.exp (11 * n) := by
    have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
      ha hr hTb ht p h2half
    exact hm.trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (show 0 ≤ 11 * n by positivity)
        (h2half.2.trans (by norm_num))))
  have hbound := integral_abs_bracket_scalar_at_scale_le S hS hflow hcarrier hg hK
    ha hr hTb p h2small hN
  have hV : Integrable (fun x => (|w x| + |(T - t) * R x|) * e x) ν :=
    hi ((hw.abs.add (continuous_const.mul hR).abs).mul he)
  have hX : Integrable (fun x => |w x - W| * e x) ν :=
    hi ((hw.sub continuous_const).abs.mul he)
  have hX0 : Integrable (fun x => |w x - W|) ν := hi (hw.sub continuous_const).abs
  have hdom : (∫ x, |w x - W| * e x ∂ν) ≤
      weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y + |W| * Real.exp (11 * n) := by
    calc
      _ ≤ ∫ x, (|w x| + |(T - t) * R x|) * e x + |W| * e x ∂ν := by
        apply integral_mono hX (hV.add ((hi he).const_mul |W|))
        intro x
        have hab : |w x - W| ≤ |w x| + |(T - t) * R x| + |W| :=
          (abs_sub (w x) W).trans (by linarith only [abs_nonneg ((T - t) * R x)])
        have hh := mul_le_mul_of_nonneg_right hab (Real.exp_pos (2 * α * f x)).le
        dsimp only [e] at hh ⊢
        simpa only [Pi.add_apply, add_mul] using hh
      _ = (∫ x, (|w x| + |(T - t) * R x|) * e x ∂ν) + |W| * (∫ x, e x ∂ν) := by
        rw [integral_add hV ((hi he).const_mul |W|), integral_const_mul]
      _ ≤ _ := add_le_add hbound (mul_le_mul_of_nonneg_left hmass (abs_nonneg W))
  have hh := integrable_exp_weight_and_integral_le_sqrt α
    hX0 hX (fun x => abs_nonneg (w x - W))
  exact hh.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdom) (Real.sqrt_nonneg _))

end RicciFlow.Bamler.Structure
