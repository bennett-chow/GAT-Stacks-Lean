/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeightedGradientEnergy
import RicciFlow.Bamler.Structure.AlmostRadialWeightedPotentialEnergy
import RicciFlow.Bamler.Structure.AlmostRadialWeightedEnergyParameters

/-! # Common doubled-weight majorant for radial energy defects -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A common actual doubled-weight energy dominating both the third defect
and the fifth integrand, with a dimension-only coordinate count bound. -/
theorem IsStrongSplittingMap.almostRadial_doubled_weight_majorant_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E))
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T r p y
    let F := fun t => ∫ x,
      (normGradSqFun (S.base.metric t) (q t) x + 4 * |q t x|) *
        Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        almostRadialWeightedEnergyBound (Module.finrank ℝ E) Y ε * r ^ 4 := by
  classical
  let g := S.base.metric
  let N := Module.finrank ℝ E
  let q := almostRadialPotential g K T r p y
  let Q := fun t x => normGradSqFun (g t) (q t) x
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let w := fun t x => Real.exp (2 * α * kernelPotential g K t T p x)
  let A := fun (u : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, u t x ∂ν t
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hη0 : 0 < min ε (1 / 8 : ℝ) := lt_min hε.1 (by norm_num)
  have hηε : min ε (1 / 8 : ℝ) ≤ ε := min_le_left _ _
  have hη1 := hηε.trans_lt hε.2
  have hηsq : (min ε (1 / 8 : ℝ)) ^ 2 ≤ min ε (1 / 8) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hhalf : δ ≤ ε / 2 := by linarith only [hsmall, hηsq, hηε]
  have hδε : δ ≤ ε := by linarith only [hhalf, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨(htime ht).1, ht.2.trans_lt horder.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
        (prod_mono hbefore Subset.rfl)).continuousOn)
  have hQw : ContinuousOn (Function.uncurry (fun t x => Q t x * w t x))
      (Icc s d ×ˢ univ) := hQc.mul hw
  have hPw : ContinuousOn (Function.uncurry (fun t x => |q t x| * w t x))
      (Icc s d ×ˢ univ) := hq.continuousOn.abs.mul hw
  have hFc : ContinuousOn (Function.uncurry (fun t x => (Q t x + 4 * |q t x|) * w t x))
      (Icc s d ×ˢ univ) := (hQc.add (continuousOn_const.mul hq.continuousOn.abs)).mul hw
  have hFt := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb p htime _ hFc
  have hQb := hy.almostRadial_doubled_weight_gradient_energy_integrable_and_le
    hss hS hK hg ha hTb hflow hε hsmall hα hanchor
  have hquarter : δ ≤ (min ε (1 / 4)) ^ 2 / 2 := hsmall.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_min hε.1.le (by norm_num))
      (min_le_min_left ε (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)) 2) (by norm_num))
  have hα8 : α ≤ 1 / 8 := by
    apply hα.2.trans
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
    have hn := Nat.cast_nonneg (α := ℝ) N
    linarith only [hn]
  have hPb := hy.almostRadial_doubled_weight_abs_integrable_and_le
    hss hS hK hg ha hTb hflow hε hquarter ⟨hα.1, hα8⟩ hanchor
  have hQi := (intervalIntegrable_iff_integrableOn_Icc_of_le horder.1.le).mpr hQb.1
  have hPi := (intervalIntegrable_iff_integrableOn_Icc_of_le horder.1.le).mpr hPb.1
  have hsum : A (fun t x => (Q t x + 4 * |q t x|) * w t x) =
      A (fun t x => Q t x * w t x) + 4 * A (fun t x => |q t x| * w t x) := by
    calc
      _ = ∫ t in s..d, ((∫ x, Q t x * w t x ∂ν t) +
          4 * ∫ x, |q t x| * w t x ∂ν t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le horder.1.le] at ht
        let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
        have hi (u : ℝ → M → ℝ)
            (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
            Integrable (u t) (ν t) :=
          (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp only [add_mul, mul_assoc]
        rw [integral_add (hi (fun t x => Q t x * w t x) hQw)
          ((hi (fun t x => |q t x| * w t x) hPw).const_mul 4), integral_const_mul]
      _ = _ := by
        rw [intervalIntegral.integral_add hQi (hPi.const_mul 4),
          intervalIntegral.integral_const_mul]
  have hwk : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : (k : ℝ) ≤ N := by
    exact_mod_cast hwk.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk 2
  refine ⟨hFt.integrableOn_Icc, ?_⟩
  change A (fun t x => (Q t x + 4 * |q t x|) * w t x) ≤ _
  rw [hsum]
  have hGcoeff : 32 * selfsimilarWeightedEnergyBound N Y ε +
      448 * (k : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (N : ℝ))) ≤
      32 * selfsimilarWeightedEnergyBound N Y ε +
        448 * (N : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (N : ℝ))) := by
    nlinarith only [mul_le_mul_of_nonneg_right hksq (Real.sqrt_nonneg
      (Real.exp (11 * (N : ℝ))))]
  have hPcoeff : 4 * weightedPotentialMomentBound N Y 1 +
      2 * (N : ℝ) * Real.exp ((N : ℝ) + 1) +
      12 * (k : ℝ) * Real.sqrt (Real.exp ((N : ℝ) + 1)) ≤
      4 * weightedPotentialMomentBound N Y 1 +
        2 * (N : ℝ) * Real.exp ((N : ℝ) + 1) +
        12 * (N : ℝ) * Real.sqrt (Real.exp ((N : ℝ) + 1)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg
      (Real.exp ((N : ℝ) + 1)))]
  have hG := hQb.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hGcoeff (pow_nonneg hr.le 4)) (sq_nonneg ε))
  have hP := hPb.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hPcoeff (pow_nonneg hr.le 4)) (sq_nonneg ε))
  exact (add_le_add hG (mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 4))).trans_eq
    (by unfold almostRadialWeightedEnergyBound; ring)

end RicciFlow.Bamler.Structure
