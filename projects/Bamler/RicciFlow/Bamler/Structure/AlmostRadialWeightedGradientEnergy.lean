/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientBound
import RicciFlow.Bamler.Structure.WeightedPotentialGradient
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateExponentialGradient

/-! # Uniform doubled-weight radial-gradient energy

The original potential and coordinate contributions remain separate,
including an empty coordinate family, with homogeneous fourth radius degree.
-/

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

/-- Actual radial-gradient energy is integrable with an explicit homogeneous
doubled-weight bound from the original selfsimilarity and strong splitting hypotheses. -/
theorem IsStrongSplittingMap.almostRadial_doubled_weight_gradient_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x,
      normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x *
        Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (32 * selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε +
          448 * (k : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))) *
          r ^ 4 / ε ^ 2 := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let w := fun t x => Real.exp (2 * α * kernelPotential g K t T p x)
  let F := fun t x => normGradSqFun (g t) (almostRadialPotential g K T r p y t) x * w t x
  let A := fun t x => (T - t) ^ 2 * normGradSqFun (g t) (kernelPotential g K t T p) x * w t x
  let B := fun t x => (∑ i : Fin k, normGradSqFun (g t) (y i t) x) *
    (∑ j : Fin k, y j t x ^ 2) * w t x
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
  have hym (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (y i t) :=
    contMDiffOn_univ.mp ((hys i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
        (prod_mono hbefore Subset.rfl)).continuousOn)
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
      (u := almostRadialPotential g K T r p y) hm
      (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p)).continuousOn.mul hw
  have hAc : ContinuousOn (Function.uncurry A) (Icc s d ×ˢ univ) :=
    (((continuousOn_const.sub continuousOn_fst).pow 2).mul
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
        (u := fun t => kernelPotential g K t T p) hm
        ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
          (prod_mono hbefore Subset.rfl))).continuousOn).mul hw
  have hBc : ContinuousOn (Function.uncurry B) (Icc s d ×ˢ univ) :=
    ((continuousOn_finsetSum Finset.univ (fun i _ =>
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
        (u := y i) hm (hys i)).continuousOn)).mul
      (continuousOn_finsetSum Finset.univ (fun j _ => (hys j).continuousOn.pow 2))).mul hw
  have hspace (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (f t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFtime := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb p htime F hFc
  have hAp := hss.weighted_potential_gradient_on_subband hS hK hg ha hTb hflow
    hε hhalf hα hanchor horder.1.le (Subset.refl _)
  have hAb : IntegrableOn (fun t => ∫ x, A t x ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, A t x ∂ν t) ≤
        selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε * r ^ 4 / ε ^ 2 := by
    refine ⟨hAp.1, hAp.2.trans_eq ?_⟩
    dsimp only [s, splittingStart]
    ring
  have hα2 : 2 * α ∈ Icc (0 : ℝ) (1 / 4) := by
    have ha8 : α ≤ 1 / 8 := by
      apply hα.2.trans
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
      have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
      linarith only [hn]
    constructor <;> linarith only [hα.1, ha8]
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    (Ioo_subset_Ioo ha le_rfl).trans hflow
  have hBb := hy.coordinate_gradient_sum_exp_integrable_and_le hS hK hg ha hTb hflowδ
    hss.time_domain hδ hε hr hsmall hα2
  have hAi : IntervalIntegrable (fun t => ∫ x, A t x ∂ν t) volume s d := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le horder.1.le]
    exact hAb.1
  have hBi : IntervalIntegrable (fun t => ∫ x, B t x ∂ν t) volume s d := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le horder.1.le]
    exact hBb.1
  have hmean (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, F t x ∂ν t) ≤
      32 * (∫ x, A t x ∂ν t) + 8 * (∫ x, B t x ∂ν t) := by
    have hpoint (x : M) : F t x ≤ 32 * A t x + 8 * B t x := by
      have hh := almostRadialPotential_gradient_energy_le hK hTb (hbefore ht)
        (fun i => hym i t ht) r p x
      have hh' := mul_le_mul_of_nonneg_right hh
        (Real.exp_pos (2 * α * kernelPotential g K t T p x)).le
      dsimp only [F, A, B, w, g]
      nlinarith only [hh']
    have hAi' := (hspace A hAc t ht).const_mul 32
    have hBi' := (hspace B hBc t ht).const_mul 8
    have hh := integral_mono (hspace F hFc t ht) (hAi'.add hBi') hpoint
    simp only [Pi.add_apply] at hh
    rw [integral_add hAi' hBi'] at hh
    simpa only [integral_const_mul] using hh
  have hb := intervalIntegral.integral_mono_on (μ := volume) horder.1.le
    (hFtime.intervalIntegrable_of_Icc horder.1.le) ((hAi.const_mul 32).add (hBi.const_mul 8)) hmean
  rw [intervalIntegral.integral_add (hAi.const_mul 32) (hBi.const_mul 8)] at hb
  simp only [intervalIntegral.integral_const_mul] at hb
  refine ⟨hFtime.integrableOn_Icc, hb.trans ?_⟩
  have hAa := mul_le_mul_of_nonneg_left hAb.2 (by norm_num : (0 : ℝ) ≤ 32)
  have hBa := mul_le_mul_of_nonneg_left hBb.2 (by norm_num : (0 : ℝ) ≤ 8)
  change 32 * (∫ t in s..d, ∫ x, A t x ∂ν t) +
    8 * (∫ t in s..d, ∫ x, B t x ∂ν t) ≤ _
  calc
    _ ≤ 32 * (selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε * r ^ 4 / ε ^ 2) +
        8 * (56 * (k : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
          r ^ 4 / ε ^ 2) := add_le_add hAa hBa
    _ = _ := by ring

end RicciFlow.Bamler.Structure
