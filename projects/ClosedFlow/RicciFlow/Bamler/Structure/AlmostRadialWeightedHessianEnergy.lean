/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessianBound
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Bamler.Structure.AlmostRadialWeightedHessianParameters
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateExponentialHessianSum
import RicciFlow.Bamler.Structure.WeightedStaticRicci
import RicciFlow.Bamler.Structure.WeightedTensorSolitonSubband

/-! # Weighted almost-radial Hessian energy

Direct weighted soliton, static Ricci and coordinate Hessian smallness close
Bamler III's first radial inequality on the original closed target band.
The baseline curvature terms remain outside the finite coordinate sum.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual weighted radial Hessian error, with a dimension/entropy-dependent
coefficient tending to zero in the original selfsimilar/static accuracy. -/
theorem IsStrongSplittingMap.almostRadial_weighted_hessian_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hss : IsAlmostSelfsimilar S K T δ r z) (hst : IsAlmostStatic S K T δ r z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hcap : δ ≤ (min ε (1 / 32)) ^ 2 / 2)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E))
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T z) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (almostRadialPotential S.base.metric K T r z y t) x -
        (2 : ℝ) • (metricTensor0S (S.base.metric t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x)))
      * Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        almostRadialWeightedHessianError (Module.finrank ℝ E) Y ε δ * r ^ 2 := by
  classical
  dsimp only
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let N := Module.finrank ℝ E
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let F₀ := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (almostRadialPotential g K T r z y t) x -
      (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x)))
  let w := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let F := fun t x => F₀ t x * w t x
  let D := fun t x => (T - t) ^ 2 * kernelSolitonDefectSq g K t T z x * w t x
  let C := fun t x => (T - t) ^ 2 * normSq0S (g t) x 2 (metricRicciAt (g t) x) * w t x
  let H := fun t x =>
    (∑ i : Fin k, normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)) *
      (∑ j : Fin k, y j t x ^ 2) * w t x
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hhalf : δ ≤ ε / 2 := by
    have hη0 : 0 < min ε (1 / 32) := lt_min hε.1 (by norm_num)
    have hηε : min ε (1 / 32) ≤ ε := min_le_left _ _
    have hη1 := hηε.trans_lt hε.2
    have hηsq : (min ε (1 / 32)) ^ 2 ≤ min ε (1 / 32) := by
      nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
    linarith only [hcap, hηsq, hηε, hε.1]
  have hδε : δ ≤ ε := by linarith only [hhalf, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have horderδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl horderδ.2.le).trans hss.time_domain
  have hcarrier := hsub.trans hcarrierδ
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨(ha.trans hstart).trans ht.1, ht.2.trans horder.2.le⟩
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hym (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (y i t) :=
    contMDiffOn_univ.mp ((hys i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hbefore : Icc s d ⊆ Ico a T :=
    fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((kernelPotential_contMDiffOn_earlier hK hTb z).mono
        (prod_mono hbefore Subset.rfl)).continuousOn)
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg (ha.trans hstart)
      horder.1 horder.2 hTb hcarrier hys r z).mul hw
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (((continuousOn_const.sub continuousOn_fst).pow 2).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg (ha.trans hstart)
        horder.1 horder.2 hTb hcarrier z)).mul hw
  have hmetric := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hCc : ContinuousOn (Function.uncurry C) (Icc s d ×ˢ univ) :=
    (((continuousOn_const.sub continuousOn_fst).pow 2).mul
      (continuousOn_normSq0S_family (s := 2) (J := Icc s d) g
        (fun t x => metricRicciAt (g t) x) hmetric hRic)).mul hw
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ) :=
    ((continuousOn_finsetSum Finset.univ (fun i _ =>
      hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
        hm hmetric (y i) (hys i))).mul
      (continuousOn_finsetSum Finset.univ (fun j _ => (hys j).continuousOn.pow 2))).mul hw
  have hspace (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (f t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb z
    exact (continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htimeint (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, f t x ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime
      f hc).intervalIntegrable_of_Icc (μ := volume) horder.1.le
  have hFi := htimeint F hFc
  have hDi := htimeint D hDc
  have hCi := htimeint C hCc
  have hHi := htimeint H hHc
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le horder.1.le).mp hFi, ?_⟩
  have hp (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      F t x ≤ 64 * D t x + 64 * C t x + 8 * H t x := by
    have hh := almostRadialPotential_hessian_error_sq_le hK hTb
      (hbefore ht) (fun i => hym i t ht) r z x
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos
      (α * kernelPotential g K t T z x)).le
    dsimp only [F, F₀, D, C, H, w, g] at hh' ⊢
    nlinarith only [hh']
  have hmean (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, F t x ∂ν t) ≤ 64 * (∫ x, D t x ∂ν t) +
        64 * (∫ x, C t x ∂ν t) + 8 * (∫ x, H t x ∂ν t) := by
    have hiD := (hspace D hDc t ht).const_mul 64
    have hiC := (hspace C hCc t ht).const_mul 64
    have hiH := (hspace H hHc t ht).const_mul 8
    have hh := integral_mono (hspace F hFc t ht) ((hiD.add hiC).add hiH) (hp t ht)
    simp only [Pi.add_apply] at hh
    have heq := integral_add (hiD.add hiC) hiH
    simp only [Pi.add_apply] at heq
    rw [integral_add hiD hiC] at heq
    simp only [integral_const_mul] at heq
    rwa [heq] at hh
  have htotal := intervalIntegral.integral_mono_on horder.1.le hFi
    (((hDi.const_mul _).add (hCi.const_mul _)).add (hHi.const_mul _)) hmean
  rw [intervalIntegral.integral_add ((hDi.const_mul _).add (hCi.const_mul _)) (hHi.const_mul _),
    intervalIntegral.integral_add (hDi.const_mul _) (hCi.const_mul _)] at htotal
  simp only [intervalIntegral.integral_const_mul] at htotal
  have hK' := hK.restrict hg ha (horderδ.1.trans horderδ.2) hTb
  have hg' := hg.mono ha hTb
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    (Ioo_subset_Ioo ha le_rfl).trans hflow
  have hDb := (hss.weighted_tensor_sq_time_error_on_subband hS hK' hg' le_rfl le_rfl
    hflowδ hss.time_domain hε hhalf hα hanchor horder.1.le (Subset.refl _)).2
  have hDscaled : (∫ t in s..d, ∫ x, D t x ∂ν t) ≤
      (weightedTensorSolitonError N Y ε δ / ε) * r ^ 2 :=
    hDb.trans_eq (by dsimp only [s, splittingStart, N]; ring)
  have hCscaled := (hss.weighted_static_ricci_sq_time_integrable_and_le hst hS hK hg
    ha hTb hflow hε hhalf hα hanchor).2
  have hα8 : α ∈ Icc (0 : ℝ) (1 / 8) := by
    refine ⟨hα.1, hα.2.trans ?_⟩
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
    have hn := Nat.cast_nonneg (α := ℝ) N
    dsimp only [N] at hn
    linarith only [hn]
  have hHb := (hy.coordinate_sq_exp_hessian_sum_integrable_and_le hS hK hg ha hTb
    hflowδ hss.time_domain hδ hε hr hcap hα8).2
  have hwk : IsWeaklySplit g K T δ r z (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : k ≤ N := by
    exact_mod_cast hwk.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_le.mpr hk) 2
  have hHdim : (∫ t in s..d, ∫ x, H t x ∂ν t) ≤
      (N : ℝ) ^ 2 * r ^ 2 *
        (Real.sqrt (strongSplittingExponentialHessianBound N ε 1) *
          Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
            Real.sqrt ((1280 / ε) * (64 / ε) ^ 3))) :=
    hHb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hksq (sq_nonneg r))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  change (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ almostRadialWeightedHessianError N Y ε δ * r ^ 2
  unfold almostRadialWeightedHessianError
  nlinarith only [htotal, hDscaled, hCscaled, hHdim]

/-- The first radial inequality for every exponent in the closed permitted
range, with a common positive threshold independent of the flow and radius. -/
theorem IsStrongSplittingMap.almostRadial_weighted_hessian_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hss : IsAlmostSelfsimilar S K T δ r z) (hst : IsAlmostStatic S K T δ r z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedHessianThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T z) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (almostRadialPotential S.base.metric K T r z y t) x -
        (2 : ℝ) • (metricTensor0S (S.base.metric t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x)))
      * Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        ε * r ^ 2 := by
  have hspec := almostRadialWeightedHessianThreshold_spec (Module.finrank ℝ E) Y hε.1
  obtain ⟨hi, hb⟩ := hy.almostRadial_weighted_hessian_energy_integrable_and_le hss hst hS hK hg
    ha hTb hflow hε (hsmall.trans hspec.2.2.1) (hsmall.trans hspec.2.1) hα hanchor
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right
    (hspec.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩) (sq_nonneg r))⟩

end RicciFlow.Bamler.Structure
