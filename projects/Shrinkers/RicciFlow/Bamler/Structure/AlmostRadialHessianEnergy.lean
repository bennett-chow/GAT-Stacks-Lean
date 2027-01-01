/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessianBound
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Bamler.Structure.AlmostRadialHessianParameters
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateHessianSum
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # Quantitative unweighted almost-radial Hessian energy

The alpha=0 clause of Bamler III `eq_almost_radial_1`, at every positive
radius, from actual selfsimilarity, staticity and the original strong map.
The actual energy has an explicit coefficient vanishing with delta. The
original smallness theorem follows by its dimension/epsilon threshold. No
entropy lower bound or compactness theorem is required for this clause.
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
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual unweighted Hessian error has an integrable, quantitative energy
bound on the original band. The coefficient combines the actual soliton,
Ricci and coordinate Hessian energies before choosing a smallness threshold. -/
theorem IsStrongSplittingMap.almostRadial_hessian_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hss : IsAlmostSelfsimilar S K T δ r z) (hst : IsAlmostStatic S K T δ r z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hcap : δ ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 2)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E)) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (almostRadialPotential S.base.metric K T r z y t) x -
        (2 : ℝ) • (metricTensor0S (S.base.metric t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x)))
      ∂conjugateKernelMeasure S.base.metric K T z t
    IntervalIntegrable F volume (splittingStart T ε r) (splittingEnd T ε r) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        almostRadialHessianError (Module.finrank ℝ E) ε δ * r ^ 2 := by
  classical
  dsimp only
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let N := Module.finrank ℝ E
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let F := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (almostRadialPotential g K T r z y t) x -
      (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x)))
  let D := fun t x => (T - t) * kernelSolitonDefectSq g K t T z x
  let C := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let H := fun t x =>
    (∑ i : Fin k, normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)) *
      ∑ j : Fin k, y j t x ^ 2
  have hε0 := hε.1
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hδε : δ ≤ ε := by
    have hη0 : 0 < min ε (16 : ℝ)⁻¹ := lt_min hε.1 (by norm_num)
    have hηε : min ε (16 : ℝ)⁻¹ ≤ ε := min_le_left _ _
    have hη1 := hηε.trans_lt hε.2
    have hηsq : (min ε (16 : ℝ)⁻¹) ^ 2 ≤ min ε (16 : ℝ)⁻¹ := by
      nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
    linarith only [hcap, hηsq, hηε, hε.1]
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
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg (ha.trans hstart)
      horder.1 horder.2 hTb hcarrier hys r z
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg (ha.trans hstart)
        horder.1 horder.2 hTb hcarrier z)
  have hmetric := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hCc : ContinuousOn (Function.uncurry C) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family (s := 2) (J := Icc s d) g
      (fun t x => metricRicciAt (g t) x) hmetric hRic
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ =>
      hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
        hm hmetric (y i) (hys i))).mul
      (continuousOn_finsetSum Finset.univ (fun j _ => (hys j).continuousOn.pow 2))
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
  refine ⟨hFi, ?_⟩
  have hp (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      F t x ≤ (64 * r ^ 2 / ε) * D t x + (64 * r ^ 4 / ε ^ 2) * C t x + 8 * H t x := by
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτle : T - t ≤ r ^ 2 / ε := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hτsq := pow_le_pow_left₀ hτ0 hτle 2
    have hD0 := kernelSolitonDefectSq_nonneg g K t T z x
    have hC0 : 0 ≤ C t x := normSq0S_nonneg _ _ _ _
    have hfirst := mul_le_mul_of_nonneg_right hτle (mul_nonneg hτ0 hD0)
    have hsecond := mul_le_mul_of_nonneg_right hτsq hC0
    have hh := almostRadialPotential_hessian_error_sq_le hK hTb
      ⟨(htime ht).1, ht.2.trans_lt horder.2⟩ (fun i => hym i t ht) r z x
    dsimp only [F, D, H, C, g] at hh hfirst hsecond ⊢
    norm_num only [div_pow, ← pow_mul, Nat.reduceMul] at hsecond
    simp only [div_eq_mul_inv] at hfirst hsecond ⊢
    nlinarith only [hh, hfirst, hsecond]
  have hmean (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, F t x ∂ν t) ≤ (64 * r ^ 2 / ε) * (∫ x, D t x ∂ν t) +
        (64 * r ^ 4 / ε ^ 2) * (∫ x, C t x ∂ν t) + 8 * (∫ x, H t x ∂ν t) := by
    have hiD := (hspace D hDc t ht).const_mul (64 * r ^ 2 / ε)
    have hiC := (hspace C hCc t ht).const_mul (64 * r ^ 4 / ε ^ 2)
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
  have hDb : (∫ t in s..d, ∫ x, D t x ∂ν t) ≤ δ := by
    rw [intervalIntegral.integral_of_le horder.1.le, ← integral_Icc_eq_integral_Ioc]
    exact hss.integral_tensor_defect_le hS hK hg ha hTb hδε hε.2
  have hCb := (hst.ricci_energy_on_subband_le hS hK hg ha hTb hflow horder.1.le hsub).2
  change r ^ 2 * (∫ t in s..d, ∫ x, C t x ∂ν t) ≤ δ at hCb
  have hHb := (hy.coordinate_hessian_sum_energy_integrable_and_le hS hK hg ha hTb
    (fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩) hcarrierδ hδ hε hr 0
    (by simpa using hcap)).2
  simp only [Nat.cast_zero, zero_add, mul_one, pow_one, mul_zero] at hHb
  have hw : IsWeaklySplit g K T δ r z (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : k ≤ N := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_le.mpr hk) 2
  have hHdim : (∫ t in s..d, ∫ x, H t x ∂ν t) ≤
      (N : ℝ) ^ 2 * Real.sqrt (2 * δ / ε) *
        Real.sqrt ((128 * 3 / ε) * (32 / ε)) * r ^ 2 := by
    apply hHb.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hksq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (sq_nonneg r)
  have hDscaled := mul_le_mul_of_nonneg_left hDb
    (by positivity : 0 ≤ 64 * r ^ 2 / ε)
  have hCscaled := mul_le_mul_of_nonneg_left hCb
    (by positivity : 0 ≤ 64 * r ^ 2 / ε ^ 2)
  have hHscaled := mul_le_mul_of_nonneg_left hHdim (by norm_num : (0 : ℝ) ≤ 8)
  change (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ almostRadialHessianError N ε δ * r ^ 2
  unfold almostRadialHessianError
  simp only [div_eq_mul_inv] at htotal hDscaled hCscaled hHscaled ⊢
  nlinarith only [htotal, hDscaled, hCscaled, hHscaled]

/-- The actual unweighted Hessian error is integrable and uniformly small.
This is the first almost-radial bound with alpha=0 and its homogeneous radius
factor. Smoothness and every energy budget are derived on the original band. -/
theorem IsStrongSplittingMap.almostRadial_hessian_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hss : IsAlmostSelfsimilar S K T δ r z) (hst : IsAlmostStatic S K T δ r z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialHessianThreshold (Module.finrank ℝ E) ε) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (almostRadialPotential S.base.metric K T r z y t) x -
        (2 : ℝ) • (metricTensor0S (S.base.metric t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x)))
      ∂conjugateKernelMeasure S.base.metric K T z t
    IntervalIntegrable F volume (splittingStart T ε r) (splittingEnd T ε r) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 2 := by
  have hspec := almostRadialHessianThreshold_spec (Module.finrank ℝ E) hε.1
  obtain ⟨hi, hb⟩ := hy.almostRadial_hessian_energy_integrable_and_le hss hst hS hK hg
    ha hTb hflow hε (hsmall.trans hspec.2.2.1) (hsmall.trans hspec.2.1)
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right
    (hspec.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩) (sq_nonneg r))⟩

end RicciFlow.Bamler.Structure
