/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.IntervalKernelEnergy
import RicciFlow.Bamler.Entropy.IntervalDissipation
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Original-interval Hessian energy of the actual kernel potential

The tensor triangle estimate, original Ricci energy and actual dissipation
produce an explicit bound independent of the older age. Moving-kernel
continuity supplies time integrability before the pole.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

private theorem backward_inverse_square_integral {T τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (horder : τ₀ ≤ τ₁) :
    IntervalIntegrable (fun t => 1 / (T - t) ^ 2) volume (T - τ₁) (T - τ₀) ∧
      (∫ t in (T - τ₁)..(T - τ₀), 1 / (T - t) ^ 2) ≤ 1 / τ₀ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le horder
  have hsd : T - τ₁ ≤ T - τ₀ := sub_le_sub_left horder T
  have hn (t : ℝ) (ht : t ∈ Icc (T - τ₁) (T - τ₀)) : T - t ≠ 0 := by
    have : 0 < T - t := by linarith [ht.2]
    exact this.ne'
  have hc : ContinuousOn (fun t => 1 / (T - t)) (Icc (T - τ₁) (T - τ₀)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) hn
  have hci : ContinuousOn (fun t => 1 / (T - t) ^ 2) (Icc (T - τ₁) (T - τ₀)) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero 2 (hn t ht))
  have hi : IntervalIntegrable (fun t => 1 / (T - t) ^ 2) volume
      (T - τ₁) (T - τ₀) := hci.intervalIntegrable_of_Icc hsd
  have hd (t : ℝ) (ht : t ∈ Ioo (T - τ₁) (T - τ₀)) :
      HasDerivAt (fun t => 1 / (T - t)) (1 / (T - t) ^ 2) t := by
    simpa only [one_div, neg_neg, one_mul, id_eq, Pi.inv_apply] using!
      (((hasDerivAt_id t).const_sub T).inv (hn t ⟨ht.1.le, ht.2.le⟩))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd hc hd hi
  simp only [sub_sub_cancel] at he
  exact ⟨hi, by rw [he]; exact sub_le_self _ (by positivity)⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem hessian_square_le_defect_ricci (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    normSq0S g x 2 (hessTensorAt g f x) ≤
      4 * normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
        (1 / (2 * τ)) • metricTensor0S g x) +
      4 * normSq0S g x 2 (metricRicciAt g x) +
      (Module.finrank ℝ E : ℝ) / (2 * τ ^ 2) := by
  let A := metricRicciAt g x
  let B := hessTensorAt g f x
  let C := (1 / (2 * τ)) • metricTensor0S g x
  let D := A + B - C
  have hDA : D - A = B - C := by dsimp only [D]; abel
  have h1 := normSq0S_sub_le g x 2 D A
  rw [hDA] at h1
  have h2 := normSq0S_add_le g x 2 (B - C) C
  rw [sub_add_cancel] at h2
  have hm : normSq0S g x 2 (metricTensor0S g x) = (Module.finrank ℝ E : ℝ) := by
    simpa only [normSq0S_eq_inner, metricTracePair0SAt] using metricTracePair0SAt_metric g x
  have hC : normSq0S g x 2 C = (Module.finrank ℝ E : ℝ) / (4 * τ ^ 2) := by
    dsimp only [C]
    rw [normSq0S_smul, hm]
    field_simp [hτ.ne']
    ring
  rw [hC] at h2
  change normSq0S g x 2 B ≤ 4 * normSq0S g x 2 D + 4 * normSq0S g x 2 A + _
  have hc : 2 * ((Module.finrank ℝ E : ℝ) / (4 * τ ^ 2)) =
      (Module.finrank ℝ E : ℝ) / (2 * τ ^ 2) := by ring
  linarith only [h1, h2, hc]

omit [I.Boundaryless] in
private theorem dissipation_eq_weighted_defect
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ T - τ) (hτ : 0 < τ)
    (hTb : T ≤ b) (p : M) :
    pointedDissipation g K T p τ =
      2 * τ * (∫ x, kernelSolitonDefectSq g K (T - τ) T p x
        ∂conjugateKernelMeasure g K T p (T - τ)) := by
  have hst := sub_lt_self T hτ
  have hp := perelmanPotential_eq_kernelPotential hK has hst hTb p
  rw [sub_sub_cancel] at hp
  have he := hK.kernelEvolution_eq_integral has hst.le hTb p
    (kernelSolitonDefectSq g K (T - τ) T p)
  rw [pointedDissipation, hp, ← he]
  simp only [kernelEvolution, ite_eq_right hst.ne', sliceVolume,
    kernelSolitonDefectSq, sub_sub_cancel]

/-- The original Hessian energy has a budget independent of the older age.
All spatial and time integrability follows from the same actual flow and kernel. -/
theorem kernelPotential_hessian_energy_integrable_and_le_on_interval
    [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T τ₀ τ₁ Y Rmin : ℝ} (hτ₀ : 0 < τ₀) (horder : τ₀ ≤ τ₁)
    (hslab : Icc (T - 2 * τ₁) T ⊆ J.carrier) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * τ₁) T p)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric (T - τ₁)) x) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (T - τ₁) (T - τ₀)) ∧
      (∫ t in (T - τ₁)..(T - τ₀), F t) ≤
        (4 * Y + 3 * (Module.finrank ℝ E : ℝ) / 2) / τ₀ - 2 * Rmin := by
  dsimp only
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le horder
  have hn : 0 < Module.finrank ℝ E := NeZero.pos _
  have hslab₁ : Icc (T - τ₁) T ⊆ J.carrier := by
    intro t ht
    exact hslab ⟨by linarith [ht.1], ht.2⟩
  have hr := conjugate_ricci_energy_integrable_and_le_on_interval S hinterval hregular hflow hK
    (sub_le_sub_left horder T) (sub_lt_self T hτ₀) hslab₁ hn p hR
  simp only [sub_sub_cancel] at hr
  have hd := pointedDissipation_integrable_and_bound_on_interval S hinterval hregular hflow hK
    hτ₁ hslab p hN
  have hY : 0 ≤ Y := by linarith only [hd.2.2.1, hd.2.2.2]
  have hc : (4 * Y + 3 * (Module.finrank ℝ E : ℝ) / 2) / τ₀ - 2 * Rmin =
      4 * (Y / τ₀) + 4 * (((Module.finrank ℝ E : ℝ) / (2 * τ₀) - Rmin) / 2) +
        (Module.finrank ℝ E : ℝ) / 2 * (1 / τ₀) := by ring
  rcases horder.eq_or_lt with rfl | horder
  · refine ⟨by simp, ?_⟩
    rw [intervalIntegral.integral_same, hc]
    have hr0 := hr.2
    rw [intervalIntegral.integral_same] at hr0
    have hY0 : 0 ≤ Y / τ₀ := div_nonneg hY hτ₀.le
    have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 * (1 / τ₀) := by positivity
    linarith only [hr0, hY0, hn0]
  have hsd : T - τ₁ < T - τ₀ := sub_lt_sub_left horder T
  have hcarrier : Icc (T - τ₁) (T - τ₀) ⊆ J.carrier := by
    intro t ht
    exact hslab₁ ⟨ht.1, ht.2.trans (sub_le_self T hτ₀.le)⟩
  have htime : Icc (T - τ₁) (T - τ₀) ⊆ Ico (T - 2 * τ₁) T := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS := hflow.isSolutionOn_of_ordConnected hinterval
    (show T - 2 * τ₁ < T by linarith) hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hk := hK (T - 2 * τ₁) T (by linarith) hslab
  let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
    (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  let D := fun t => ∫ x, kernelSolitonDefectSq S.base.metric K t T p x
    ∂conjugateKernelMeasure S.base.metric K T p t
  let R := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  have hFc : ContinuousOn F (Icc (T - τ₁) (T - τ₀)) :=
    hessian_energy_continuousOn S hS hk hg (by linarith) hsd (sub_lt_self T hτ₀) le_rfl
      hcarrier p (fun t => kernelPotential S.base.metric K t T p)
      ((kernelPotential_contMDiffOn_earlier hk le_rfl p).mono (prod_mono htime Subset.rfl))
  have hFi : IntervalIntegrable F volume (T - τ₁) (T - τ₀) :=
    hFc.intervalIntegrable_of_Icc hsd.le
  have hDc : ContinuousOn D (Icc (T - τ₁) (T - τ₀)) :=
    hk.continuousOn_conjugate_moving_integral hg (by linarith) le_rfl p
      (fun t ht => ⟨(htime ht).1, (htime ht).2.le⟩) _
      (kernelSolitonDefectSq_continuousOn S hS hk hg (by linarith) hsd
        (sub_lt_self T hτ₀) le_rfl hcarrier p)
  have hDi : IntervalIntegrable D volume (T - τ₁) (T - τ₀) :=
    hDc.intervalIntegrable_of_Icc hsd.le
  have hD0 (t : ℝ) : 0 ≤ D t := integral_nonneg (fun x => kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
  have hRi : IntervalIntegrable R volume (T - τ₁) (T - τ₀) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd.le).mpr hr.1
  have hdi := backward_inverse_square_integral (T := T) hτ₀ horder.le
  have hDsub : (∫ τ in τ₀..τ₁, pointedDissipation S.base.metric K T p τ) ≤ 2 * Y := by
    apply le_trans (intervalIntegral.integral_mono_interval hτ₀.le horder.le le_rfl _ hd.1) hd.2.2.2
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro τ hτ
    exact pointedDissipation_nonneg hk le_rfl ⟨hτ.1, by linarith [hτ.2]⟩ p
  have hDeq : (∫ τ in τ₀..τ₁, pointedDissipation S.base.metric K T p τ) =
      2 * (∫ t in (T - τ₁)..(T - τ₀), (T - t) * D t) := by
    calc
      _ = ∫ τ in τ₀..τ₁, 2 * (τ * D (T - τ)) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        rw [uIcc_of_le horder.le] at hτ
        rw [dissipation_eq_weighted_defect hk (by linarith [hτ.2])
          (hτ₀.trans_le hτ.1) le_rfl p]
        dsimp only [D]
        ring
      _ = 2 * (∫ τ in τ₀..τ₁, (T - (T - τ)) * D (T - τ)) := by
        rw [intervalIntegral.integral_const_mul]
        simp only [sub_sub_cancel]
      _ = _ := congrArg (fun z : ℝ => 2 * z)
        (intervalIntegral.integral_comp_sub_left (fun t => (T - t) * D t) T)
  have hw : IntervalIntegrable (fun t => (T - t) * D t) volume (T - τ₁) (T - τ₀) :=
    ((continuousOn_const.sub continuousOn_id).mul hDc).intervalIntegrable_of_Icc hsd.le
  have hDmul := intervalIntegral.integral_mono_on hsd.le (hDi.const_mul τ₀) hw
    (fun t ht => mul_le_mul_of_nonneg_right (by linarith [ht.2]) (hD0 t))
  rw [intervalIntegral.integral_const_mul] at hDmul
  have hDbound : (∫ t in (T - τ₁)..(T - τ₀), D t) ≤ Y / τ₀ := by
    apply (le_div_iff₀ hτ₀).mpr
    nlinarith only [hDmul, hDeq, hDsub]
  have hp (t : ℝ) (ht : t ∈ Icc (T - τ₁) (T - τ₀)) :
      F t ≤ 4 * D t + 4 * R t + (Module.finrank ℝ E : ℝ) / 2 * (1 / (T - t) ^ 2) := by
    have ht' := htime ht
    let := hk.isProbabilityMeasure_conjugate ht'.1 ht'.2.le le_rfl p
    have hf := kernelPotential_contMDiff hk ht'.1 ht'.2 le_rfl p
    have hH := (normSq_hessTensorAt_contMDiff (S.base.metric t) hf).continuous
    have hQ := (normSq_ricciHessian_shift_contMDiff (S.base.metric t) hf
      (1 / (2 * (T - t)))).continuous
    have hRc : Continuous (fun x => normSq0S (S.base.metric t) x 2
        (metricRicciAt (S.base.metric t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
          (metricRicci (S.base.metric t))).continuous
    have hHi : Integrable _ (conjugateKernelMeasure S.base.metric K T p t) :=
      hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hQi : Integrable _ (conjugateKernelMeasure S.base.metric K T p t) :=
      hQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRi' : Integrable _ (conjugateKernelMeasure S.base.metric K T p t) :=
      hRc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono hHi (((hQi.const_mul 4).add (hRi'.const_mul 4)).add
      (integrable_const ((Module.finrank ℝ E : ℝ) / (2 * (T - t) ^ 2))))
      (hessian_square_le_defect_ricci (S.base.metric t)
        (kernelPotential S.base.metric K t T p) (sub_pos.mpr ht'.2))
    simp only [Pi.add_apply] at hm
    have ha := integral_add ((hQi.const_mul 4).add (hRi'.const_mul 4))
      (integrable_const ((Module.finrank ℝ E : ℝ) / (2 * (T - t) ^ 2)))
    have hb := integral_add (hQi.const_mul 4) (hRi'.const_mul 4)
    simp only [Pi.add_apply] at ha hb
    rw [ha, hb, integral_const_mul, integral_const_mul, integral_const] at hm
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
    have hscale : (Module.finrank ℝ E : ℝ) / 2 * (1 / (T - t) ^ 2) =
        (Module.finrank ℝ E : ℝ) / (2 * (T - t) ^ 2) := by
      field_simp
    dsimp only [F, D, R, kernelSolitonDefectSq]
    rw [hscale]
    exact hm
  have hbound := intervalIntegral.integral_mono_on hsd.le hFi
    (((hDi.const_mul 4).add (hRi.const_mul 4)).add (hdi.1.const_mul _)) hp
  rw [intervalIntegral.integral_add ((hDi.const_mul 4).add (hRi.const_mul 4))
      (hdi.1.const_mul _), intervalIntegral.integral_add (hDi.const_mul 4) (hRi.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hbound
  have hiBound := mul_le_mul_of_nonneg_left hdi.2
    (show 0 ≤ (Module.finrank ℝ E : ℝ) / 2 by positivity)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hsd.le).mp hFi, ?_⟩
  rw [hc]
  linarith only [hbound, hDbound, hr.2, hiBound]

end RicciFlow.Bamler.Entropy
