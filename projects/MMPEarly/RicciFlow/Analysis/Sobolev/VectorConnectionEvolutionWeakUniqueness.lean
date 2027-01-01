/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionResolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness in the native finite-time vector energy class

A continuous true-L² weak trajectory with a native time-L² H¹ lift is the actual evolution.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The integrated native energy-class equation, on the specified finite interval only. -/
def VectorConnectionEnergySolution (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g) (v : VectorConnectionTimeH1 g T) : Prop :=
  ContinuousOn u (Iic T) ∧ u 0 = f ∧
  (∀ᵐ s ∂vectorConnectionTimeMeasure T,
    TensorH1ComplToTensorL2 g 1 0 (v s) = u s.toNNReal) ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ b : TensorH1Compl g 1 0,
    ⟪u t,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
      -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
        ∂vectorConnectionTimeMeasure t)

/-- The actual evolution and its original produced time-H¹ class satisfy the equation. -/
theorem vectorConnectionEvolution_energySolution (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    VectorConnectionEnergySolution g T f (fun t => vectorConnectionEvolution g t f)
      (vectorConnectionEvolutionTimeH1 g T f) :=
  ⟨(vectorConnectionEvolution_continuous g f).continuousOn,
    by simp [vectorConnectionEvolution_zero],vectorConnectionEvolutionTimeH1_realizes g T f,
    fun t ht b => vectorConnectionEvolutionTimeH1_weak g T f t ht b⟩

private theorem time_le {t T : ℝ≥0} (ht : t ≤ T) :
    vectorConnectionTimeMeasure t ≤ vectorConnectionTimeMeasure T :=
  volume.restrict_mono_set (Icc_subset_Icc le_rfl ht)

private instance time_finite (T : ℝ≥0) : IsFiniteMeasure (vectorConnectionTimeMeasure T) :=
  ⟨by simpa only [vectorConnectionTimeMeasure,Measure.restrict_apply_univ] using
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (T : ℝ))).measure_lt_top⟩

/-- Every supplied native time-H¹ class has integrable fixed-test energy pairings. -/
theorem vectorConnectionEnergySolution_pairing_integrable (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (v : VectorConnectionTimeH1 g T) (b : TensorH1Compl g 1 0) :
    Integrable (fun s => ⟪tensorCovGradL2Compl g 1 0 (v s),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ) (vectorConnectionTimeMeasure T) :=
  (((tensorCovGradL2Compl g 1 0).comp_memLp' (Lp.memLp v)).integrable
    (by norm_num)).inner_const _

private def clamped {F : Type*} (T : ℝ≥0) (u : ℝ≥0 → F) (s : ℝ) :=
  u (min s.toNNReal T)

private theorem clamped_continuous {F : Type*} [TopologicalSpace F]
    (T : ℝ≥0) (u : ℝ≥0 → F) (hu : ContinuousOn u (Iic T)) : Continuous (clamped T u) :=
  hu.comp_continuous (continuous_real_toNNReal.min continuous_const)
    (fun _ => mem_Iic.mpr (min_le_right _ _))

private theorem clamped_eq {F : Type*} (T : ℝ≥0) (u : ℝ≥0 → F)
    {s : ℝ} (hs : s ≤ (T : ℝ)) : clamped T u s = u s.toNNReal := by
  unfold clamped
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs)]

private theorem resolvent_integral (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v)
    (t : ℝ≥0) (ht : t ≤ T) :
    vectorConnectionResolvent g 1 (by norm_num) (u t) =
      vectorConnectionResolvent g 1 (by norm_num) f -
        ∫ s in (0 : ℝ)..(t : ℝ), clamped T u s-
          vectorConnectionResolvent g 1 (by norm_num) (clamped T u s) := by
  let R := vectorConnectionResolvent g 1 (by norm_num)
  let b := fun s => clamped T u s-R (clamped T u s)
  have hc := clamped_continuous T u hu.1
  have hb : Continuous b := hc.sub (R.continuous.comp hc)
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), b s) = ∫ s, b s ∂vectorConnectionTimeMeasure t :=
    (intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.property)).trans
      integral_Icc_eq_integral_Ioc.symm
  change R (u t) = R f-∫ s in (0 : ℝ)..(t : ℝ), b s
  rw [hi]
  apply ext_inner_left ℝ
  intro h
  have hp : (fun s => ⟪tensorCovGradL2Compl g 1 0 (v s),
      tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g 1 (by norm_num) h)⟫_ℝ) =ᵐ[
        vectorConnectionTimeMeasure t] fun s => ⟪h,b s⟫_ℝ := by
    filter_upwards [hu.2.2.1.filter_mono (ae_mono (time_le ht)),
      ae_restrict_mem measurableSet_Icc] with s hs hst
    have he := vectorConnectionResolventH1_weak g 1 (by norm_num) h (v s)
    have hcl := clamped_eq T u (hst.2.trans (show (t : ℝ) ≤ T from ht))
    change 1*⟪R h,TensorH1ComplToTensorL2 g 1 0 (v s)⟫_ℝ+_ = _ at he
    rw [one_mul,hs,real_inner_comm (tensorCovGradL2Compl g 1 0 (v s))
      (tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g 1 (by norm_num) h)),
      vectorConnectionResolvent_symmetric] at he
    dsimp [b]
    rw [hcl,inner_sub_right]
    linarith
  have hw := hu.2.2.2 t ht (vectorConnectionResolventH1 g 1 (by norm_num) h)
  change ⟪u t,R h⟫_ℝ-⟪f,R h⟫_ℝ = _ at hw
  rw [integral_congr_ae hp,integral_inner (hb.integrableOn_Icc) h] at hw
  rw [inner_sub_right]
  have h₁ : ⟪u t,R h⟫_ℝ = ⟪h,R (u t)⟫_ℝ := by
    rw [real_inner_comm,vectorConnectionResolvent_symmetric]
  have h₂ : ⟪f,R h⟫_ℝ = ⟪h,R f⟫_ℝ := by
    rw [real_inner_comm,vectorConnectionResolvent_symmetric]
  rw [h₁,h₂] at hw
  linarith

private theorem resolvent_deriv (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (T : ℝ)) :
    HasDerivAt (fun x => vectorConnectionResolvent g 1 (by norm_num) (clamped T u x))
      (-(clamped T u s-vectorConnectionResolvent g 1 (by norm_num) (clamped T u s))) s := by
  let R := vectorConnectionResolvent g 1 (by norm_num)
  let b := fun x => clamped T u x-R (clamped T u x)
  have hc := clamped_continuous T u hu.1
  have hb : Continuous b := hc.sub (R.continuous.comp hc)
  have hd := (hb.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub (R f)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  have hxt : x.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hx.2.le
  have he := resolvent_integral g T f u v hu x.toNNReal hxt
  rw [Real.coe_toNNReal x hx.1.le] at he
  simpa only [clamped_eq T u hx.2.le] using he

private theorem resolvent_dissipation (g : SmoothRiemannianMetric I M) (w : TensorL2 1 0 g) :
    0 ≤ ⟪vectorConnectionResolvent g 1 (by norm_num) w,
      w-vectorConnectionResolvent g 1 (by norm_num) w⟫_ℝ := by
  have he := (vectorConnectionResolvent_energy g 1 (by norm_num) w).1
  rw [one_mul] at he
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (vectorConnectionResolvent g 1 (by norm_num) w) w] at he
  nlinarith [sq_nonneg ‖tensorCovGradL2Compl g 1 0
    (vectorConnectionResolventH1 g 1 (by norm_num) w)‖]

/-- A native energy-class trajectory equals the original evolution on its interval. -/
theorem VectorConnectionEnergySolution.eq_evolution (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v)
    (t : ℝ≥0) (ht : t ≤ T) : u t = vectorConnectionEvolution g t f := by
  let U := fun s => vectorConnectionEvolution g s f
  let R := vectorConnectionResolvent g 1 (by norm_num)
  let w := fun s => clamped T u s-clamped T U s
  let y := fun s => R (w s)
  have hU := vectorConnectionEvolution_energySolution g T f
  have huC := clamped_continuous T u hu.1
  have hUC := clamped_continuous T U hU.1
  have hyC : Continuous y := R.continuous.comp (huC.sub hUC)
  have hyD : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ), HasDerivAt y (-(w s-R (w s))) s := by
    intro s hs
    have hd := (resolvent_deriv g T f u v hu s hs).sub
      (resolvent_deriv g T f U (vectorConnectionEvolutionTimeH1 g T f) hU s hs)
    have hfun : (fun x => R (clamped T u x)-R (clamped T U x)) = y := by
      funext x
      exact (map_sub R _ _).symm
    change HasDerivAt (fun x => R (clamped T u x)-R (clamped T U x)) _ s at hd
    rw [hfun] at hd
    apply hd.congr_deriv
    dsimp [w,R]
    rw [map_sub]
    abel
  have hd : ∀ s ∈ interior (Icc (0 : ℝ) (T : ℝ)),
      HasDerivWithinAt (fun x => ‖y x‖ ^ 2)
        (2*⟪y s,-(w s-R (w s))⟫_ℝ) (interior (Icc (0 : ℝ) (T : ℝ))) s := by
    intro s hs
    exact ((hyD s (by simpa only [interior_Icc] using hs)).norm_sq).hasDerivWithinAt
  have hn : ∀ s ∈ interior (Icc (0 : ℝ) (T : ℝ)),
      2*⟪y s,-(w s-R (w s))⟫_ℝ ≤ 0 := by
    intro s _
    have hh := resolvent_dissipation g (w s)
    change 0 ≤ ⟪y s,w s-R (w s)⟫_ℝ at hh
    rw [inner_neg_right]
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) (T : ℝ))
    (hyC.norm.pow 2).continuousOn hd hn
  have hzero : y 0 = 0 := by
    dsimp [y,w,clamped,U]
    simp [hu.2.1,vectorConnectionEvolution_zero]
  have hb := hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) from ⟨le_rfl,T.property⟩)
    (show (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) from ⟨t.property,ht⟩) t.property
  change ‖y t‖ ^ 2 ≤ ‖y 0‖ ^ 2 at hb
  rw [hzero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
  have hy : y t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (y t)])
  have hw : w t = 0 := (vectorConnectionResolvent_injective g 1 (by norm_num))
    (hy.trans (map_zero R).symm)
  dsimp [w,clamped,U] at hw
  simpa only [Real.toNNReal_coe,min_eq_left ht,sub_eq_zero] using hw

/-- The original supplied native time-H¹ class equals the canonical one. -/
theorem VectorConnectionEnergySolution.eq_timeH1 (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v) :
    v = vectorConnectionEvolutionTimeH1 g T f := by
  apply Lp.ext
  filter_upwards [hu.2.2.1,vectorConnectionEvolutionTimeH1_realizes g T f,
    ae_restrict_mem measurableSet_Icc] with s hs hk hst
  apply vectorH1ToTensorL2_injective g
  rw [hs,hk]
  exact hu.eq_evolution g T f u v s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hst.2)

/-- Uniqueness supplies exact energy and its genuine integrability on every smaller interval. -/
theorem VectorConnectionEnergySolution.energy (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v)
    (t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun s => ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2)
      (vectorConnectionTimeMeasure t) ∧
    ‖u t‖ ^ 2+2*(∫ s, ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2
      ∂vectorConnectionTimeMeasure t) = ‖f‖ ^ 2 := by
  rw [hu.eq_timeH1 g T f u v,hu.eq_evolution g T f u v t ht]
  exact ⟨(vectorConnectionEvolutionTimeH1_energy_integrable g T f).mono_measure (time_le ht),
    vectorConnectionEvolutionTimeH1_energy g T f t ht⟩

/-- Two arbitrary native energy solutions have exact difference energy and sharp mass stability. -/
theorem VectorConnectionEnergySolution.stability (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f h : TensorL2 1 0 g) (u w : ℝ≥0 → TensorL2 1 0 g)
    (v q : VectorConnectionTimeH1 g T)
    (hu : VectorConnectionEnergySolution g T f u v)
    (hw : VectorConnectionEnergySolution g T h w q) :
    (∀ t : ℝ≥0, t ≤ T → ‖u t-w t‖ ≤ ‖f-h‖) ∧
    ‖v-q‖ ^ 2 ≤ ((T : ℝ)+1/2)*‖f-h‖ ^ 2 ∧
    (∀ t : ℝ≥0, t ≤ T →
      Integrable (fun s => ‖tensorCovGradL2Compl g 1 0 (v s-q s)‖ ^ 2)
        (vectorConnectionTimeMeasure t) ∧
      ‖u t-w t‖ ^ 2+2*(∫ s, ‖tensorCovGradL2Compl g 1 0 (v s-q s)‖ ^ 2
        ∂vectorConnectionTimeMeasure t) = ‖f-h‖ ^ 2) := by
  have hv := hu.eq_timeH1 g T f u v
  have hq := hw.eq_timeH1 g T h w q
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [hu.eq_evolution g T f u v t ht,hw.eq_evolution g T h w q t ht,← map_sub]
    exact vectorConnectionEvolution_contract g t (f-h)
  · rw [hv,hq,← map_sub]
    exact vectorConnectionEvolutionTimeH1_sq_le g T (f-h)
  · intro t ht
    have hsub : (fun s => v s-q s) =ᵐ[vectorConnectionTimeMeasure t]
        vectorConnectionEvolutionTimeH1 g T (f-h) := by
      rw [hv,hq,map_sub]
      exact (Lp.coeFn_sub (vectorConnectionEvolutionTimeH1 g T f)
        (vectorConnectionEvolutionTimeH1 g T h)).symm.filter_mono (ae_mono (time_le ht))
    have heq := hsub.fun_comp (fun a => ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2)
    simp only [Function.comp_def] at heq
    have hi := (vectorConnectionEvolutionTimeH1_energy_integrable g T (f-h)).mono_measure
      (time_le ht)
    refine ⟨hi.congr heq.symm,?_⟩
    rw [integral_congr_ae heq,hu.eq_evolution g T f u v t ht,
      hw.eq_evolution g T h w q t ht,← map_sub]
    exact vectorConnectionEvolutionTimeH1_energy g T (f-h) t ht

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
