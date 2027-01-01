/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionCompactTests
import DifferentialGeometry.External.DeGiorgi.StampacchiaTruncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Distributional compact tests and the actual native vector energy trace

The continuous trace fixes the weak primitive before compact spatial tests extend to native H¹.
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

private theorem primitive_of_distributional {T : ℝ≥0} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (0 : ℝ) T)) (hq : IntegrableOn q (Icc (0 : ℝ) T) volume)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ s in Ioo (0 : ℝ) T, deriv η s*p s) = ∫ s in Ioo (0 : ℝ) T, η s*q s) :
    ∀ s ∈ Icc (0 : ℝ) T, p s = p 0 - ∫ r in (0 : ℝ)..s, q r := by
  by_cases hT : T = 0
  · subst T
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simp [hs0]
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  obtain ⟨c,hc⟩ := DeGiorgi.w11_ae_eq_ac_representative hT'
    (hp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hq.neg.mono_set Ioo_subset_Icc_self) (by
      intro η hη hηc hηs
      simpa only [Pi.neg_apply,neg_mul,mul_neg,integral_neg,neg_neg,mul_comm] using hw η hη hηc hηs)
  have hqi : IntervalIntegrable (fun s => -q s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT'.le).mpr hq.neg
  have hP : ContinuousOn (fun s => c+∫ r in (0 : ℝ)..s, -q r) (Icc (0 : ℝ) T) := by
    have h := hqi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have hh := h.continuousOn
    rw [uIcc_of_le hT'.le] at hh
    exact continuousOn_const.add hh
  have hc' : p =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun s => c+∫ r in (0 : ℝ)..s, -q r := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc,Pi.neg_apply] using hc
  have he := Measure.eqOn_Icc_of_ae_eq volume hT'.ne hc' hp hP
  have hc0 : c = p 0 := by simpa using (he ⟨le_rfl,hT'.le⟩).symm
  intro s hs
  have hh := he hs
  dsimp only at hh
  rw [hc0,intervalIntegral.integral_neg] at hh
  simpa only [sub_eq_add_neg] using hh

private theorem regularity_of_primitive {T : ℝ≥0} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (0 : ℝ) T)) (hq : IntegrableOn q (Icc (0 : ℝ) T) volume)
    (he : ∀ s ∈ Icc (0 : ℝ) T, p s = p 0 - ∫ r in (0 : ℝ)..s, q r) :
    AbsolutelyContinuousOnInterval p 0 T ∧
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt p (-q s) s) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      IntegrableOn (fun s => deriv η s*p s) (Ioo (0 : ℝ) T) volume ∧
      IntegrableOn (fun s => η s*q s) (Ioo (0 : ℝ) T) volume ∧
      (∫ s in Ioo (0 : ℝ) T, deriv η s*p s) = ∫ s in Ioo (0 : ℝ) T, η s*q s) := by
  have hT : (0 : ℝ) ≤ T := T.property
  have hqi : IntervalIntegrable q volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hq
  have hP := hqi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => p 0) 0 T :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval p 0 T := (hc.sub hP).congr (by
    intro s hs
    rw [uIcc_of_le hT] at hs
    exact (he s hs).symm)
  have hd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt p (-q s) s := by
    filter_upwards [hqi.ae_hasDerivAt_integral.filter_mono
      (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioo] with s hs hm
    have hm' : s ∈ uIcc (0 : ℝ) T := by rw [uIcc_of_le hT]; exact ⟨hm.1.le,hm.2.le⟩
    have hdP := (hs hm' 0 left_mem_uIcc).const_sub (p 0)
    apply hdP.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with r hr
    exact he r ⟨hr.1.le,hr.2.le⟩
  refine ⟨hac,hd,?_⟩
  intro η hη _hηc hηs
  have hi1 : IntegrableOn (fun s => deriv η s*p s) (Icc (0 : ℝ) T) volume :=
    ((hη.continuous_deriv (by norm_cast)).continuousOn.mul hp).integrableOn_Icc
  have hi2 : IntegrableOn (fun s => η s*q s) (Icc (0 : ℝ) T) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact hqi.continuousOn_mul hη.continuous.continuousOn
  refine ⟨hi1.mono_set Ioo_subset_Icc_self,hi2.mono_set Ioo_subset_Icc_self,?_⟩
  have hη0 : η 0 = 0 := by
    by_contra hn
    exact (lt_irrefl (0 : ℝ)) (hηs (subset_tsupport η hn)).1
  have hηT : η T = 0 := by
    by_contra hn
    exact (lt_irrefl (T : ℝ)) (hηs (subset_tsupport η hn)).2
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    (hη.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hibp := hac.integral_mul_deriv_eq_deriv_mul hηac
  rw [hη0,hηT,mul_zero,mul_zero,sub_self,zero_sub] at hibp
  have hset (f : ℝ → ℝ) : (∫ s in Ioo (0 : ℝ) T, f s) = ∫ s in (0 : ℝ)..T, f s := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [← hset,← hset] at hibp
  have hder : (∫ s in Ioo (0 : ℝ) T, deriv p s*η s) =
      -(∫ s in Ioo (0 : ℝ) T, η s*q s) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hd] with s hs
    rw [hs.deriv]
    ring
  rw [hder,neg_neg] at hibp
  simpa only [mul_comm] using hibp

private theorem mass_continuous (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (u : ℝ≥0 → TensorL2 1 0 g) (hu : ContinuousOn u (Iic T)) (b : TensorH1Compl g 1 0) :
    ContinuousOn (fun s : ℝ => ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
      (Icc (0 : ℝ) T) :=
  (hu.comp continuous_real_toNNReal.continuousOn
    (fun _ hs => Real.toNNReal_le_iff_le_coe.mpr hs.2)).inner continuousOn_const

private theorem interval_time (t : ℝ≥0) (q : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..t, q s) = ∫ s, q s ∂vectorConnectionTimeMeasure t := by
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.property),
    vectorConnectionTimeMeasure]
  exact setIntegral_congr_set Ioc_ae_eq_Icc

private theorem energy_primitive (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g) (v : VectorConnectionTimeH1 g T)
    (hu : VectorConnectionEnergySolution g T f u v) (b : TensorH1Compl g 1 0) :
    ∀ s ∈ Icc (0 : ℝ) T,
      ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
        ⟪u 0,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
          ∫ r in (0 : ℝ)..s, ⟪tensorCovGradL2Compl g 1 0 (v r),
            tensorCovGradL2Compl g 1 0 b⟫_ℝ := by
  intro s hs
  have h := hu.2.2.2 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) b
  rw [← interval_time,Real.coe_toNNReal s hs.1,← hu.2.1] at h
  linarith

/-- Actual integrated energy solutions have scalar absolute continuity and literal time tests. -/
theorem VectorConnectionEnergySolution.time_pairing (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionEnergySolution g T f u v)
    (b : TensorH1Compl g 1 0) :
    Integrable (fun s : ℝ => ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
      (vectorConnectionTimeMeasure T) ∧
    Integrable (fun s => ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ)
      (vectorConnectionTimeMeasure T) ∧
    AbsolutelyContinuousOnInterval
      (fun s : ℝ => ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) 0 T ∧
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun r : ℝ => ⟪u r.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
        (-⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) s) ∧
    (∀ t : ℝ≥0, t ≤ T →
      ⟪u t,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-⟪u 0,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
        -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
          ∂vectorConnectionTimeMeasure t)) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      IntegrableOn (fun s => deriv η s*⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
        (Ioo (0 : ℝ) T) volume ∧
      IntegrableOn (fun s => η s*⟪tensorCovGradL2Compl g 1 0 (v s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ) (Ioo (0 : ℝ) T) volume ∧
      (∫ s in Ioo (0 : ℝ) T, deriv η s*⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) =
        ∫ s in Ioo (0 : ℝ) T, η s*⟪tensorCovGradL2Compl g 1 0 (v s),
          tensorCovGradL2Compl g 1 0 b⟫_ℝ) := by
  have hp := mass_continuous g T u hu.1 b
  have hq := (vectorConnectionTimeGradientIntegral_pairing g T T le_rfl v b).1
  have he := energy_primitive g T f u v hu b
  have hr := regularity_of_primitive hp hq (by simpa only [Real.toNNReal_zero] using he)
  refine ⟨hp.integrableOn_Icc,hq,hr.1,hr.2.1,?_,hr.2.2⟩
  intro t ht
  simpa only [hu.2.1] using hu.2.2.2 t ht b

/-- Literal compact time and compact spatial testing with the actual continuous initial trace. -/
def VectorConnectionDistributionalCompactEnergySolution (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) : Prop :=
  ContinuousOn u (Iic T) ∧ u 0 = f ∧
  (∀ᵐ s ∂vectorConnectionTimeMeasure T, TensorH1ComplToTensorL2 g 1 0 (v s) = u s.toNNReal) ∧
  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M), ∀ η : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo (0 : ℝ) T →
    let b := smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X)
    (∫ s in Ioo (0 : ℝ) T, deriv η s*⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) =
      ∫ s in Ioo (0 : ℝ) T, η s*⟪tensorCovGradL2Compl g 1 0 (v s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ

/-- Distributional compact tests and the actual trace recover exactly the integrated predicate. -/
theorem vectorConnectionDistributionalCompactEnergySolution_iff (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) :
    VectorConnectionDistributionalCompactEnergySolution g T f u v ↔
      VectorConnectionCompactEnergySolution g T f u v := by
  constructor
  · rintro ⟨hc,h0,hr,hw⟩
    refine ⟨hc,h0,hr,?_⟩
    intro t ht X
    let b := smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X)
    have hp := mass_continuous g T u hc b
    have hq := (vectorConnectionTimeGradientIntegral_pairing g T T le_rfl v b).1
    have he := primitive_of_distributional hp hq (hw X)
    have h := he (t : ℝ) ⟨t.property,ht⟩
    simp only [Real.toNNReal_coe,Real.toNNReal_zero,h0,interval_time] at h
    change ⟪u t,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ = _
    linarith
  · intro hu
    have h := (vectorConnectionCompactEnergySolution_iff g T f u v).mp hu
    refine ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩
    intro X η hη hηc hηs
    exact (h.time_pairing g T f u v _).2.2.2.2.2 η hη hηc hηs |>.2.2

/-- Literal distributional candidates identify the same native evolution and exact energy. -/
theorem VectorConnectionDistributionalCompactEnergySolution.identify
    (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (f : TensorL2 1 0 g)
    (u : ℝ≥0 → TensorL2 1 0 g) (v : VectorConnectionTimeH1 g T)
    (hu : VectorConnectionDistributionalCompactEnergySolution g T f u v) :
    (∀ t : ℝ≥0, t ≤ T → u t = vectorConnectionEvolution g t f) ∧
    v = vectorConnectionEvolutionTimeH1 g T f ∧
    (∀ t : ℝ≥0, t ≤ T → Integrable (fun s => ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2)
        (vectorConnectionTimeMeasure t) ∧
      ‖u t‖ ^ 2+2*(∫ s, ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2
        ∂vectorConnectionTimeMeasure t) = ‖f‖ ^ 2) :=
  ((vectorConnectionDistributionalCompactEnergySolution_iff g T f u v).mp hu).identify
    g T f u v

/-- Distributional compact testing produces all native scalar temporal regularity. -/
theorem VectorConnectionDistributionalCompactEnergySolution.time_pairing
    (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T)
    (hu : VectorConnectionDistributionalCompactEnergySolution g T f u v)
    (b : TensorH1Compl g 1 0) :
    Integrable (fun s : ℝ => ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
      (vectorConnectionTimeMeasure T) ∧
    Integrable (fun s => ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ)
      (vectorConnectionTimeMeasure T) ∧
    AbsolutelyContinuousOnInterval
      (fun s : ℝ => ⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) 0 T ∧
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun r : ℝ => ⟪u r.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
        (-⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) s) ∧
    (∀ t : ℝ≥0, t ≤ T →
      ⟪u t,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-⟪u 0,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
        -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
          ∂vectorConnectionTimeMeasure t)) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      IntegrableOn (fun s => deriv η s*⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
        (Ioo (0 : ℝ) T) volume ∧
      IntegrableOn (fun s => η s*⟪tensorCovGradL2Compl g 1 0 (v s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ) (Ioo (0 : ℝ) T) volume ∧
      (∫ s in Ioo (0 : ℝ) T, deriv η s*⟪u s.toNNReal,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) =
        ∫ s in Ioo (0 : ℝ) T, η s*⟪tensorCovGradL2Compl g 1 0 (v s),
          tensorCovGradL2Compl g 1 0 b⟫_ℝ) := by
  have h := (vectorConnectionDistributionalCompactEnergySolution_iff g T f u v).mp hu
  exact ((vectorConnectionCompactEnergySolution_iff g T f u v).mp h).time_pairing g T f u v b

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
