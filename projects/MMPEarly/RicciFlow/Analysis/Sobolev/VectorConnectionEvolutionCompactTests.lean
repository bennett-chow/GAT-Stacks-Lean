/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionWeakUniqueness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact spatial tests for the native vector energy evolution

The actual time-covariant integral is bounded, so compact smooth spatial tests extend to native H¹.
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

private theorem time_le {t T : ℝ≥0} (ht : t ≤ T) :
    vectorConnectionTimeMeasure t ≤ vectorConnectionTimeMeasure T :=
  volume.restrict_mono_set (Icc_subset_Icc le_rfl ht)

private instance time_finite (T : ℝ≥0) : IsFiniteMeasure (vectorConnectionTimeMeasure T) :=
  ⟨by simpa only [vectorConnectionTimeMeasure,Measure.restrict_apply_univ] using
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (T : ℝ))).measure_lt_top⟩

private theorem class_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure ℝ} {f : ℝ → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with s hs
  rw [hs,real_inner_self_eq_norm_sq]

private theorem time_integral_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (T t : ℝ≥0) (ht : t ≤ T) (v : Lp F 2 (vectorConnectionTimeMeasure T)) :
    ‖∫ s, v s ∂vectorConnectionTimeMeasure t‖ ≤ Real.sqrt (t : ℝ)*‖v‖ := by
  have hv := (Lp.memLp v).mono_measure (time_le ht)
  have hi := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let vr := hv.toLp (fun s => v s)
  have hvr : ‖vr‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ (time_le ht))
  let z := ∫ s, v s ∂vectorConnectionTimeMeasure t
  have hc : MemLp (fun _s : ℝ => z) 2 (vectorConnectionTimeMeasure t) := memLp_const _
  let c := hc.toLp (fun _s => z)
  have hc2 : ‖c‖ ^ 2 = (t : ℝ)*‖z‖ ^ 2 := by
    rw [class_norm_sq hc]
    simp [vectorConnectionTimeMeasure,integral_const,Measure.real,Real.volume_Icc]
  have hcn : ‖c‖ = Real.sqrt (t : ℝ)*‖z‖ := by
    have hsq : (Real.sqrt (t : ℝ)*‖z‖) ^ 2 = (t : ℝ)*‖z‖ ^ 2 := by
      rw [mul_pow,Real.sq_sqrt (show (0 : ℝ) ≤ (t : ℝ) from t.property)]
    nlinarith [norm_nonneg c,mul_nonneg (Real.sqrt_nonneg (t : ℝ)) (norm_nonneg z)]
  have hcj : ⟪c,vr⟫_ℝ = ‖z‖ ^ 2 := by
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ s, ⟪z,v s⟫_ℝ ∂vectorConnectionTimeMeasure t := by
        apply integral_congr_ae
        filter_upwards [hc.coeFn_toLp,hv.coeFn_toLp] with s hs hv'
        rw [hs,hv']
      _ = ‖z‖ ^ 2 := by rw [integral_inner hi z,real_inner_self_eq_norm_sq]
  have hcs := real_inner_le_norm c vr
  rw [hcj,hcn] at hcs
  have hb : ‖z‖ ≤ Real.sqrt (t : ℝ)*‖vr‖ := by
    by_cases hz : ‖z‖ = 0
    · rw [hz]
      positivity
    · have hz' := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      nlinarith
  exact hb.trans (mul_le_mul_of_nonneg_left hvr (Real.sqrt_nonneg (t : ℝ)))

/-- Every native time-class covariant gradient is Bochner integrable on subintervals. -/
theorem vectorConnectionTimeGradient_integrable (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T) :
    Integrable (fun s => tensorCovGradL2Compl g 1 0 (v s)) (vectorConnectionTimeMeasure t) :=
  ((tensorCovGradL2Compl g 1 0).comp_memLp'
    ((Lp.memLp v).mono_measure (time_le ht))).integrable (by norm_num)

private def gradientIntegralLin (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) : VectorConnectionTimeH1 g T →ₗ[ℝ] TensorL2 1 1 g where
  toFun v := ∫ s, tensorCovGradL2Compl g 1 0 (v s) ∂vectorConnectionTimeMeasure t
  map_add' v w := by
    have ha := (Lp.coeFn_add v w).filter_mono (ae_mono (time_le ht))
    have he : (fun s => tensorCovGradL2Compl g 1 0 ((v+w) s)) =ᵐ[
        vectorConnectionTimeMeasure t] fun s =>
        tensorCovGradL2Compl g 1 0 (v s)+tensorCovGradL2Compl g 1 0 (w s) := by
      filter_upwards [ha] with s hs
      rw [hs,Pi.add_apply,map_add]
    rw [integral_congr_ae he,integral_add (vectorConnectionTimeGradient_integrable g T t ht v)
      (vectorConnectionTimeGradient_integrable g T t ht w)]
  map_smul' c v := by
    have ha := (Lp.coeFn_smul c v).filter_mono (ae_mono (time_le ht))
    have he : (fun s => tensorCovGradL2Compl g 1 0 ((c • v) s)) =ᵐ[
        vectorConnectionTimeMeasure t] fun s => c • tensorCovGradL2Compl g 1 0 (v s) := by
      filter_upwards [ha] with s hs
      rw [hs,Pi.smul_apply,map_smul]
    rw [integral_congr_ae he,integral_smul]
    rfl

private theorem gradientIntegral_bound (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T) :
    ‖gradientIntegralLin g T t ht v‖ ≤ Real.sqrt (t : ℝ)*‖v‖ := by
  change ‖∫ s, tensorCovGradL2Compl g 1 0 (v s) ∂vectorConnectionTimeMeasure t‖ ≤ _
  rw [(tensorCovGradL2Compl g 1 0).integral_comp_comm
    (((Lp.memLp v).mono_measure (time_le ht)).integrable (by norm_num))]
  exact (tensorCovGradL2Compl_apply_norm_le g 1 0 _).trans (time_integral_bound T t ht v)

/-- The bounded integral of the completed covariant gradient over the smaller time interval. -/
def vectorConnectionTimeGradientIntegral (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) : VectorConnectionTimeH1 g T →L[ℝ] TensorL2 1 1 g :=
  (gradientIntegralLin g T t ht).mkContinuous (Real.sqrt (t : ℝ))
    (gradientIntegral_bound g T t ht)

/-- The sharp geometric-free time factor is the square root of the actual interval length. -/
theorem vectorConnectionTimeGradientIntegral_norm (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) :
    ‖vectorConnectionTimeGradientIntegral g T t ht‖ ≤ Real.sqrt (t : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (gradientIntegral_bound g T t ht)

/-- The bounded map is the actual Bochner integral of the supplied native time representative. -/
theorem vectorConnectionTimeGradientIntegral_apply (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T) :
    vectorConnectionTimeGradientIntegral g T t ht v =
      ∫ s, tensorCovGradL2Compl g 1 0 (v s) ∂vectorConnectionTimeMeasure t := rfl

/-- Fixed native test pairings are integrable and commute with the actual bounded time integral. -/
theorem vectorConnectionTimeGradientIntegral_pairing (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T) (b : TensorH1Compl g 1 0) :
    Integrable (fun s => ⟪tensorCovGradL2Compl g 1 0 (v s),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ) (vectorConnectionTimeMeasure t) ∧
    (∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
      ∂vectorConnectionTimeMeasure t) =
      ⟪vectorConnectionTimeGradientIntegral g T t ht v,tensorCovGradL2Compl g 1 0 b⟫_ℝ := by
  have hi := vectorConnectionTimeGradient_integrable g T t ht v
  refine ⟨hi.inner_const _,?_⟩
  simp_rw [real_inner_comm (tensorCovGradL2Compl g 1 0 b)]
  exact integral_inner hi _

/-- A.e.-equivalent raw time representatives give the same integrable covariant value. -/
theorem vectorConnectionTimeGradientIntegral_rep (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T)
    (q : ℝ → TensorH1Compl g 1 0) (hq : q =ᵐ[vectorConnectionTimeMeasure T] v) :
    Integrable (fun s => tensorCovGradL2Compl g 1 0 (q s)) (vectorConnectionTimeMeasure t) ∧
    vectorConnectionTimeGradientIntegral g T t ht v =
      ∫ s, tensorCovGradL2Compl g 1 0 (q s) ∂vectorConnectionTimeMeasure t := by
  have he := (hq.filter_mono (ae_mono (time_le ht))).fun_comp (tensorCovGradL2Compl g 1 0)
  exact ⟨(vectorConnectionTimeGradient_integrable g T t ht v).congr he.symm,
    integral_congr_ae he.symm⟩

/-- The same time factor controls the error in approximating an arbitrary native spatial test. -/
theorem vectorConnectionTimeGradientIntegral_test_error (g : SmoothRiemannianMetric I M)
    (T t : ℝ≥0) (ht : t ≤ T) (v : VectorConnectionTimeH1 g T)
    (b c : TensorH1Compl g 1 0) :
    |(∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
      ∂vectorConnectionTimeMeasure t)-
      (∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 c⟫_ℝ
        ∂vectorConnectionTimeMeasure t)| ≤ Real.sqrt (t : ℝ)*‖v‖*‖b-c‖ := by
  rw [(vectorConnectionTimeGradientIntegral_pairing g T t ht v b).2,
    (vectorConnectionTimeGradientIntegral_pairing g T t ht v c).2,← inner_sub_right,← map_sub]
  have hb := (vectorConnectionTimeGradientIntegral g T t ht).le_opNorm v
  have hn := vectorConnectionTimeGradientIntegral_norm g T t ht
  have hv : ‖vectorConnectionTimeGradientIntegral g T t ht v‖ ≤ Real.sqrt (t : ℝ)*‖v‖ :=
    hb.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  calc
    _ ≤ ‖vectorConnectionTimeGradientIntegral g T t ht v‖*‖tensorCovGradL2Compl g 1 0 (b-c)‖ :=
      abs_real_inner_le_norm (vectorConnectionTimeGradientIntegral g T t ht v)
        (tensorCovGradL2Compl g 1 0 (b-c))
    _ ≤ _ := mul_le_mul hv (tensorCovGradL2Compl_apply_norm_le g 1 0 (b-c))
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Integrated weak testing only against actual compact smooth tangent fields. -/
def VectorConnectionCompactEnergySolution (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) : Prop :=
  ContinuousOn u (Iic T) ∧ u 0 = f ∧
  (∀ᵐ s ∂vectorConnectionTimeMeasure T, TensorH1ComplToTensorL2 g 1 0 (v s) = u s.toNNReal) ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    let b := smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X)
    ⟪u t,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
      -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (v s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
        ∂vectorConnectionTimeMeasure t)

/-- Actual compact spatial tests are equivalent to all native H¹ tests. -/
theorem vectorConnectionCompactEnergySolution_iff (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) :
    VectorConnectionCompactEnergySolution g T f u v ↔ VectorConnectionEnergySolution g T f u v := by
  constructor
  · rintro ⟨hc,h0,hr,hw⟩
    refine ⟨hc,h0,hr,?_⟩
    intro t ht b
    let j := TensorH1ComplToTensorL2 g 1 0
    let N := tensorCovGradL2Compl g 1 0
    let J := vectorConnectionTimeGradientIntegral g T t ht v
    let F := fun c : TensorH1Compl g 1 0 => ⟪u t-f,j c⟫_ℝ+⟪J,N c⟫_ℝ
    have hF : Continuous F :=
      (continuous_const.inner j.continuous).add (continuous_const.inner N.continuous)
    have hz : F = fun _ => 0 := by
      apply (denseRange_compactTangentTensorH1 g).equalizer hF continuous_const
      funext X
      have h := hw t ht X
      dsimp only [Function.comp_def,F,j,N,J]
      rw [inner_sub_left,← (vectorConnectionTimeGradientIntegral_pairing g T t ht v _).2]
      linarith
    have h := congrFun hz b
    dsimp only [F,j,N,J] at h
    rw [inner_sub_left,← (vectorConnectionTimeGradientIntegral_pairing g T t ht v b).2] at h
    linarith
  · intro hu
    exact ⟨hu.1,hu.2.1,hu.2.2.1,fun t ht X => hu.2.2.2 t ht _⟩

/-- Compact spatial testing kills the actual native H¹ Riesz residual on every subinterval. -/
theorem VectorConnectionCompactEnergySolution.residual (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionCompactEnergySolution g T f u v)
    (t : ℝ≥0) (ht : t ≤ T) :
    (TensorH1ComplToTensorL2 g 1 0).adjoint (u t-f)+
      (tensorCovGradL2Compl g 1 0).adjoint
        (vectorConnectionTimeGradientIntegral g T t ht v) = 0 := by
  have h := (vectorConnectionCompactEnergySolution_iff g T f u v).mp hu
  apply ext_inner_right ℝ
  intro b
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,inner_zero_left,inner_sub_left,
    ← (vectorConnectionTimeGradientIntegral_pairing g T t ht v b).2]
  linarith [h.2.2.2 t ht b]

/-- Compact-test candidates identify the actual evolution, native time class and exact energy. -/
theorem VectorConnectionCompactEnergySolution.identify (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (u : ℝ≥0 → TensorL2 1 0 g)
    (v : VectorConnectionTimeH1 g T) (hu : VectorConnectionCompactEnergySolution g T f u v) :
    (∀ t : ℝ≥0, t ≤ T → u t = vectorConnectionEvolution g t f) ∧
    v = vectorConnectionEvolutionTimeH1 g T f ∧
    (∀ t : ℝ≥0, t ≤ T → Integrable (fun s => ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2)
        (vectorConnectionTimeMeasure t) ∧
      ‖u t‖ ^ 2+2*(∫ s, ‖tensorCovGradL2Compl g 1 0 (v s)‖ ^ 2
        ∂vectorConnectionTimeMeasure t) = ‖f‖ ^ 2) := by
  have h := (vectorConnectionCompactEnergySolution_iff g T f u v).mp hu
  exact ⟨h.eq_evolution g T f u v,h.eq_timeH1 g T f u v,h.energy g T f u v⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
