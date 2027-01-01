/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionGenerator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-time native energy for arbitrary true-L² vector data

The actual evolution has a canonical time-L² native H¹ realization and integrated weak equation.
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

/-- The actual finite time measure on the closed nonnegative interval. -/
abbrev vectorConnectionTimeMeasure (T : ℝ≥0) : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) (T : ℝ))

/-- The existing native time-L² carrier with values in the original native H¹ space. -/
abbrev VectorConnectionTimeH1 (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :=
  Lp (TensorH1Compl g 1 0) 2 (vectorConnectionTimeMeasure T)

private instance time_finite (T : ℝ≥0) : IsFiniteMeasure (vectorConnectionTimeMeasure T) :=
  ⟨by simpa only [vectorConnectionTimeMeasure,Measure.restrict_apply_univ] using
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (T : ℝ))).measure_lt_top⟩

private abbrev curve (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) (s : ℝ) :=
  vectorConnectionEvolutionH1 g s.toNNReal z

private theorem curve_continuous (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) : Continuous (curve g z) :=
  (vectorConnectionEvolutionH1_continuous g z).comp continuous_real_toNNReal

/-- Actual-domain H¹ trajectories belong to native time L² on every finite interval. -/
theorem vectorConnectionEvolutionH1_memLp (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    MemLp (fun s : ℝ => vectorConnectionEvolutionH1 g s.toNNReal z) 2
      (vectorConnectionTimeMeasure T) := by
  apply (memLp_two_iff_integrable_sq_norm (curve_continuous g z).aestronglyMeasurable).mpr
  exact ((curve_continuous g z).norm.pow 2).integrableOn_Icc

private theorem class_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure ℝ} {f : ℝ → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with s hs
  rw [hs,real_inner_self_eq_norm_sq]

private theorem time_integral_const (T : ℝ≥0) (c : ℝ) :
    (∫ _s, c ∂vectorConnectionTimeMeasure T) = (T : ℝ)*c := by
  simp [vectorConnectionTimeMeasure,integral_const,Measure.real,Real.volume_Icc]

private theorem curve_energy_continuous (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    Continuous (fun s : ℝ => ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2) :=
  ((tensorCovGradL2Compl g 1 0).continuous.comp (curve_continuous g z)).norm.pow 2

/-- Actual-domain mass plus twice integrated physical covariant energy equals initial mass. -/
theorem vectorConnectionEvolutionH1_integrated_energy (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖vectorConnectionEvolution g T (z : TensorL2 1 0 g)‖ ^ 2 +
      2 * (∫ s, ‖tensorCovGradL2Compl g 1 0
        (vectorConnectionEvolutionH1 g s.toNNReal z)‖ ^ 2
          ∂vectorConnectionTimeMeasure T) = ‖(z : TensorL2 1 0 g)‖ ^ 2 := by
  have hc : Continuous (fun s : ℝ =>
      ‖vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g)‖ ^ 2) :=
    ((vectorConnectionEvolution_continuous g (z : TensorL2 1 0 g)).comp
      continuous_real_toNNReal).norm.pow 2
  have hd : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ), HasDerivAt
      (fun u : ℝ => ‖vectorConnectionEvolution g u.toNNReal (z : TensorL2 1 0 g)‖ ^ 2)
      (-2 * ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2) s := by
    intro s hs
    have h := vectorConnectionEvolution_norm_sq_hasDerivWithinAt g s.toNNReal z
    rw [Real.coe_toNNReal s hs.1.le] at h
    exact h.hasDerivAt (Ici_mem_nhds hs.1)
  have he : (∫ s in (0 : ℝ)..(T : ℝ),
      -2 * ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2) =
      ‖vectorConnectionEvolution g (T : ℝ).toNNReal (z : TensorL2 1 0 g)‖ ^ 2 -
      ‖vectorConnectionEvolution g (0 : ℝ).toNNReal (z : TensorL2 1 0 g)‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.property hc.continuousOn
      hd (((curve_energy_continuous g z).const_mul (-2)).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_const_mul,Real.toNNReal_coe,Real.toNNReal_zero,
    vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply] at he
  have hi : (∫ s in (0 : ℝ)..(T : ℝ), ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2) =
      ∫ s, ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2 ∂vectorConnectionTimeMeasure T := by
    exact (intervalIntegral.integral_of_le (μ := volume)
      (f := fun s : ℝ => ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2)
      (show (0 : ℝ) ≤ (T : ℝ) from T.property)).trans integral_Icc_eq_integral_Ioc.symm
  rw [hi] at he
  linarith

private theorem curve_add (g : SmoothRiemannianMetric I M)
    (z w : (vectorWeakConnectionLaplacian g).domain) (s : ℝ) :
    curve g (z+w) s = curve g z s+curve g w s := by
  apply vectorH1ToTensorL2_injective g
  simp only [map_add,vectorConnectionEvolutionH1_inclusion,Submodule.coe_add]

private theorem curve_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (z : (vectorWeakConnectionLaplacian g).domain) (s : ℝ) :
    curve g (c • z) s = c • curve g z s := by
  apply vectorH1ToTensorL2_injective g
  simp only [map_smul,vectorConnectionEvolutionH1_inclusion,Submodule.coe_smul]

private def domain_time (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    (vectorWeakConnectionLaplacian g).domain →ₗ[ℝ] VectorConnectionTimeH1 g T where
  toFun z := (vectorConnectionEvolutionH1_memLp g T z).toLp (curve g z)
  map_add' z w := by
    apply Lp.ext
    filter_upwards [(vectorConnectionEvolutionH1_memLp g T (z+w)).coeFn_toLp,
      (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp,
      (vectorConnectionEvolutionH1_memLp g T w).coeFn_toLp,
      Lp.coeFn_add ((vectorConnectionEvolutionH1_memLp g T z).toLp (curve g z))
        ((vectorConnectionEvolutionH1_memLp g T w).toLp (curve g w))] with s ha hz hw hab
    exact ha.trans ((curve_add g z w s).trans
      ((congrArg₂ (· + ·) hz hw).symm.trans hab.symm))
  map_smul' c z := by
    apply Lp.ext
    filter_upwards [(vectorConnectionEvolutionH1_memLp g T (c • z)).coeFn_toLp,
      (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp,
      Lp.coeFn_smul c ((vectorConnectionEvolutionH1_memLp g T z).toLp (curve g z))]
      with s ha hz hab
    exact ha.trans ((curve_smul g c z s).trans
      ((congrArg (c • ·) hz).symm.trans hab.symm))

private theorem domain_time_sq_le (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖domain_time g T z‖ ^ 2 ≤ ((T : ℝ)+1/2) * ‖(z : TensorL2 1 0 g)‖ ^ 2 := by
  have hc := ((vectorConnectionEvolution_continuous g (z : TensorL2 1 0 g)).comp
    continuous_real_toNNReal).norm.pow 2
  have hm : Integrable (fun s : ℝ =>
      ‖vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g)‖ ^ 2)
      (vectorConnectionTimeMeasure T) := hc.integrableOn_Icc
  have hn : Integrable (fun s => ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2)
      (vectorConnectionTimeMeasure T) := (curve_energy_continuous g z).integrableOn_Icc
  have hsplit : (∫ s, ‖curve g z s‖ ^ 2 ∂vectorConnectionTimeMeasure T) =
      (∫ s, ‖vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g)‖ ^ 2
        ∂vectorConnectionTimeMeasure T) +
      ∫ s, ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2 ∂vectorConnectionTimeMeasure T := by
    rw [← integral_add hm hn]
    apply integral_congr_ae
    filter_upwards [] with s
    rw [vectorH1_norm_sq_eq_mass_add_covGrad,vectorConnectionEvolutionH1_inclusion]
  have hb : (∫ s, ‖vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g)‖ ^ 2
        ∂vectorConnectionTimeMeasure T) ≤ (T : ℝ) * ‖(z : TensorL2 1 0 g)‖ ^ 2 := by
    rw [← time_integral_const]
    apply integral_mono_ae hm (integrable_const _)
    filter_upwards [] with s
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      (vectorConnectionEvolution_contract g s.toNNReal z)
  have he := vectorConnectionEvolutionH1_integrated_energy g T z
  change ‖(vectorConnectionEvolutionH1_memLp g T z).toLp (curve g z)‖ ^ 2 ≤ _
  rw [class_norm_sq,hsplit]
  nlinarith [sq_nonneg ‖vectorConnectionEvolution g T (z : TensorL2 1 0 g)‖]

private theorem domain_time_bound (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖domain_time g T z‖ ≤ Real.sqrt ((T : ℝ)+1/2) * ‖(z : TensorL2 1 0 g)‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact domain_time_sq_le g T z

/-- The canonical finite-time native H¹ energy realization of every actual true-L² datum. -/
def vectorConnectionEvolutionTimeH1 (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    TensorL2 1 0 g →L[ℝ] VectorConnectionTimeH1 g T :=
  (domain_time g T).extendOfNorm (vectorWeakConnectionLaplacian g).domain.subtype

/-- On the actual operator domain the time class is exactly the original native H¹ curve. -/
theorem vectorConnectionEvolutionTimeH1_domain (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionEvolutionTimeH1 g T (z : TensorL2 1 0 g) =
      (vectorConnectionEvolutionH1_memLp g T z).toLp
        (fun s : ℝ => vectorConnectionEvolutionH1 g s.toNNReal z) :=
  LinearMap.extendOfNorm_eq (dense_vectorWeakConnectionLaplacian_domain g).denseRange_val
    ⟨Real.sqrt ((T : ℝ)+1/2),domain_time_bound g T⟩ z

/-- The finite-time native H¹ realization has the actual quantitative operator norm bound. -/
theorem vectorConnectionEvolutionTimeH1_norm_le (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    ‖vectorConnectionEvolutionTimeH1 g T‖ ≤ Real.sqrt ((T : ℝ)+1/2) :=
  LinearMap.opNorm_extendOfNorm_le (dense_vectorWeakConnectionLaplacian_domain g).denseRange_val
    (Real.sqrt_nonneg _) (domain_time_bound g T)

/-- Squared time-H¹ mass has coefficient T plus one half for every true-L² initial datum. -/
theorem vectorConnectionEvolutionTimeH1_sq_le (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ‖vectorConnectionEvolutionTimeH1 g T f‖ ^ 2 ≤ ((T : ℝ)+1/2) * ‖f‖ ^ 2 := by
  have h := (vectorConnectionEvolutionTimeH1 g T).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (vectorConnectionEvolutionTimeH1_norm_le g T) (norm_nonneg f))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr h
  simpa only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ)+1/2)] using hs

private theorem mass_memLp (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) :
    MemLp (fun s : ℝ => vectorConnectionEvolution g s.toNNReal f) 2
      (vectorConnectionTimeMeasure T) := by
  have hc := (vectorConnectionEvolution_continuous g f).comp continuous_real_toNNReal
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (hc.norm.pow 2).integrableOn_Icc

private def mass_linear (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    TensorL2 1 0 g →ₗ[ℝ] Lp (TensorL2 1 0 g) 2 (vectorConnectionTimeMeasure T) where
  toFun f := (mass_memLp g T f).toLp (fun s => vectorConnectionEvolution g s.toNNReal f)
  map_add' f h := by
    exact (MemLp.toLp_congr (mass_memLp g T (f+h))
      ((mass_memLp g T f).add (mass_memLp g T h))
      (ae_of_all _ (fun s => map_add (vectorConnectionEvolution g s.toNNReal) f h))).trans
      (MemLp.toLp_add (mass_memLp g T f) (mass_memLp g T h))
  map_smul' c f := by
    exact (MemLp.toLp_congr (mass_memLp g T (c • f))
      ((mass_memLp g T f).const_smul c)
      (ae_of_all _ (fun s => map_smul (vectorConnectionEvolution g s.toNNReal) c f))).trans
      (MemLp.toLp_const_smul c (mass_memLp g T f))

private theorem mass_bound (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ‖mass_linear g T f‖ ≤ Real.sqrt (T : ℝ) * ‖f‖ := by
  dsimp only [mass_linear,LinearMap.coe_mk,AddHom.coe_mk]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (show (0 : ℝ) ≤ (T : ℝ) from T.property),class_norm_sq,
    ← time_integral_const]
  apply integral_mono_ae ((mass_memLp g T f).integrable_norm_pow (by norm_num)) (integrable_const _)
  filter_upwards [] with s
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (vectorConnectionEvolution_contract g s.toNNReal f)

private def mass_time (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    TensorL2 1 0 g →L[ℝ] Lp (TensorL2 1 0 g) 2 (vectorConnectionTimeMeasure T) :=
  LinearMap.mkContinuous (mass_linear g T) (Real.sqrt (T : ℝ)) (mass_bound g T)

private theorem mass_time_coe (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    mass_time g T f =ᵐ[vectorConnectionTimeMeasure T]
      fun s => vectorConnectionEvolution g s.toNNReal f := (mass_memLp g T f).coeFn_toLp

private theorem mass_time_eq (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    (TensorH1ComplToTensorL2 g 1 0).compLpL 2 (vectorConnectionTimeMeasure T)
      (vectorConnectionEvolutionTimeH1 g T f) = mass_time g T f := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => (TensorH1ComplToTensorL2 g 1 0).compLpL 2 (vectorConnectionTimeMeasure T)
      (vectorConnectionEvolutionTimeH1 g T v) = mass_time g T v) ?_ ?_ f
  · intro v hv
    let z : (vectorWeakConnectionLaplacian g).domain := ⟨v,hv⟩
    have hz : vectorConnectionEvolutionTimeH1 g T v =
        (vectorConnectionEvolutionH1_memLp g T z).toLp (curve g z) :=
      vectorConnectionEvolutionTimeH1_domain g T z
    apply Lp.ext
    filter_upwards [(TensorH1ComplToTensorL2 g 1 0).coeFn_compLpL
      (vectorConnectionEvolutionTimeH1 g T v),(mass_time_coe g T v),
      (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp] with s hj hm hq
    rw [hj,hm,hz,hq]
    exact vectorConnectionEvolutionH1_inclusion g s.toNNReal z
  · exact isClosed_eq
      (((TensorH1ComplToTensorL2 g 1 0).compLpL 2 (vectorConnectionTimeMeasure T)).continuous.comp
        (vectorConnectionEvolutionTimeH1 g T).continuous) (mass_time g T).continuous

/-- The produced native time-H¹ class realizes the original true-L² evolution almost everywhere. -/
theorem vectorConnectionEvolutionTimeH1_realizes (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ∀ᵐ s ∂vectorConnectionTimeMeasure T,
      TensorH1ComplToTensorL2 g 1 0 (vectorConnectionEvolutionTimeH1 g T f s) =
        vectorConnectionEvolution g s.toNNReal f := by
  have h := (TensorH1ComplToTensorL2 g 1 0).coeFn_compLpL
    (vectorConnectionEvolutionTimeH1 g T f)
  rw [mass_time_eq] at h
  exact h.symm.trans (mass_time_coe g T f)

private def grad_time (g : SmoothRiemannianMetric I M) (T : ℝ≥0) :
    TensorL2 1 0 g →L[ℝ] Lp (TensorL2 1 1 g) 2 (vectorConnectionTimeMeasure T) :=
  ((tensorCovGradL2Compl g 1 0).compLpL 2 (vectorConnectionTimeMeasure T)).comp
    (vectorConnectionEvolutionTimeH1 g T)

private theorem grad_time_coe (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    grad_time g T f =ᵐ[vectorConnectionTimeMeasure T]
      fun s => tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s) :=
  (tensorCovGradL2Compl g 1 0).coeFn_compLpL (vectorConnectionEvolutionTimeH1 g T f)

/-- The actual physical covariant energy of every produced time class is integrable. -/
theorem vectorConnectionEvolutionTimeH1_energy_integrable (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    Integrable (fun s => ‖tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2) (vectorConnectionTimeMeasure T) :=
  ((tensorCovGradL2Compl g 1 0).comp_memLp'
    (Lp.memLp (vectorConnectionEvolutionTimeH1 g T f))).integrable_norm_pow (by norm_num)

private theorem grad_time_norm_sq (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ‖grad_time g T f‖ ^ 2 = ∫ s, ‖tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2 ∂vectorConnectionTimeMeasure T := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [grad_time_coe g T f] with s hs
  rw [hs,real_inner_self_eq_norm_sq]

private theorem energy_full (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ‖vectorConnectionEvolution g T f‖ ^ 2+2*‖grad_time g T f‖ ^ 2 = ‖f‖ ^ 2 := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => ‖vectorConnectionEvolution g T v‖ ^ 2+2*‖grad_time g T v‖ ^ 2 = ‖v‖ ^ 2)
    ?_ ?_ f
  · intro v hv
    let z : (vectorWeakConnectionLaplacian g).domain := ⟨v,hv⟩
    have hq : vectorConnectionEvolutionTimeH1 g T v =ᵐ[vectorConnectionTimeMeasure T]
        curve g z := by
      rw [show v = (z : TensorL2 1 0 g) from rfl,vectorConnectionEvolutionTimeH1_domain]
      exact (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp
    rw [grad_time_norm_sq]
    have hi : (∫ s, ‖tensorCovGradL2Compl g 1 0
        (vectorConnectionEvolutionTimeH1 g T v s)‖ ^ 2 ∂vectorConnectionTimeMeasure T) =
        ∫ s, ‖tensorCovGradL2Compl g 1 0 (curve g z s)‖ ^ 2 ∂vectorConnectionTimeMeasure T :=
      integral_congr_ae (hq.fun_comp fun a => ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2)
    rw [hi]
    exact vectorConnectionEvolutionH1_integrated_energy g T z
  · exact isClosed_eq (((vectorConnectionEvolution g T).continuous.norm.pow 2).add
      (((grad_time g T).continuous.norm.pow 2).const_mul 2)) (continuous_norm.pow 2)

private theorem time_le {t T : ℝ≥0} (ht : t ≤ T) :
    vectorConnectionTimeMeasure t ≤ vectorConnectionTimeMeasure T :=
  volume.restrict_mono_set (Icc_subset_Icc le_rfl ht)

/-- On a smaller time interval the same produced native H¹ class agrees almost everywhere. -/
theorem vectorConnectionEvolutionTimeH1_restrict (g : SmoothRiemannianMetric I M)
    (t T : ℝ≥0) (ht : t ≤ T) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionTimeH1 g T f =ᵐ[vectorConnectionTimeMeasure t]
      vectorConnectionEvolutionTimeH1 g t f := by
  filter_upwards [(vectorConnectionEvolutionTimeH1_realizes g T f).filter_mono
    (ae_mono (time_le ht)),
    vectorConnectionEvolutionTimeH1_realizes g t f] with s hT ht'
  exact vectorH1ToTensorL2_injective g (hT.trans ht'.symm)

/-- Arbitrary true-L² data satisfy exact physical energy equality on every smaller interval. -/
theorem vectorConnectionEvolutionTimeH1_energy (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (t : ℝ≥0) (ht : t ≤ T) :
    ‖vectorConnectionEvolution g t f‖ ^ 2 +
      2 * (∫ s, ‖tensorCovGradL2Compl g 1 0
        (vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2
          ∂vectorConnectionTimeMeasure t) = ‖f‖ ^ 2 := by
  have hi := integral_congr_ae ((vectorConnectionEvolutionTimeH1_restrict g t T ht f).fun_comp
    fun a => ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2)
  simp only [Function.comp_def] at hi
  rw [hi,← grad_time_norm_sq]
  exact energy_full g t f

private theorem curve_weak_integrated (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) (b : TensorH1Compl g 1 0) :
    ⟪vectorConnectionEvolution g T (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪(z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
      -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
        ∂vectorConnectionTimeMeasure T) := by
  have hc : Continuous (fun s : ℝ => ⟪vectorConnectionEvolution g s.toNNReal
      (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) :=
    ((vectorConnectionEvolution_continuous g (z : TensorL2 1 0 g)).comp
      continuous_real_toNNReal).inner continuous_const
  have hp : Continuous (fun s : ℝ =>
      ⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) :=
    ((tensorCovGradL2Compl g 1 0).continuous.comp (curve_continuous g z)).inner continuous_const
  have hd : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ), HasDerivAt
      (fun u : ℝ => ⟪vectorConnectionEvolution g u.toNNReal
        (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
      (-⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) s := by
    intro s hs
    have h := vectorConnectionEvolution_pairing_hasDerivWithinAt g s.toNNReal z b
    rw [Real.coe_toNNReal s hs.1.le] at h
    exact h.hasDerivAt (Ici_mem_nhds hs.1)
  have he : (∫ s in (0 : ℝ)..(T : ℝ),
      -⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) =
      ⟪vectorConnectionEvolution g (T : ℝ).toNNReal
        (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪vectorConnectionEvolution g (0 : ℝ).toNNReal
        (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.property hc.continuousOn
      hd (hp.neg.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg,Real.toNNReal_coe,Real.toNNReal_zero,
    vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply] at he
  have hi : (∫ s in (0 : ℝ)..(T : ℝ),
      ⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ) =
      ∫ s, ⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ
        ∂vectorConnectionTimeMeasure T :=
    (intervalIntegral.integral_of_le (μ := volume)
      (f := fun s : ℝ =>
        ⟪tensorCovGradL2Compl g 1 0 (curve g z s),tensorCovGradL2Compl g 1 0 b⟫_ℝ)
      (show (0 : ℝ) ≤ (T : ℝ) from T.property)).trans integral_Icc_eq_integral_Ioc.symm
  rw [hi] at he
  exact he.symm

private def const_grad (g : SmoothRiemannianMetric I M) (T : ℝ≥0) (b : TensorH1Compl g 1 0) :
    Lp (TensorL2 1 1 g) 2 (vectorConnectionTimeMeasure T) :=
  (memLp_const (tensorCovGradL2Compl g 1 0 b)).toLp (fun _s : ℝ => tensorCovGradL2Compl g 1 0 b)

private theorem grad_pair_ae (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    (fun s => ⟪grad_time g T f s,const_grad g T b s⟫_ℝ) =ᵐ[vectorConnectionTimeMeasure T]
      fun s => ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ := by
  filter_upwards [grad_time_coe g T f,
    (memLp_const (tensorCovGradL2Compl g 1 0 b) :
      MemLp (fun _s : ℝ => tensorCovGradL2Compl g 1 0 b) 2
        (vectorConnectionTimeMeasure T)).coeFn_toLp] with s hf hb
  exact congrArg₂ (inner ℝ) hf hb

/-- Every native H¹ weak test has an integrable physical pairing with the produced time gradient. -/
theorem vectorConnectionEvolutionTimeH1_pairing_integrable (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    Integrable (fun s => ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ) (vectorConnectionTimeMeasure T) :=
  (MeasureTheory.L2.integrable_inner (grad_time g T f) (const_grad g T b)).congr
    (grad_pair_ae g T f b)

private theorem grad_pair_integral (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    ⟪grad_time g T f,const_grad g T b⟫_ℝ =
      ∫ s, ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ ∂vectorConnectionTimeMeasure T :=
  integral_congr_ae (grad_pair_ae g T f b)

private theorem weak_full (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    ⟪vectorConnectionEvolution g T f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ = -⟪grad_time g T f,const_grad g T b⟫_ℝ := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => ⟪vectorConnectionEvolution g T v,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪v,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ = -⟪grad_time g T v,const_grad g T b⟫_ℝ) ?_ ?_ f
  · intro v hv
    let z : (vectorWeakConnectionLaplacian g).domain := ⟨v,hv⟩
    have hq : vectorConnectionEvolutionTimeH1 g T v =ᵐ[vectorConnectionTimeMeasure T]
        curve g z := by
      rw [show v = (z : TensorL2 1 0 g) from rfl,vectorConnectionEvolutionTimeH1_domain]
      exact (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp
    rw [grad_pair_integral]
    have hi := integral_congr_ae (hq.fun_comp fun a =>
      ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ)
    simp only [Function.comp_def] at hi
    rw [hi]
    exact curve_weak_integrated g T z b
  · exact isClosed_eq
      (((vectorConnectionEvolution g T).continuous.inner continuous_const).sub
        (continuous_id.inner continuous_const))
      (((grad_time g T).continuous.inner continuous_const).neg)

/-- Arbitrary true-L² data satisfy the integrated all-H¹ weak equation on each subinterval. -/
theorem vectorConnectionEvolutionTimeH1_weak (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (t : ℝ≥0) (ht : t ≤ T) (b : TensorH1Compl g 1 0) :
    ⟪vectorConnectionEvolution g t f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ-
      ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
      -(∫ s, ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ ∂vectorConnectionTimeMeasure t) := by
  have hi := integral_congr_ae ((vectorConnectionEvolutionTimeH1_restrict g t T ht f).fun_comp
    fun a => ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ)
  simp only [Function.comp_def] at hi
  rw [hi,← grad_pair_integral]
  exact weak_full g t f b

/-- Every strongly convergent actual-domain sequence recovers the full native time-H¹ class. -/
theorem vectorConnectionEvolutionTimeH1_tendsto (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (z : ℕ → (vectorWeakConnectionLaplacian g).domain)
    (hz : Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f)) :
    Tendsto (fun n => (vectorConnectionEvolutionH1_memLp g T (z n)).toLp
      (fun s : ℝ => vectorConnectionEvolutionH1 g s.toNNReal (z n))) atTop
        (𝓝 (vectorConnectionEvolutionTimeH1 g T f)) := by
  have h := ((vectorConnectionEvolutionTimeH1 g T).continuous.tendsto f).comp hz
  simpa only [Function.comp_def,vectorConnectionEvolutionTimeH1_domain] using h

private theorem grad_error_norm_sq (g : SmoothRiemannianMetric I M) (T : ℝ≥0)
    (f : TensorL2 1 0 g) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖grad_time g T ((z : TensorL2 1 0 g)-f)‖ ^ 2 =
      ∫ s, ‖tensorCovGradL2Compl g 1 0
        (curve g z s-vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2
          ∂vectorConnectionTimeMeasure T := by
  rw [grad_time_norm_sq]
  apply integral_congr_ae
  have hsub : vectorConnectionEvolutionTimeH1 g T ((z : TensorL2 1 0 g)-f) =
      vectorConnectionEvolutionTimeH1 g T (z : TensorL2 1 0 g)-
        vectorConnectionEvolutionTimeH1 g T f := map_sub _ _ _
  rw [hsub]
  have hq : vectorConnectionEvolutionTimeH1 g T (z : TensorL2 1 0 g) =ᵐ[
      vectorConnectionTimeMeasure T] curve g z := by
    rw [vectorConnectionEvolutionTimeH1_domain]
    exact (vectorConnectionEvolutionH1_memLp g T z).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (vectorConnectionEvolutionTimeH1 g T (z : TensorL2 1 0 g))
    (vectorConnectionEvolutionTimeH1 g T f),hq] with s hs hq'
  simp only [hs,Pi.sub_apply,hq']

/-- The same whole sequence converges in the raw native H¹ norm and actual covariant energy. -/
theorem vectorConnectionEvolutionTimeH1_recovery (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (z : ℕ → (vectorWeakConnectionLaplacian g).domain)
    (hz : Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f)) :
    Tendsto (fun n => eLpNorm (fun s : ℝ => vectorConnectionEvolutionH1 g s.toNNReal (z n)-
      vectorConnectionEvolutionTimeH1 g T f s) 2 (vectorConnectionTimeMeasure T)) atTop (𝓝 0) ∧
    (∀ n, Integrable (fun s : ℝ => ‖tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionH1 g s.toNNReal (z n)-
        vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2) (vectorConnectionTimeMeasure T)) ∧
    Tendsto (fun n => ∫ s, ‖tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionH1 g s.toNNReal (z n)-
        vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2 ∂vectorConnectionTimeMeasure T)
          atTop (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => curve g (z n))
      (fun n => vectorConnectionEvolutionH1_memLp g T (z n))
      (vectorConnectionEvolutionTimeH1 g T f) (Lp.memLp _)).mp
        (by simpa only [Lp.toLp_coeFn] using vectorConnectionEvolutionTimeH1_tendsto g T f z hz)
    exact h
  · intro n
    exact ((tensorCovGradL2Compl g 1 0).comp_memLp'
      ((vectorConnectionEvolutionH1_memLp g T (z n)).sub
        (Lp.memLp (vectorConnectionEvolutionTimeH1 g T f)))).integrable_norm_pow (by norm_num)
  · have h0 : Tendsto (fun n => (z n : TensorL2 1 0 g)-f) atTop (𝓝 0) := by
      simpa only [sub_self] using hz.sub_const f
    have h := (((grad_time g T).continuous.tendsto 0).comp h0).norm.pow 2
    simp only [map_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    simpa only [Function.comp_def,grad_error_norm_sq] using h

/-- Regularized initial data internally produce a whole recovering operator-domain sequence. -/
theorem vectorConnectionEvolutionTimeH1_regularization (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ∃ z : ℕ → (vectorWeakConnectionLaplacian g).domain,
      (∀ n, (z n : TensorL2 1 0 g) =
        vectorConnectionRegularization g ((n : ℝ)+1) (by positivity) f) ∧
      Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f) ∧
      Tendsto (fun n => (vectorConnectionEvolutionH1_memLp g T (z n)).toLp
        (fun s : ℝ => vectorConnectionEvolutionH1 g s.toNNReal (z n))) atTop
          (𝓝 (vectorConnectionEvolutionTimeH1 g T f)) := by
  let z : ℕ → (vectorWeakConnectionLaplacian g).domain := fun n =>
    ⟨vectorConnectionRegularization g ((n : ℝ)+1) (by positivity) f,
      LinearPMap.mem_domain_of_mem_graph
        (vectorConnectionRegularization_graph g ((n : ℝ)+1) (by positivity) f)⟩
  have hz : Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f) :=
    vectorConnectionRegularization_tendsto g (fun n : ℕ => (n : ℝ)+1) (by intro n; positivity)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) f
  exact ⟨z,fun _ => rfl,hz,vectorConnectionEvolutionTimeH1_tendsto g T f z hz⟩

/-- Replacing the time-H¹ representative preserves realization and every subinterval energy. -/
theorem vectorConnectionEvolutionTimeH1_rep (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) (q : ℝ → TensorH1Compl g 1 0)
    (hq : q =ᵐ[vectorConnectionTimeMeasure T] vectorConnectionEvolutionTimeH1 g T f) :
    (∀ᵐ s ∂vectorConnectionTimeMeasure T, TensorH1ComplToTensorL2 g 1 0 (q s) =
      vectorConnectionEvolution g s.toNNReal f) ∧
    (∀ t : ℝ≥0, t ≤ T →
      (∫ s, ‖tensorCovGradL2Compl g 1 0 (q s)‖ ^ 2 ∂vectorConnectionTimeMeasure t) =
        ∫ s, ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionTimeH1 g T f s)‖ ^ 2
          ∂vectorConnectionTimeMeasure t) := by
  refine ⟨(hq.fun_comp (TensorH1ComplToTensorL2 g 1 0)).trans
    (vectorConnectionEvolutionTimeH1_realizes g T f),?_⟩
  intro t ht
  exact integral_congr_ae ((hq.filter_mono (ae_mono (time_le ht))).fun_comp
    fun a => ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2)

/-- Almost-everywhere realization through the actual injective inclusion uniquely determines K. -/
theorem vectorConnectionEvolutionTimeH1_unique (g : SmoothRiemannianMetric I M)
    (K : (T : ℝ≥0) → (TensorL2 1 0 g →L[ℝ] VectorConnectionTimeH1 g T))
    (hK : ∀ T f, ∀ᵐ s ∂vectorConnectionTimeMeasure T,
      TensorH1ComplToTensorL2 g 1 0 (K T f s) = vectorConnectionEvolution g s.toNNReal f) :
    K = vectorConnectionEvolutionTimeH1 g := by
  funext T
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hK T f,vectorConnectionEvolutionTimeH1_realizes g T f] with s hs ht
  exact vectorH1ToTensorL2_injective g (hs.trans ht.symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
