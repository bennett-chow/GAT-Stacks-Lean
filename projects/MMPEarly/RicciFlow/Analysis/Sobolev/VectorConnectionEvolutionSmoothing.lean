/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionEnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive-time native H¹ smoothing of the actual vector evolution

The same actual true-L² evolution has a canonical native H¹ value at every positive time.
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

private theorem bounded_symmetric (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionBoundedEvolution g r hr t f,h⟫_ℝ =
      ⟪f,vectorConnectionBoundedEvolution g r hr t h⟫_ℝ := by
  have hy : IsSelfAdjoint (vectorConnectionYosida g r hr) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (vectorConnectionYosida_symmetric g r hr)
  have hs : IsSelfAdjoint (t • (-vectorConnectionYosida g r hr)) :=
    IsSelfAdjoint.smul (show IsSelfAdjoint t from rfl) hy.neg
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs.exp) f h

/-- The actual true-L² limit evolution has the symmetric pairing of its bounded approximants. -/
theorem vectorConnectionEvolution_symmetric (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionEvolution g t f,h⟫_ℝ = ⟪f,vectorConnectionEvolution g t h⟫_ℝ := by
  let r : ℕ → ℝ := fun n => (n : ℝ)+1
  have hr : ∀ n, 0 < r n := by intro n; positivity
  have ht : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n => ⟪vectorConnectionBoundedEvolution g (r n) (hr n) t f,h⟫_ℝ)
      atTop (𝓝 ⟪vectorConnectionEvolution g t f,h⟫_ℝ) :=
    (vectorConnectionEvolution_tendsto g r hr ht f t).inner tendsto_const_nhds
  have hh : Tendsto (fun n => ⟪f,vectorConnectionBoundedEvolution g (r n) (hr n) t h⟫_ℝ)
      atTop (𝓝 ⟪f,vectorConnectionEvolution g t h⟫_ℝ) :=
    tendsto_const_nhds.inner (vectorConnectionEvolution_tendsto g r hr ht h t)
  apply tendsto_nhds_unique hf
  simpa only [bounded_symmetric] using hh

/-- Positivity is produced by symmetry and the actual half-time semigroup law. -/
theorem vectorConnectionEvolution_nonneg (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f : TensorL2 1 0 g) : 0 ≤ ⟪vectorConnectionEvolution g t f,f⟫_ℝ := by
  have he : t/2+t/2 = t := add_halves t
  rw [← he,vectorConnectionEvolution_add,ContinuousLinearMap.comp_apply,
    vectorConnectionEvolution_symmetric,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem energy_pair (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) (t : ℝ≥0) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z)‖ ^ 2 =
      ⟪vectorWeakConnectionLaplacian g z,
        vectorConnectionEvolution g (t+t) (z : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorConnectionEvolutionH1_energy,vectorConnectionEvolution_symmetric,
    vectorConnectionEvolution_add,ContinuousLinearMap.comp_apply]

private theorem pairing_antitone (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    AntitoneOn (fun s : ℝ => ⟪vectorWeakConnectionLaplacian g z,
      vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g)⟫_ℝ) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuous_const.inner ((vectorConnectionEvolution_continuous g
      (z : TensorL2 1 0 g)).comp continuous_real_toNNReal)).continuousOn
    (f' := fun s => -⟪vectorWeakConnectionLaplacian g z,
      vectorConnectionEvolution g s.toNNReal (vectorWeakConnectionLaplacian g z)⟫_ℝ)
  · intro s hs
    have hpos : 0 < s := by simpa only [interior_Ici,mem_Ioi] using hs
    have hd := vectorConnectionEvolution_hasDerivAt g s.toNNReal
      (Real.toNNReal_pos.mpr hpos) z
    rw [Real.coe_toNNReal s hpos.le] at hd
    have h := (hasDerivAt_const s (vectorWeakConnectionLaplacian g z)).inner ℝ hd
    simp only [inner_zero_left,add_zero,inner_neg_right] at h
    exact h.hasDerivWithinAt
  · intro s _
    have h := vectorConnectionEvolution_nonneg g s.toNNReal (vectorWeakConnectionLaplacian g z)
    rw [real_inner_comm] at h
    exact neg_nonpos.mpr h

/-- The physical covariant energy of each genuine operator-domain trajectory is antitone. -/
theorem vectorConnectionEvolutionH1_energy_antitone (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    Antitone (fun t : ℝ≥0 =>
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z)‖ ^ 2) := by
  intro s t hst
  dsimp only
  rw [energy_pair,energy_pair]
  have h := pairing_antitone g z (show (0 : ℝ) ≤ ((s+s : ℝ≥0) : ℝ) from (s+s).property)
    (show (0 : ℝ) ≤ ((t+t : ℝ≥0) : ℝ) from (t+t).property)
    (show ((s+s : ℝ≥0) : ℝ) ≤ ((t+t : ℝ≥0) : ℝ) from add_le_add hst hst)
  simpa only [Real.toNNReal_coe] using h

/-- Every genuine domain trajectory has the sharp time-inverse physical energy bound. -/
theorem vectorConnectionEvolutionH1_energy_le (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (ht : 0 < t) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z)‖ ^ 2 ≤
      (2*(t : ℝ))⁻¹*‖(z : TensorL2 1 0 g)‖ ^ 2 := by
  let e : ℝ → ℝ := fun s =>
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g s.toNNReal z)‖ ^ 2
  have hc : Continuous e := ((tensorCovGradL2Compl g 1 0).continuous.comp
    ((vectorConnectionEvolutionH1_continuous g z).comp continuous_real_toNNReal)).norm.pow 2
  have hi : Integrable e (vectorConnectionTimeMeasure t) := hc.integrableOn_Icc
  have hconst : Integrable (fun _s : ℝ => e (t : ℝ)) (vectorConnectionTimeMeasure t) :=
    continuous_const.integrableOn_Icc
  have hb : (∫ _s, e (t : ℝ) ∂vectorConnectionTimeMeasure t) ≤
      ∫ s, e s ∂vectorConnectionTimeMeasure t := by
    apply integral_mono_ae hconst hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [e,Real.toNNReal_coe] using vectorConnectionEvolutionH1_energy_antitone g z
      (show s.toNNReal ≤ t from Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have htime : (∫ _s, e (t : ℝ) ∂vectorConnectionTimeMeasure t) = (t : ℝ)*e (t : ℝ) := by
    simp [vectorConnectionTimeMeasure,integral_const,Measure.real,Real.volume_Icc]
  rw [htime] at hb
  have he := vectorConnectionEvolutionH1_integrated_energy g t z
  change ‖vectorConnectionEvolution g t (z : TensorL2 1 0 g)‖ ^ 2+
    2*(∫ s, e s ∂vectorConnectionTimeMeasure t) = ‖(z : TensorL2 1 0 g)‖ ^ 2 at he
  have hbt : 2*(t : ℝ)*e (t : ℝ) ≤ ‖(z : TensorL2 1 0 g)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖vectorConnectionEvolution g t (z : TensorL2 1 0 g)‖]
  have hp : (0 : ℝ) < 2*(t : ℝ) := by positivity
  have h : e (t : ℝ) ≤ ‖(z : TensorL2 1 0 g)‖ ^ 2/(2*(t : ℝ)) :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hbt)
  simpa only [e,Real.toNNReal_coe,div_eq_mul_inv,mul_comm] using h

private def domain_curve (g : SmoothRiemannianMetric I M) (t : ℝ≥0) :
    (vectorWeakConnectionLaplacian g).domain →ₗ[ℝ] TensorH1Compl g 1 0 where
  toFun z := vectorConnectionEvolutionH1 g t z
  map_add' z w := by
    apply vectorH1ToTensorL2_injective g
    rw [map_add,vectorConnectionEvolutionH1_inclusion,vectorConnectionEvolutionH1_inclusion,
      vectorConnectionEvolutionH1_inclusion]
    exact map_add (vectorConnectionEvolution g t) (z : TensorL2 1 0 g) (w : TensorL2 1 0 g)
  map_smul' c z := by
    apply vectorH1ToTensorL2_injective g
    rw [map_smul,vectorConnectionEvolutionH1_inclusion,vectorConnectionEvolutionH1_inclusion]
    exact map_smul (vectorConnectionEvolution g t) c (z : TensorL2 1 0 g)

private theorem domain_curve_sq_le (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (ht : 0 < t) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖domain_curve g t z‖ ^ 2 ≤ (1+(2*(t : ℝ))⁻¹)*‖(z : TensorL2 1 0 g)‖ ^ 2 := by
  change ‖vectorConnectionEvolutionH1 g t z‖ ^ 2 ≤ _
  rw [vectorH1_norm_sq_eq_mass_add_covGrad,vectorConnectionEvolutionH1_inclusion]
  have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (vectorConnectionEvolution_contract g t (z : TensorL2 1 0 g))
  have he := vectorConnectionEvolutionH1_energy_le g t ht z
  nlinarith

private theorem domain_curve_bound (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (ht : 0 < t) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖domain_curve g t z‖ ≤ Real.sqrt (1+(2*(t : ℝ))⁻¹)*‖(z : TensorL2 1 0 g)‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact domain_curve_sq_le g t ht z

/-- The actual evolution's canonical native H¹ value at a strictly positive time. -/
def vectorConnectionEvolutionSmoothing (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) : TensorL2 1 0 g →L[ℝ] TensorH1Compl g 1 0 :=
  (domain_curve g t.val).extendOfNorm (vectorWeakConnectionLaplacian g).domain.subtype

/-- Positive-time smoothing agrees with the original H¹ trajectory on the actual operator domain. -/
theorem vectorConnectionEvolutionSmoothing_domain (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionEvolutionSmoothing g t (z : TensorL2 1 0 g) =
      vectorConnectionEvolutionH1 g t.val z :=
  LinearMap.extendOfNorm_eq (dense_vectorWeakConnectionLaplacian_domain g).denseRange_val
    ⟨Real.sqrt (1+(2*(t.val : ℝ))⁻¹),domain_curve_bound g t.val t.property⟩ z

/-- The positive-time native H¹ map has the explicit time-inverse operator bound. -/
theorem vectorConnectionEvolutionSmoothing_norm_le (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) :
    ‖vectorConnectionEvolutionSmoothing g t‖ ≤ Real.sqrt (1+(2*(t.val : ℝ))⁻¹) :=
  LinearMap.opNorm_extendOfNorm_le (dense_vectorWeakConnectionLaplacian_domain g).denseRange_val
    (Real.sqrt_nonneg _) (domain_curve_bound g t.val t.property)

/-- The produced native H¹ element is exactly the original true-L² evolution under inclusion. -/
theorem vectorConnectionEvolutionSmoothing_inclusion (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    TensorH1ComplToTensorL2 g 1 0 (vectorConnectionEvolutionSmoothing g t f) =
      vectorConnectionEvolution g t.val f := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => TensorH1ComplToTensorL2 g 1 0 (vectorConnectionEvolutionSmoothing g t v) =
      vectorConnectionEvolution g t.val v) ?_ ?_ f
  · intro v hv
    rw [show v = (⟨v,hv⟩ : (vectorWeakConnectionLaplacian g).domain).val from rfl,
      vectorConnectionEvolutionSmoothing_domain,vectorConnectionEvolutionH1_inclusion]
  · exact isClosed_eq ((TensorH1ComplToTensorL2 g 1 0).continuous.comp
      (vectorConnectionEvolutionSmoothing g t).continuous)
      (vectorConnectionEvolution g t.val).continuous

/-- Every true-L² datum has physical covariant energy at most its mass divided by twice time. -/
theorem vectorConnectionEvolutionSmoothing_energy_le (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f)‖ ^ 2 ≤
      (2*(t.val : ℝ))⁻¹*‖f‖ ^ 2 := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => ‖tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionSmoothing g t v)‖ ^ 2 ≤ (2*(t.val : ℝ))⁻¹*‖v‖ ^ 2) ?_ ?_ f
  · intro v hv
    rw [show v = (⟨v,hv⟩ : (vectorWeakConnectionLaplacian g).domain).val from rfl,
      vectorConnectionEvolutionSmoothing_domain]
    exact vectorConnectionEvolutionH1_energy_le g t.val t.property _
  · exact isClosed_le (((tensorCovGradL2Compl g 1 0).continuous.comp
      (vectorConnectionEvolutionSmoothing g t).continuous).norm.pow 2)
      ((continuous_norm.pow 2).const_mul _)

/-- The positive-time H¹ norm splits into the same actual mass and covariant energy. -/
theorem vectorConnectionEvolutionSmoothing_norm (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    ‖vectorConnectionEvolutionSmoothing g t f‖ ^ 2 = ‖vectorConnectionEvolution g t.val f‖ ^ 2+
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f)‖ ^ 2 := by
  rw [vectorH1_norm_sq_eq_mass_add_covGrad,vectorConnectionEvolutionSmoothing_inclusion]

/-- The actual arbitrary-data native H¹ norm satisfies the safe mass-plus-energy bound. -/
theorem vectorConnectionEvolutionSmoothing_sq_le (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    ‖vectorConnectionEvolutionSmoothing g t f‖ ^ 2 ≤ (1+(2*(t.val : ℝ))⁻¹)*‖f‖ ^ 2 := by
  rw [vectorConnectionEvolutionSmoothing_norm]
  have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (vectorConnectionEvolution_contract g t.val f)
  have he := vectorConnectionEvolutionSmoothing_energy_le g t f
  nlinarith

/-- The native positive-time values satisfy the original same-family semigroup law. -/
theorem vectorConnectionEvolutionSmoothing_add (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (s : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionSmoothing g
      ⟨t.val+s,lt_of_lt_of_le t.property
        (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from bot_le))⟩ f =
      vectorConnectionEvolutionSmoothing g t (vectorConnectionEvolution g s f) := by
  apply vectorH1ToTensorL2_injective g
  rw [vectorConnectionEvolutionSmoothing_inclusion,vectorConnectionEvolutionSmoothing_inclusion,
    vectorConnectionEvolution_add,ContinuousLinearMap.comp_apply]

/-- At fixed positive time every whole genuine domain approximation recovers the H¹ value. -/
theorem vectorConnectionEvolutionSmoothing_tendsto (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g)
    (z : ℕ → (vectorWeakConnectionLaplacian g).domain)
    (hz : Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f)) :
    Tendsto (fun n => vectorConnectionEvolutionH1 g t.val (z n)) atTop
      (𝓝 (vectorConnectionEvolutionSmoothing g t f)) ∧
    Tendsto (fun n => tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t.val (z n)))
      atTop (𝓝 (tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f))) := by
  have h := ((vectorConnectionEvolutionSmoothing g t).continuous.tendsto f).comp hz
  simp only [Function.comp_def,vectorConnectionEvolutionSmoothing_domain] at h
  exact ⟨h,(tensorCovGradL2Compl g 1 0).continuous.continuousAt.tendsto.comp h⟩

/-- The physical energy of every arbitrary-data positive-time trajectory is antitone. -/
theorem vectorConnectionEvolutionSmoothing_energy_antitone (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) : Antitone (fun t : {t : ℝ≥0 // 0 < t} =>
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f)‖ ^ 2) := by
  intro s t hst
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t v)‖ ^ 2 ≤
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g s v)‖ ^ 2) ?_ ?_ f
  · intro v hv
    rw [show v = (⟨v,hv⟩ : (vectorWeakConnectionLaplacian g).domain).val from rfl,
      vectorConnectionEvolutionSmoothing_domain,vectorConnectionEvolutionSmoothing_domain]
    exact vectorConnectionEvolutionH1_energy_antitone g _ hst
  · exact isClosed_le (((tensorCovGradL2Compl g 1 0).continuous.comp
      (vectorConnectionEvolutionSmoothing g t).continuous).norm.pow 2)
      (((tensorCovGradL2Compl g 1 0).continuous.comp
        (vectorConnectionEvolutionSmoothing g s).continuous).norm.pow 2)

/-- Strong H¹ continuity holds throughout the positive-time domain. -/
theorem vectorConnectionEvolutionSmoothing_continuous (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) :
    Continuous (fun t : {t : ℝ≥0 // 0 < t} => vectorConnectionEvolutionSmoothing g t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let r : {t : ℝ≥0 // 0 < t} := ⟨t.val/2,half_pos t.property⟩
  have hrt : r.val < t.val := half_lt_self t.property
  have hc : Continuous (fun u : {t : ℝ≥0 // 0 < t} =>
      vectorConnectionEvolutionSmoothing g r (vectorConnectionEvolution g (u.val-r.val) f)) :=
    (vectorConnectionEvolutionSmoothing g r).continuous.comp
      ((vectorConnectionEvolution_continuous g f).comp
        (continuous_subtype_val.sub continuous_const))
  have he : ∀ u : {t : ℝ≥0 // 0 < t}, r.val ≤ u.val →
      vectorConnectionEvolutionSmoothing g u f =
        vectorConnectionEvolutionSmoothing g r (vectorConnectionEvolution g (u.val-r.val) f) := by
    intro u hu
    have ha : r.val+(u.val-r.val) = u.val := add_tsub_cancel_of_le hu
    have h := vectorConnectionEvolutionSmoothing_add g r (u.val-r.val) f
    simpa only [ha] using h
  apply ContinuousAt.congr hc.continuousAt
  filter_upwards [(continuous_subtype_val.tendsto t).eventually (Ioi_mem_nhds hrt)] with u hu
  exact (he u hu.le).symm

/-- Inclusion in the original evolution uniquely determines the positive-time native H¹ family. -/
theorem vectorConnectionEvolutionSmoothing_unique (g : SmoothRiemannianMetric I M)
    (S : {t : ℝ≥0 // 0 < t} → (TensorL2 1 0 g →L[ℝ] TensorH1Compl g 1 0))
    (hS : ∀ t f, TensorH1ComplToTensorL2 g 1 0 (S t f) = vectorConnectionEvolution g t.val f) :
    S = vectorConnectionEvolutionSmoothing g := by
  funext t
  apply ContinuousLinearMap.ext
  intro f
  exact vectorH1ToTensorL2_injective g
    ((hS t f).trans (vectorConnectionEvolutionSmoothing_inclusion g t f).symm)

/-- The actual positive-time native H¹ curve, assigned zero only at nonpositive real times. -/
def vectorConnectionEvolutionSmoothingCurve (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) (s : ℝ) : TensorH1Compl g 1 0 :=
  if hs : 0 < s then vectorConnectionEvolutionSmoothing g
    ⟨s.toNNReal,Real.toNNReal_pos.mpr hs⟩ f else 0

/-- The every-positive-time curve is the same finite-time native H¹ class almost everywhere. -/
theorem vectorConnectionEvolutionSmoothingCurve_ae (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionSmoothingCurve g f =ᵐ[vectorConnectionTimeMeasure T]
      vectorConnectionEvolutionTimeH1 g T f := by
  have hn : ∀ᵐ s ∂vectorConnectionTimeMeasure T, s ≠ (0 : ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn,
    vectorConnectionEvolutionTimeH1_realizes g T f] with s hs hn' hk
  have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hn')
  dsimp only [vectorConnectionEvolutionSmoothingCurve]
  rw [dite_eq_left hp]
  apply vectorH1ToTensorL2_injective g
  rw [vectorConnectionEvolutionSmoothing_inclusion]
  exact hk.symm

/-- The actual positive-time curve belongs to the original native time-L² space. -/
theorem vectorConnectionEvolutionSmoothingCurve_memLp (g : SmoothRiemannianMetric I M)
    (T : ℝ≥0) (f : TensorL2 1 0 g) :
    MemLp (vectorConnectionEvolutionSmoothingCurve g f) 2 (vectorConnectionTimeMeasure T) :=
  (Lp.memLp (vectorConnectionEvolutionTimeH1 g T f)).ae_eq
    (vectorConnectionEvolutionSmoothingCurve_ae g T f).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
