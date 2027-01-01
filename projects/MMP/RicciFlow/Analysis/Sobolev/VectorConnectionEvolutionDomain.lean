/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionSmoothing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive-time connection-Laplacian domain of the actual vector evolution

The half-time covariant gradient produces a bounded positive operator. Its closed-graph
identification gives the actual weak connection-Laplacian and strong derivative at positive times.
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

/-- The actual completed covariant gradient at half of a strictly positive time. -/
def vectorConnectionEvolutionHalfGradient (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) : TensorL2 1 0 g →L[ℝ] TensorL2 1 1 g :=
  (tensorCovGradL2Compl g 1 0).comp
    (vectorConnectionEvolutionSmoothing g ⟨t.val/2,half_pos t.property⟩)

/-- The bounded positive-time operator constructed from the actual half-time gradient. -/
def vectorConnectionEvolutionLaplacian (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  (vectorConnectionEvolutionHalfGradient g t).adjoint.comp
    (vectorConnectionEvolutionHalfGradient g t)

/-- The bounded operator has exactly the physical half-time gradient pairing. -/
theorem vectorConnectionEvolutionLaplacian_inner (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionEvolutionLaplacian g t f,h⟫_ℝ =
      ⟪vectorConnectionEvolutionHalfGradient g t f,
        vectorConnectionEvolutionHalfGradient g t h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (vectorConnectionEvolutionHalfGradient g t) h
    (vectorConnectionEvolutionHalfGradient g t f)

/-- Symmetry belongs to the produced bounded operator. -/
theorem vectorConnectionEvolutionLaplacian_symmetric (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionEvolutionLaplacian g t f,h⟫_ℝ =
      ⟪f,vectorConnectionEvolutionLaplacian g t h⟫_ℝ := by
  rw [vectorConnectionEvolutionLaplacian_inner]
  rw [real_inner_comm (vectorConnectionEvolutionLaplacian g t h) f,
    vectorConnectionEvolutionLaplacian_inner,real_inner_comm]

/-- The same bounded operator is nonnegative. -/
theorem vectorConnectionEvolutionLaplacian_nonneg (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    0 ≤ ⟪vectorConnectionEvolutionLaplacian g t f,f⟫_ℝ := by
  rw [vectorConnectionEvolutionLaplacian_inner,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem half_gradient_bound (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) :
    ‖vectorConnectionEvolutionHalfGradient g t‖ ≤ Real.sqrt (t.val : ℝ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he := vectorConnectionEvolutionSmoothing_energy_le g
    ⟨t.val/2,half_pos t.property⟩ f
  simpa only [vectorConnectionEvolutionHalfGradient,ContinuousLinearMap.comp_apply,
    NNReal.coe_div,NNReal.coe_ofNat,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using he

/-- The positive-time operator norm has the exact inverse-time bound. -/
theorem vectorConnectionEvolutionLaplacian_norm_le (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) :
    ‖vectorConnectionEvolutionLaplacian g t‖ ≤ (t.val : ℝ)⁻¹ := by
  rw [vectorConnectionEvolutionLaplacian,ContinuousLinearMap.norm_adjoint_comp_self]
  have h := half_gradient_bound g t
  have hs := Real.sq_sqrt (show 0 ≤ (t.val : ℝ)⁻¹ by positivity)
  nlinarith [norm_nonneg (vectorConnectionEvolutionHalfGradient g t),Real.sqrt_nonneg (t.val : ℝ)⁻¹]

/-- Every actual true-L² datum satisfies the same inverse-time bound. -/
theorem vectorConnectionEvolutionLaplacian_apply_le (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    ‖vectorConnectionEvolutionLaplacian g t f‖ ≤ (t.val : ℝ)⁻¹*‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (vectorConnectionEvolutionLaplacian_norm_le g t) (norm_nonneg _))

/-- On the genuine operator domain the bounded construction is the evolved actual operator value. -/
theorem vectorConnectionEvolutionLaplacian_domain (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionEvolutionLaplacian g t (z : TensorL2 1 0 g) =
      vectorConnectionEvolution g t.val (vectorWeakConnectionLaplacian g z) := by
  apply ext_inner_right ℝ
  intro h
  rw [vectorConnectionEvolutionLaplacian_inner]
  change ⟪tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionSmoothing g ⟨t.val/2,half_pos t.property⟩ z),
    tensorCovGradL2Compl g 1 0
      (vectorConnectionEvolutionSmoothing g ⟨t.val/2,half_pos t.property⟩ h)⟫_ℝ = _
  rw [vectorConnectionEvolutionSmoothing_domain,vectorConnectionEvolutionH1_weak,
    vectorConnectionEvolutionSmoothing_inclusion,← vectorConnectionEvolution_symmetric,
    ← ContinuousLinearMap.comp_apply,← vectorConnectionEvolution_add,add_halves]

/-- Closedness of the actual weak operator graph upgrades smoothing to its genuine domain. -/
theorem vectorConnectionEvolution_graph_pos (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    (vectorConnectionEvolution g t.val f,vectorConnectionEvolutionLaplacian g t f) ∈
      (vectorWeakConnectionLaplacian g).graph := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => (vectorConnectionEvolution g t.val v,
      vectorConnectionEvolutionLaplacian g t v) ∈ (vectorWeakConnectionLaplacian g).graph) ?_ ?_ f
  · intro v hv
    have hz := vectorConnectionEvolution_graph g t.val ⟨v,hv⟩
    simpa only [← vectorConnectionEvolutionLaplacian_domain] using hz
  · exact (isClosed_vectorWeakConnectionLaplacian_graph g).preimage
      ((vectorConnectionEvolution g t.val).continuous.prodMk
        (vectorConnectionEvolutionLaplacian g t).continuous)

/-- The produced actual operator-domain value of every positive-time trajectory. -/
def vectorConnectionEvolutionDomain (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    (vectorWeakConnectionLaplacian g).domain :=
  ⟨vectorConnectionEvolution g t.val f,
    LinearPMap.mem_domain_of_mem_graph (vectorConnectionEvolution_graph_pos g t f)⟩

/-- The produced domain element is literally the original true-L² evolution. -/
theorem vectorConnectionEvolutionDomain_val (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    (vectorConnectionEvolutionDomain g t f : TensorL2 1 0 g) =
      vectorConnectionEvolution g t.val f := rfl

/-- Its actual weak connection-Laplacian equals the same bounded positive-time operator. -/
theorem vectorConnectionEvolutionDomain_image (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    vectorWeakConnectionLaplacian g (vectorConnectionEvolutionDomain g t f) =
      vectorConnectionEvolutionLaplacian g t f :=
  ((LinearPMap.image_iff (vectorConnectionEvolutionDomain g t f).property).mpr
    (vectorConnectionEvolution_graph_pos g t f)).symm

/-- The original time-zero domain lift recovers the same positive-time native H¹ smoothing. -/
theorem vectorConnectionEvolutionDomain_H1 (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionH1 g 0 (vectorConnectionEvolutionDomain g t f) =
      vectorConnectionEvolutionSmoothing g t f := by
  apply vectorH1ToTensorL2_injective g
  rw [vectorConnectionEvolutionH1_inclusion,vectorConnectionEvolution_zero,
    ContinuousLinearMap.id_apply,vectorConnectionEvolutionDomain_val,
    vectorConnectionEvolutionSmoothing_inclusion]

/-- Every native H¹ test sees the actual positive-time weak equation. -/
theorem vectorConnectionEvolutionSmoothing_weak (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ =
      ⟪vectorConnectionEvolutionLaplacian g t f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := by
  simpa only [vectorConnectionEvolutionDomain_H1,vectorConnectionEvolution_zero,
    ContinuousLinearMap.id_apply,vectorConnectionEvolutionDomain_image] using
    vectorConnectionEvolutionH1_weak g 0 (vectorConnectionEvolutionDomain g t f) b

/-- The physical covariant energy is the exact same bounded-operator pairing. -/
theorem vectorConnectionEvolutionSmoothing_energy (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionSmoothing g t f)‖ ^ 2 =
      ⟪vectorConnectionEvolutionLaplacian g t f,vectorConnectionEvolution g t.val f⟫_ℝ := by
  simpa only [real_inner_self_eq_norm_sq,vectorConnectionEvolutionSmoothing_inclusion] using
    vectorConnectionEvolutionSmoothing_weak g t f (vectorConnectionEvolutionSmoothing g t f)

/-- Evolving the produced operator value agrees with increasing the positive time. -/
theorem vectorConnectionEvolutionLaplacian_evolve (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (s : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionLaplacian g
      ⟨t.val+s,lt_of_lt_of_le t.property
        (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from bot_le))⟩ f =
      vectorConnectionEvolution g s (vectorConnectionEvolutionLaplacian g t f) := by
  refine (dense_vectorWeakConnectionLaplacian_domain g).induction
    (P := fun v => vectorConnectionEvolutionLaplacian g
      ⟨t.val+s,lt_of_lt_of_le t.property
        (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from bot_le))⟩ v =
      vectorConnectionEvolution g s (vectorConnectionEvolutionLaplacian g t v)) ?_ ?_ f
  · intro v hv
    rw [show v = (⟨v,hv⟩ : (vectorWeakConnectionLaplacian g).domain).val from rfl,
      vectorConnectionEvolutionLaplacian_domain,vectorConnectionEvolutionLaplacian_domain]
    change vectorConnectionEvolution g (t.val+s) _ = _
    rw [add_comm t.val,vectorConnectionEvolution_add,ContinuousLinearMap.comp_apply]
  · exact isClosed_eq (vectorConnectionEvolutionLaplacian g _).continuous
      ((vectorConnectionEvolution g s).continuous.comp
        (vectorConnectionEvolutionLaplacian g t).continuous)

/-- The same positive-time operator family commutes with advancing the original datum. -/
theorem vectorConnectionEvolutionLaplacian_add (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (s : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionLaplacian g
      ⟨t.val+s,lt_of_lt_of_le t.property
        (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from bot_le))⟩ f =
      vectorConnectionEvolutionLaplacian g t (vectorConnectionEvolution g s f) := by
  apply ext_inner_right ℝ
  intro h
  rw [vectorConnectionEvolutionLaplacian_symmetric,vectorConnectionEvolutionLaplacian_evolve,
    ← vectorConnectionEvolution_symmetric,← vectorConnectionEvolutionLaplacian_symmetric]

/-- The produced operator values are strongly continuous at every strictly positive time. -/
theorem vectorConnectionEvolutionLaplacian_continuous (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) :
    Continuous (fun t : {t : ℝ≥0 // 0 < t} => vectorConnectionEvolutionLaplacian g t f) := by
  rw [continuous_iff_continuousAt]
  intro t
  let r : {t : ℝ≥0 // 0 < t} := ⟨t.val/2,half_pos t.property⟩
  have hrt : r.val < t.val := half_lt_self t.property
  have hc : Continuous (fun u : {t : ℝ≥0 // 0 < t} =>
      vectorConnectionEvolutionLaplacian g r (vectorConnectionEvolution g (u.val-r.val) f)) :=
    (vectorConnectionEvolutionLaplacian g r).continuous.comp
      ((vectorConnectionEvolution_continuous g f).comp
        (continuous_subtype_val.sub continuous_const))
  have he : ∀ u : {t : ℝ≥0 // 0 < t}, r.val ≤ u.val →
      vectorConnectionEvolutionLaplacian g u f =
        vectorConnectionEvolutionLaplacian g r (vectorConnectionEvolution g (u.val-r.val) f) := by
    intro u hu
    have hadd : r.val+(u.val-r.val) = u.val := add_tsub_cancel_of_le hu
    simpa only [hadd] using vectorConnectionEvolutionLaplacian_add g r (u.val-r.val) f
  apply ContinuousAt.congr hc.continuousAt
  filter_upwards [(continuous_subtype_val.tendsto t).eventually (Ioi_mem_nhds hrt)] with u hu
  exact (he u hu.le).symm

/-- Every positive-time trajectory has the actual operator as its strong negative derivative. -/
theorem vectorConnectionEvolution_hasDerivAt_pos (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g) :
    HasDerivAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal f)
      (-vectorConnectionEvolutionLaplacian g t f) (t.val : ℝ) := by
  let r : {t : ℝ≥0 // 0 < t} := ⟨t.val/2,half_pos t.property⟩
  let z := vectorConnectionEvolutionDomain g r f
  have hrr : r.val+r.val = t.val := add_halves t.val
  have hsub : (t.val : ℝ)-(r.val : ℝ) = (r.val : ℝ) := by
    have h := congrArg (fun s : ℝ≥0 => (s : ℝ)) hrr
    simp only [NNReal.coe_add] at h
    linarith
  have hd := vectorConnectionEvolution_hasDerivAt g r.val r.property z
  rw [← hsub] at hd
  have hc := hd.comp_sub_const (t.val : ℝ) (r.val : ℝ)
  have hb := vectorConnectionEvolutionLaplacian_evolve g r r.val f
  simp only [hrr] at hb
  change HasDerivAt (fun s : ℝ => vectorConnectionEvolution g
    (s-(r.val : ℝ)).toNNReal (z : TensorL2 1 0 g))
    (-vectorConnectionEvolution g r.val
      (vectorWeakConnectionLaplacian g (vectorConnectionEvolutionDomain g r f))) (t.val : ℝ) at hc
  rw [vectorConnectionEvolutionDomain_image] at hc
  rw [← hb] at hc
  apply hc.congr_of_eventuallyEq
  have hrt : (r.val : ℝ) < (t.val : ℝ) := half_lt_self t.property
  filter_upwards [Ioi_mem_nhds hrt] with s hs
  change vectorConnectionEvolution g s.toNNReal f =
    vectorConnectionEvolution g (s-(r.val : ℝ)).toNNReal (vectorConnectionEvolution g r.val f)
  rw [← ContinuousLinearMap.comp_apply,← vectorConnectionEvolution_add]
  congr 2
  apply NNReal.eq
  simp only [NNReal.coe_add,Real.coe_toNNReal (s-(r.val : ℝ)) (sub_nonneg.mpr hs.le),
    Real.coe_toNNReal s (r.val.property.trans hs.le)]
  ring

/-- Every genuine domain approximation yields the full positive-time operator graph limit. -/
theorem vectorConnectionEvolution_graph_tendsto (g : SmoothRiemannianMetric I M)
    (t : {t : ℝ≥0 // 0 < t}) (f : TensorL2 1 0 g)
    (z : ℕ → (vectorWeakConnectionLaplacian g).domain)
    (hz : Tendsto (fun n => (z n : TensorL2 1 0 g)) atTop (𝓝 f)) :
    Tendsto (fun n => (vectorConnectionEvolution g t.val (z n : TensorL2 1 0 g),
      vectorConnectionEvolution g t.val (vectorWeakConnectionLaplacian g (z n)))) atTop
      (𝓝 (vectorConnectionEvolution g t.val f,vectorConnectionEvolutionLaplacian g t f)) := by
  have h := (((vectorConnectionEvolution g t.val).continuous.tendsto f).comp hz).prodMk_nhds
    (((vectorConnectionEvolutionLaplacian g t).continuous.tendsto f).comp hz)
  simpa only [Function.comp_def,vectorConnectionEvolutionLaplacian_domain] using h

/-- The true-L² value uniquely fixes the entire produced operator-domain family. -/
theorem vectorConnectionEvolutionDomain_unique (g : SmoothRiemannianMetric I M)
    (Z : {t : ℝ≥0 // 0 < t} → TensorL2 1 0 g → (vectorWeakConnectionLaplacian g).domain)
    (hZ : ∀ t f, (Z t f : TensorL2 1 0 g) = vectorConnectionEvolution g t.val f) :
    Z = vectorConnectionEvolutionDomain g := by
  funext t f
  exact Subtype.ext (hZ t f)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
