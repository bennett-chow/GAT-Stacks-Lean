/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionDomain
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Native evolution Laplace resolvent and exact right-generator domain

The actual Bochner Laplace transform is the same variational resolvent. The strong right
infinitesimal generator has exactly the native weak connection-Laplacian graph with negative sign.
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

/-- The actual original true-L² trajectory with its real exponential weight. -/
def vectorConnectionEvolutionWeighted (g : SmoothRiemannianMetric I M)
    (r : ℝ) (f : TensorL2 1 0 g) (s : ℝ) : TensorL2 1 0 g :=
  Real.exp (-r*s) • vectorConnectionEvolution g s.toNNReal f

/-- The genuine finite-time Bochner Laplace integral of the original evolution. -/
def vectorConnectionEvolutionTruncatedLaplace (g : SmoothRiemannianMetric I M)
    (r : ℝ) (T : ℝ≥0) (f : TensorL2 1 0 g) : TensorL2 1 0 g :=
  ∫ s in (0 : ℝ)..(T : ℝ), vectorConnectionEvolutionWeighted g r f s

/-- The positive-half-line Bochner Laplace integral of the same evolution. -/
def vectorConnectionEvolutionLaplace (g : SmoothRiemannianMetric I M)
    (r : ℝ) (f : TensorL2 1 0 g) : TensorL2 1 0 g :=
  ∫ s in Ioi (0 : ℝ), vectorConnectionEvolutionWeighted g r f s

private theorem weighted_continuous (g : SmoothRiemannianMetric I M)
    (r : ℝ) (f : TensorL2 1 0 g) : Continuous (vectorConnectionEvolutionWeighted g r f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((vectorConnectionEvolution_continuous g f).comp continuous_real_toNNReal)

private theorem weighted_bound (g : SmoothRiemannianMetric I M)
    (r : ℝ) (f : TensorL2 1 0 g) (s : ℝ) :
    ‖vectorConnectionEvolutionWeighted g r f s‖ ≤ Real.exp (-r*s)*‖f‖ := by
  rw [vectorConnectionEvolutionWeighted,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (vectorConnectionEvolution_contract g s.toNNReal f)
    (Real.exp_pos _).le

/-- The actual exponentially weighted trajectory is Bochner integrable on the positive half-line. -/
theorem vectorConnectionEvolutionWeighted_integrable (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    IntegrableOn (vectorConnectionEvolutionWeighted g r f) (Ioi (0 : ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const ‖f‖).mono'
    (weighted_continuous g r f).aestronglyMeasurable
  exact Eventually.of_forall (weighted_bound g r f)

/-- The integral of the actual trajectory norm has the sharp inverse-shift bound. -/
theorem vectorConnectionEvolutionWeighted_norm_integral_le (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    (∫ s in Ioi (0 : ℝ), ‖vectorConnectionEvolutionWeighted g r f s‖) ≤ r⁻¹*‖f‖ := by
  have h := integral_mono_ae (vectorConnectionEvolutionWeighted_integrable g r hr f).norm
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const ‖f‖)
    (Eventually.of_forall (weighted_bound g r f))
  simpa only [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hr),mul_zero,
    Real.exp_zero,neg_div_neg_eq,one_div] using h

private def resolvent_domain (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) : (vectorWeakConnectionLaplacian g).domain :=
  ⟨vectorConnectionResolvent g r hr f,
    LinearPMap.mem_domain_of_mem_graph (vectorConnectionResolvent_graph g r hr f)⟩

private theorem resolvent_domain_image (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    vectorWeakConnectionLaplacian g (resolvent_domain g r hr f) =
      f-r • vectorConnectionResolvent g r hr f :=
  ((LinearPMap.image_iff (resolvent_domain g r hr f).property).mpr
    (vectorConnectionResolvent_graph g r hr f)).symm

private theorem weighted_resolvent_deriv (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (vectorConnectionEvolutionWeighted g r (vectorConnectionResolvent g r hr f))
      (-vectorConnectionEvolutionWeighted g r f s) s := by
  have hd := vectorConnectionEvolution_hasDerivAt g s.toNNReal
    (Real.toNNReal_pos.mpr hs) (resolvent_domain g r hr f)
  rw [Real.coe_toNNReal s hs.le,resolvent_domain_image] at hd
  have he := ((hasDerivAt_id s).const_mul (-r)).exp
  apply (he.smul hd).congr_deriv
  change Real.exp (-r*s) • (-vectorConnectionEvolution g s.toNNReal
    (f-r • vectorConnectionResolvent g r hr f))+
    (Real.exp (-r*s)*(-r*1)) • vectorConnectionEvolution g s.toNNReal
      (vectorConnectionResolvent g r hr f) =
    -(Real.exp (-r*s) • vectorConnectionEvolution g s.toNNReal f)
  rw [map_sub,map_smul]
  module

/-- The finite-time integral and actual resolvent tail add up to the same native resolvent. -/
theorem vectorConnectionEvolutionTruncatedLaplace_identity (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionTruncatedLaplace g r T f+
      Real.exp (-r*(T : ℝ)) • vectorConnectionEvolution g T (vectorConnectionResolvent g r hr f) =
        vectorConnectionResolvent g r hr f := by
  have h : (∫ s in (0 : ℝ)..(T : ℝ), -vectorConnectionEvolutionWeighted g r f s) =
      vectorConnectionEvolutionWeighted g r (vectorConnectionResolvent g r hr f) (T : ℝ)-
        vectorConnectionEvolutionWeighted g r (vectorConnectionResolvent g r hr f) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (show (0 : ℝ) ≤ (T : ℝ) from T.property)
      (weighted_continuous g r (vectorConnectionResolvent g r hr f)).continuousOn
      (fun s hs => weighted_resolvent_deriv g r hr f s hs.1)
      ((weighted_continuous g r f).neg.intervalIntegrable 0 (T : ℝ))
  rw [intervalIntegral.integral_neg] at h
  change -vectorConnectionEvolutionTruncatedLaplace g r T f = _ at h
  simp only [vectorConnectionEvolutionWeighted,Real.toNNReal_zero,mul_zero,
    Real.exp_zero,vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply,one_smul] at h
  rw [Real.toNNReal_coe] at h
  have he := congrArg Neg.neg h
  simp only [neg_neg] at he
  rw [he]
  abel

/-- The genuine finite Laplace integral has the quantitative exponential resolvent tail. -/
theorem vectorConnectionEvolutionTruncatedLaplace_tail (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (f : TensorL2 1 0 g) :
    ‖vectorConnectionResolvent g r hr f-vectorConnectionEvolutionTruncatedLaplace g r T f‖ ≤
      Real.exp (-r*(T : ℝ))*r⁻¹*‖f‖ := by
  have h := vectorConnectionEvolutionTruncatedLaplace_identity g r hr T f
  have he : vectorConnectionResolvent g r hr f-vectorConnectionEvolutionTruncatedLaplace g r T f =
      Real.exp (-r*(T : ℝ)) • vectorConnectionEvolution g T
        (vectorConnectionResolvent g r hr f) := by
      calc
        _ = (vectorConnectionEvolutionTruncatedLaplace g r T f+
          Real.exp (-r*(T : ℝ)) • vectorConnectionEvolution g T
            (vectorConnectionResolvent g r hr f))-
              vectorConnectionEvolutionTruncatedLaplace g r T f :=
          congrArg (fun x => x-vectorConnectionEvolutionTruncatedLaplace g r T f) h.symm
        _ = _ := by abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hc := (vectorConnectionEvolution_contract g T (vectorConnectionResolvent g r hr f)).trans
    (vectorConnectionResolvent_bounds g r hr f).1
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc (Real.exp_pos (-r*(T : ℝ))).le

private theorem weighted_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    Tendsto (vectorConnectionEvolutionWeighted g r f) atTop (𝓝 0) := by
  have he : Tendsto (fun s : ℝ => Real.exp (-r*s)*‖f‖) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def,id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))).mul_const ‖f‖
  exact squeeze_zero_norm (fun s => weighted_bound g r f s) he

/-- The actual Bochner Laplace transform is exactly the same native variational resolvent. -/
theorem vectorConnectionEvolutionLaplace_eq (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    vectorConnectionEvolutionLaplace g r f = vectorConnectionResolvent g r hr f := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (weighted_continuous g r (vectorConnectionResolvent g r hr f)).continuousAt.continuousWithinAt
    (fun s hs => weighted_resolvent_deriv g r hr f s hs)
    (vectorConnectionEvolutionWeighted_integrable g r hr f).neg
    (weighted_tendsto g r hr (vectorConnectionResolvent g r hr f))
  rw [integral_neg] at h
  change -vectorConnectionEvolutionLaplace g r f = _ at h
  simp only [vectorConnectionEvolutionWeighted,Real.toNNReal_zero,mul_zero,Real.exp_zero,
    vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply,one_smul,zero_sub] at h
  exact neg_injective h

/-- The actual Laplace integral lies in the original operator graph with the shifted value. -/
theorem vectorConnectionEvolutionLaplace_graph (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    (vectorConnectionEvolutionLaplace g r f,f-r • vectorConnectionEvolutionLaplace g r f) ∈
      (vectorWeakConnectionLaplacian g).graph := by
  rw [vectorConnectionEvolutionLaplace_eq g r hr]
  exact vectorConnectionResolvent_graph g r hr f

/-- The same genuine native H¹ resolvent realizes the Laplace integral and its weak equation. -/
theorem vectorConnectionEvolutionLaplace_weak (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    TensorH1ComplToTensorL2 g 1 0 (vectorConnectionResolventH1 g r hr f) =
      vectorConnectionEvolutionLaplace g r f ∧
    ∀ b : TensorH1Compl g 1 0,
      r*⟪vectorConnectionEvolutionLaplace g r f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ+
        ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f),
          tensorCovGradL2Compl g 1 0 b⟫_ℝ = ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := by
  rw [vectorConnectionEvolutionLaplace_eq g r hr]
  exact ⟨rfl,vectorConnectionResolventH1_weak g r hr f⟩

/-- Laplace integration inverts the actual positive shift on every genuine operator-domain input. -/
theorem vectorConnectionEvolutionLaplace_inverse (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionEvolutionLaplace g r
      (vectorWeakConnectionLaplacian g z+r • (z : TensorL2 1 0 g)) = (z : TensorL2 1 0 g) := by
  rw [vectorConnectionEvolutionLaplace_eq g r hr]
  exact vectorConnectionResolvent_inverse g r hr z

/-- Every full divergent cutoff sequence converges to the same genuine Laplace integral. -/
theorem vectorConnectionEvolutionTruncatedLaplace_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (T : ℕ → ℝ≥0)
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => vectorConnectionEvolutionTruncatedLaplace g r (T n) f) atTop
      (𝓝 (vectorConnectionEvolutionLaplace g r f)) := by
  have ht : Tendsto (fun n => (T n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hT
  have h := (weighted_tendsto g r hr (vectorConnectionResolvent g r hr f)).comp ht
  have he : ∀ n, vectorConnectionEvolutionTruncatedLaplace g r (T n) f =
      vectorConnectionResolvent g r hr f-
        vectorConnectionEvolutionWeighted g r (vectorConnectionResolvent g r hr f) (T n) := by
    intro n
    have hi := vectorConnectionEvolutionTruncatedLaplace_identity g r hr (T n) f
    apply eq_sub_iff_add_eq.mpr
    simpa only [vectorConnectionEvolutionWeighted,Real.toNNReal_coe] using hi
  simp only [he]
  simpa only [Function.comp_def,sub_zero,vectorConnectionEvolutionLaplace_eq g r hr] using
    tendsto_const_nhds.sub h

/-- The actual strong right generator at zero is exactly the negative native weak operator graph. -/
theorem vectorConnectionEvolution_right_generator_iff (g : SmoothRiemannianMetric I M)
    (f v : TensorL2 1 0 g) :
    HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal f) v (Ici (0 : ℝ)) 0 ↔
      (f,-v) ∈ (vectorWeakConnectionLaplacian g).graph := by
  constructor
  · intro hd
    let R := vectorConnectionResolvent g 1 (by norm_num)
    let z := resolvent_domain g 1 (by norm_num) f
    have hz : vectorWeakConnectionLaplacian g z = f-R f := by
      simpa only [one_smul] using resolvent_domain_image g 1 (by norm_num) f
    have hcomp := R.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hcomp' : HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal (R f))
        (R v) (Ici (0 : ℝ)) 0 := by
      simpa only [R,Function.comp_def,← vectorConnectionEvolution_resolvent_commute] using hcomp
    have hbase := vectorConnectionEvolution_hasDerivWithinAt g 0 z
    simp only [vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply] at hbase
    have he : R v = -vectorWeakConnectionLaplacian g z :=
      UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0) hcomp' hbase
    have hf : R (f-v) = f := by rw [map_sub,he,hz]; abel
    have hg := vectorConnectionResolvent_graph g 1 (by norm_num) (f-v)
    change (R (f-v),(f-v)-1 • R (f-v)) ∈ (vectorWeakConnectionLaplacian g).graph at hg
    simpa only [hf,one_smul,sub_sub_cancel_left] using hg
  · intro hg
    let z : (vectorWeakConnectionLaplacian g).domain :=
      ⟨f,LinearPMap.mem_domain_of_mem_graph hg⟩
    have hz : vectorWeakConnectionLaplacian g z = -v :=
      ((LinearPMap.image_iff z.property).mpr hg).symm
    have hd := vectorConnectionEvolution_hasDerivWithinAt g 0 z
    change HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal f)
      (-vectorConnectionEvolution g 0 (vectorWeakConnectionLaplacian g z)) (Ici (0 : ℝ)) 0 at hd
    simpa only [vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply,hz,neg_neg] using hd

/-- Existence of a strong right derivative characterizes precisely the native operator domain. -/
theorem vectorConnectionEvolution_right_derivative_domain (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) :
    (∃ v, HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal f)
      v (Ici (0 : ℝ)) 0) ↔ f ∈ (vectorWeakConnectionLaplacian g).domain := by
  constructor
  · rintro ⟨v,hv⟩
    exact LinearPMap.mem_domain_of_mem_graph
      ((vectorConnectionEvolution_right_generator_iff g f v).mp hv)
  · intro hf
    let z : (vectorWeakConnectionLaplacian g).domain := ⟨f,hf⟩
    refine ⟨-vectorWeakConnectionLaplacian g z,?_⟩
    apply (vectorConnectionEvolution_right_generator_iff g f _).mpr
    simpa only [neg_neg] using (vectorWeakConnectionLaplacian g).mem_graph z

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
