/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.AlongCurve.Coframe
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Parallel transport displacement controlled by actual coframe coefficients

The coordinate ODE is derived from the given metric connection and its actual
parallel field. Isometry of the transport removes a Gronwall factor. All fiber
norms remain those of the given Riemannian bundle.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]

/-- Displacement of the actual isometric parallel transport in a smooth
orthonormal coframe, bounded by the integral of coefficient norm times speed. -/
theorem IsMetricCompatible.norm_coframe_parallelTransport_apply_sub_le
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)))
    {γ : ℝ → E} (hγ : Differentiable ℝ γ) {a b : ℝ} (hab : a ≤ b)
    (T : ∀ t, V (γ a) ≃ₗᵢ[ℝ] V (γ t)) (hT0 : ∀ v, T a v = v)
    (hT : ∀ v, MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)))
    (hp : ∀ v t, t ∈ Ioo a b → cov.derivAlongWithin γ (fun s => T s v) univ t = 0)
    {κ : ℝ → ℝ}
    (hκ : ∀ t ∈ Ioo a b, ‖cov.coframeCoefficients q (γ t)‖ ≤ κ t)
    (hi : IntervalIntegrable (fun t => κ t * ‖deriv γ t‖) volume a b)
    (v : V (γ a)) :
    ‖q (γ b) (T b v) - q (γ a) v‖ ≤
      (∫ t in a..b, κ t * ‖deriv γ t‖) * ‖v‖ := by
  have hqm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) := by
    apply contMDiffOn_univ.mp
    simpa only [preimage_univ] using
      LinearIsometryEquiv.contMDiffOn_coframe (fun w => (hq w).contMDiffOn (s := univ))
  have hd (t : ℝ) : DifferentiableAt ℝ (fun s => q (γ s) (T s v)) t := by
    have hcoord : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
        (fun s => (γ s, q (γ s) (T s v))) t :=
      (hqm.mdifferentiable (by simp) ⟨γ t, T t v⟩).comp t (hT v t)
    exact hcoord.snd.differentiableAt
  have hbnd (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖deriv (fun s => q (γ s) (T s v)) t‖ ≤ (κ t * ‖deriv γ t‖) * ‖v‖ := by
    rw [hcov.deriv_coframe_apply_of_parallel q hq (hγ t) (hT v t) (hp v t ht), norm_neg]
    calc
      _ ≤ ‖cov.coframeCoefficients q (γ t) (deriv γ t)‖ * ‖q (γ t) (T t v)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖cov.coframeCoefficients q (γ t)‖ * ‖deriv γ t‖) * ‖v‖ := by
        rw [(q (γ t)).norm_map, (T t).norm_map]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hκ t ht) (norm_nonneg _)) (norm_nonneg v)
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab
    ((show Differentiable ℝ (fun s => q (γ s) (T s v)) from hd).continuous.continuousOn)
    (fun t _ => (hd t).differentiableWithinAt)
    (Filter.Eventually.of_forall hbnd) (hi.mul_const ‖v‖)
  simpa only [hT0, intervalIntegral.integral_mul_const] using h

/-- Operator-norm displacement of the same actual parallel transport. -/
theorem IsMetricCompatible.norm_coframe_parallelTransport_sub_le
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)))
    {γ : ℝ → E} (hγ : Differentiable ℝ γ) {a b : ℝ} (hab : a ≤ b)
    (T : ∀ t, V (γ a) ≃ₗᵢ[ℝ] V (γ t)) (hT0 : ∀ v, T a v = v)
    (hT : ∀ v, MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)))
    (hp : ∀ v t, t ∈ Ioo a b → cov.derivAlongWithin γ (fun s => T s v) univ t = 0)
    {κ : ℝ → ℝ}
    (hκ : ∀ t ∈ Ioo a b, ‖cov.coframeCoefficients q (γ t)‖ ≤ κ t)
    (hi : IntervalIntegrable (fun t => κ t * ‖deriv γ t‖) volume a b) :
    ‖(q (γ b)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T b).toContinuousLinearEquiv.toContinuousLinearMap -
      (q (γ a)).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
        ∫ t in a..b, κ t * ‖deriv γ t‖ := by
  have hnonneg : 0 ≤ ∫ t in a..b, κ t * ‖deriv γ t‖ := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
      (fun t ht => mul_nonneg ((norm_nonneg _).trans (hκ t ht)) (norm_nonneg _)))
  apply ContinuousLinearMap.opNorm_le_bound _ hnonneg
  intro v
  exact hcov.norm_coframe_parallelTransport_apply_sub_le q hq hγ hab T hT0 hT hp hκ hi v

end CovariantDerivative
