/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelTransport.CoframeEstimate
import DifferentialGeometry.Geometry.Connection.ParallelTransport.HorizontalLift

/-! # Constructing controlled actual parallel transport

The pinned parallel-transport existence theorem constructs the isometries.
The coefficient estimate applies to this same smooth, genuinely parallel
family. No coordinate ODE or transport family is supplied as an assumption.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]

/-- Construct actual isometric parallel transport and estimate its displacement
in the prescribed smooth coframe by the coefficient integral. -/
theorem IsMetricCompatible.exists_parallel_transport_with_coframe_bound
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)))
    {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {a b : ℝ} (hab : a ≤ b)
    {κ : ℝ → ℝ}
    (hκ : ∀ t ∈ Ioo a b, ‖cov.coframeCoefficients q (γ t)‖ ≤ κ t)
    (hi : IntervalIntegrable (fun t => κ t * ‖deriv γ t‖) volume a b) :
    ∃ T : ∀ t, V (γ a) ≃ₗᵢ[ℝ] V (γ t),
      (∀ v, T a v = v) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V))) ∧
      (∀ v t, cov.derivAlongWithin γ (fun s => T s v) univ t = 0) ∧
      ‖(q (γ b)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (T b).toContinuousLinearEquiv.toContinuousLinearMap -
        (q (γ a)).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
          ∫ t in a..b, κ t * ‖deriv γ t‖ := by
  obtain ⟨p, hpa, hps, _, hpp, _⟩ :=
    hmetric.exists_horizontal_frame_on_interval hcov ordConnected_univ
      (mem_univ a) hγ.contMDiff.contMDiffOn (q (γ a))
  have hps' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × F => (⟨γ z.1, (p z.1).symm z.2⟩ : TotalSpace F V)) := by
    simpa only [univ_prod_univ, contMDiffOn_univ] using hps
  let T (t : ℝ) : V (γ a) ≃ₗᵢ[ℝ] V (γ t) := (q (γ a)).trans (p t).symm
  have hT0 (v : V (γ a)) : T a v = v := by
    change (p a).symm (q (γ a) v) = v
    rw [hpa, LinearIsometryEquiv.symm_apply_apply]
  have hT (v : V (γ a)) : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) :=
    hps'.comp (contMDiff_id.prodMk (contMDiff_const (c := q (γ a) v)))
  have hp (v : V (γ a)) (t : ℝ) : cov.derivAlongWithin γ (fun s => T s v) univ t = 0 :=
    (hpp (q (γ a) v)).2 t (mem_univ t)
  refine ⟨T, hT0, hT, hp, ?_⟩
  exact hmetric.norm_coframe_parallelTransport_sub_le q hq
    (hγ.differentiable (by simp)) hab T hT0
    (fun v => (hT v).mdifferentiable (by simp)) (fun v t _ => hp v t) hκ hi

end CovariantDerivative
