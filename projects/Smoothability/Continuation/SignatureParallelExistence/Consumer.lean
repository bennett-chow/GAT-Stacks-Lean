import Continuation.SignatureParallelExistence.All
import Continuation.SignatureAlongCurve.All

/-! Consumers construct nonzero solutions and Hodge-compatible transport from actual inputs. -/
noncomputable section
open Bundle Set DifferentialGeometry IndexTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

example {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) :
    ∃ f : ℝ → ℝ, f 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (a t * f t) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
  let A : ℝ → ℝ →L[ℝ] ℝ := fun t => a t • ContinuousLinearMap.id ℝ ℝ
  have hA : ContinuousOn A (Icc 0 1) := ha.smul continuousOn_const
  obtain ⟨Φ, hi, hd, hinv⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_linear_ode_fundamental_on_Icc
      (by norm_num : (0 : ℝ) ∈ Icc 0 1) hA
  refine ⟨fun t => Φ t 1, ?_, ?_, ?_⟩
  · change Φ 0 1 = 1
    rw [hi, ContinuousLinearMap.id_apply]
  · intro t ht
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero, A, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using
      (hd t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ))
  · intro t ht hz
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hinv t ht).choose_spec
    have hzero : (hinv t ht).choose (1 : ℝ) = (hinv t ht).choose 0 := by
      rw [map_zero]
      exact heq.trans hz
    exact one_ne_zero ((hinv t ht).choose.injective hzero)

example : ∃ T : ℝ → (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ),
    (∀ v, T 0 v = v) ∧ (T 1).toContinuousLinearMap = 0 := by
  let cov := CovariantDerivative.trivial 𝓘(ℝ) ℝ (Fin 0 → ℝ)
  obtain ⟨T, hi, _, _⟩ := cov.exists_differentiable_parallel_transport_on_Icc
    inferInstance (γ := fun _ : ℝ => (0 : ℝ))
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) contMDiffOn_const
  refine ⟨T, hi, ?_⟩
  ext v i
  exact Fin.elim0 i

example (t₀ : ℝ) : ∃ T : ℝ → ℝ ≃L[ℝ] ℝ, ∀ v, T t₀ v = v := by
  obtain ⟨T, hi, _, _⟩ :=
    (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).exists_differentiable_parallel_transport_on_Icc
      inferInstance (γ := fun _ : ℝ => (0 : ℝ))
      (by simp : t₀ ∈ Icc t₀ t₀) contMDiffOn_const
  exact ⟨T, hi⟩

section Hodge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ∃ T : ∀ t : ℝ, TangentSpace I (γ t₀) ≃L[ℝ] TangentSpace I (γ t),
      (∀ v, T t₀ v = v) ∧
      (∀ v, MDifferentiableOn 𝓘(ℝ) I.tangent
        (fun t => (⟨γ t, T t v⟩ : TangentBundle I M)) (Icc a b)) ∧
      (∀ v, ∀ t ∈ Icc a b,
        (LeviCivita g).derivAlongWithin γ (fun r => T r v) (Icc a b) t = 0) ∧
      ∀ t ∈ Icc a b, ∀ α : TangentSpace I (γ t₀) [⋀^Fin 2]→L[ℝ] ℝ,
        metricHodgeStarTwoFormEndomorphism g o (γ t)
            ((T t).continuousAlternatingMapCongrLeft α) =
          (T t).continuousAlternatingMapCongrLeft
            (metricHodgeStarTwoFormEndomorphism g o (γ t₀) α) := by
  obtain ⟨T, hi, hd, hp⟩ := (LeviCivita g).exists_differentiable_parallel_transport_on_Icc
    inferInstance ht₀ hγ
  refine ⟨T, hi, hd, hp, ?_⟩
  intro t ht α
  exact metricHodgeStarTwoFormEndomorphism_parallel_family g o T
    (convex_Icc a b) ht₀ ht hd hp hi α

end Hodge
