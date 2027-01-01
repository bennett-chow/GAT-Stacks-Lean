/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelTransport.CoframeControl
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Metric-explicit transport comparison from an actual frame bound

All public metric statements use the specified metric. A bound on the actual
Levi-Civita derivative of an orthonormal frame constructs and controls genuine
parallel transport in that frame. Model norms are used only for coordinates.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Construct genuine Levi-Civita transport, retaining the explicit metric,
and control its coordinate displacement by the actual frame derivative. -/
theorem exists_parallel_transport_with_frame_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, g.inner x (e x v) (e x w) = inner ℝ v w)
    {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {a b : ℝ} (hab : a ≤ b)
    {C : ℝ → ℝ} (hC : ∀ t ∈ Ioo a b, 0 ≤ C t)
    (hbound : ∀ t ∈ Ioo a b, ∀ X w : E,
      let Z := (LeviCivita g) (fun y => e y w) (γ t)
        ((NormedSpace.fromTangentSpace (γ t)).symm X)
      Real.sqrt (g.inner (γ t) Z Z) ≤ C t * ‖X‖ * ‖w‖)
    (hi : IntervalIntegrable (fun t => C t * ‖deriv γ t‖) volume a b) :
    ∃ T : ∀ t, TangentSpace 𝓘(ℝ, E) (γ a) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (γ t),
      (∀ v, T a v = v) ∧
      (∀ t v w, g.inner (γ t) (T t v) (T t w) = g.inner (γ a) v w) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun t => (⟨γ t, T t v⟩ : TangentBundle 𝓘(ℝ, E) E))) ∧
      (∀ v t, (LeviCivita g).derivAlongWithin γ (fun s => T s v) univ t = 0) ∧
      ‖(e (γ b)).symm.toContinuousLinearMap.comp
          ((T b).toContinuousLinearMap.comp (e (γ a)).toContinuousLinearMap) -
        ContinuousLinearMap.id ℝ E‖ ≤ ∫ t in a..b, C t * ‖deriv γ t‖ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      x
  let : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := targetNorm
  let : ∀ x : E, SeminormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
    fun x => (targetNorm x).toSeminormedAddCommGroup
  let : ∀ x : E, InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hmc : @CovariantDerivative.IsMetricCompatible E _ _ E _ 𝓘(ℝ, E) E _ _ E _ _
      (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ (LeviCivita g) _ _ _ _ := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro x X σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X x)
  let ei (x : E) : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    (e x).toLinearEquiv.isometryOfInner (ho x)
  let q (x : E) := (ei x).symm
  have hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    fun w => (he w).of_le (by simp)
  have hnorm (x : E) (z : TangentSpace 𝓘(ℝ, E) x) :
      Real.sqrt (g.inner x z z) = @norm _ (targetNorm x).toNorm z := by
    change Real.sqrt (inner ℝ z z) = _
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  let A := @CovariantDerivative.coframeCoefficients E _ _ E _ _ _
    (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _ (LeviCivita g) q
  have hcoeff (t : ℝ) (ht : t ∈ Ioo a b) : ‖A (γ t)‖ ≤ C t := by
    apply @CovariantDerivative.norm_coframeCoefficients_le_of_covariantDerivative_bound
      E _ _ E _ _ _ (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _
      (LeviCivita g) q _ (fun w => hq w (γ t)) (C t) (hC t ht)
    intro X w
    change @norm _ (targetNorm (γ t)).toNorm
      ((LeviCivita g) (fun y => e y w) (γ t)
        ((NormedSpace.fromTangentSpace (γ t)).symm X)) ≤ _
    rw [← hnorm]
    exact hbound t ht X w
  obtain ⟨S, hS0, hS, hp, hSb⟩ := hmc.exists_parallel_transport_with_coframe_bound
    (LeviCivita_isContMDiff g) q hq hγ hab hcoeff hi
  refine ⟨fun t => (S t).toContinuousLinearEquiv, hS0, ?_, hS, hp, ?_⟩
  · intro t v w
    exact (S t).inner_map_map v w
  · have hnonneg : 0 ≤ ∫ t in a..b, C t * ‖deriv γ t‖ := (norm_nonneg _).trans hSb
    apply ContinuousLinearMap.opNorm_le_bound _ hnonneg
    intro v
    have hv := (ContinuousLinearMap.le_opNorm
      ((q (γ b)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (S b).toContinuousLinearEquiv.toContinuousLinearMap -
        (q (γ a)).toContinuousLinearEquiv.toContinuousLinearMap) (e (γ a) v)).trans
      (mul_le_mul_of_nonneg_right hSb (norm_nonneg _))
    change ‖q (γ b) (S b (ei (γ a) v)) - q (γ a) (ei (γ a) v)‖ ≤
      (∫ t in a..b, C t * ‖deriv γ t‖) * ‖ei (γ a) v‖ at hv
    simp only [q, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map] at hv
    change ‖(e (γ b)).symm (S b (e (γ a) v)) - v‖ ≤ _
    exact hv

end DifferentialGeometry.Geometry.Riemannian
