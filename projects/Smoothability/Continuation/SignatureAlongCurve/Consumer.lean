import Continuation.SignatureAlongCurve.All
import Continuation.DiracNativeTransport.ConstantCurve

/-! Consumers retain endpoints, degree zero, nonzero derivatives and actual Hodge eigenspaces. -/
noncomputable section
open Bundle Manifold DifferentialGeometry IndexTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace SignatureAlongConsumer

private theorem trivial_along_identity
    (cov : CovariantDerivative 𝓘(ℝ) ℝ (Bundle.Trivial ℝ ℝ)) (x : ℝ) :
    cov.derivAlongWithin (fun _ : ℝ => x) (fun r => r) Set.univ 0 = 1 := by
  simp [CovariantDerivative.derivAlongWithin, mfderivWithin_const, derivWithin_univ]

private theorem hom_zero_input_nonzero_derivative
    (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ) ℝ (Bundle.Trivial ℝ ℝ))
    (x : ℝ) (A : ℝ → ℝ →L[ℝ] ℝ)
    (hA : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (fun r => (⟨x, A r⟩ : TotalSpace (ℝ →L[ℝ] ℝ)
        (fun _ : ℝ => ℝ →L[ℝ] ℝ))) 0)
    (hi : A 0 1 = 1) :
    cov₂.derivAlongWithin (fun _ : ℝ => x) (fun r => A r r) Set.univ 0 = 1 := by
  have hZ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
      (fun r : ℝ => (⟨x, r⟩ : TotalSpace ℝ (Bundle.Trivial ℝ ℝ))) 0 := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_const, mdifferentiableAt_id⟩
  rw [CovariantDerivative.derivAlongWithin_clm_apply_of_eq_zero cov₁ cov₂
    (fun _ => x) A (fun r => r) hA hZ rfl, trivial_along_identity cov₁ x, hi]

example (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ) ℝ (Bundle.Trivial ℝ ℝ)) (x : ℝ) :
    cov₂.derivAlongWithin (fun _ : ℝ => x)
      (fun r => ContinuousLinearMap.id ℝ ℝ r) Set.univ 0 = 1 := by
  exact hom_zero_input_nonzero_derivative cov₁ cov₂ x
    (fun _ => ContinuousLinearMap.id ℝ ℝ) mdifferentiableAt_const rfl

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {γ : ℝ → M} {a : ∀ r, TangentSpace I (γ r) [⋀^Fin 2]→L[ℝ] ℝ} {L : ℝ}
    (ha : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r => (⟨γ r, a r⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Set.Icc 0 L) L)
    (hself : ∀ r, metricHodgeStarTwoFormEndomorphism g o (γ r) (a r) = a r) :
    metricHodgeStarTwoFormEndomorphism g o (γ L)
      (((LeviCivita g).alternating 2).derivAlongWithin γ a (Set.Icc 0 L) L) =
      ((LeviCivita g).alternating 2).derivAlongWithin γ a (Set.Icc 0 L) L := by
  have h := metricHodgeStarTwoFormEndomorphism_derivAlongWithin g o ha
  have heq : (fun r => metricHodgeStarTwoFormEndomorphism g o (γ r) (a r)) = a :=
    funext hself
  rw [heq] at h
  exact h.symm

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (γ : ℝ → M) (a : ∀ r, TangentSpace I (γ r) [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) :
    ((LeviCivita g).alternating 2).derivAlongWithin γ
      (fun r => metricHodgeStarTwoFormEndomorphism g o (γ r) (a r)) {t} t = 0 :=
  CovariantDerivative.derivAlongWithin_singleton _ _ _ _

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {γ : ℝ → M} {J : Set ℝ} {s t : ℝ}
    {a : ∀ r, TangentSpace I (γ r) [⋀^Fin 0]→L[ℝ] ℝ}
    (hJ : Convex ℝ J) (hs : s ∈ J) (ht : t ∈ J)
    (ha : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ))
      (fun r => (⟨γ r, a r⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ))) J)
    (hp : ∀ r ∈ J, (cov.alternating 0).derivAlongWithin γ a J r = 0) :
    a s Fin.elim0 = a t Fin.elim0 := by
  have h := CovariantDerivative.alternating_apply_eq_of_parallel cov
    (Z := fun i => Fin.elim0 i) hJ ha (fun i => Fin.elim0 i) hp
    (fun i => Fin.elim0 i) hs ht
  have heq (r : ℝ) : (fun i : Fin 0 => (Fin.elim0 i :
      ∀ q : ℝ, TangentSpace I (γ q)) r) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [heq] using h

end General
end SignatureAlongConsumer
