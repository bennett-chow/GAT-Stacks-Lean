import Continuation.SignatureAlongCurve.ParallelHom
import Continuation.SignatureAlongCurve.Transport
import Continuation.SignatureStarEndomorphism.All

/-! The actual Hodge star commutes with covariant differentiation along arbitrary curves. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace IndexTheory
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

/-- The actual Hodge star differentiates through the original induced connection
on every parameter domain, including retained endpoints and singleton domains. -/
theorem metricHodgeStarTwoFormEndomorphism_derivAlongWithin
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {γ : ℝ → M} {A : ∀ t, TangentSpace I (γ t) [⋀^Fin 2]→L[ℝ] ℝ}
    {J : Set ℝ} {t : ℝ}
    (hA : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r => (⟨γ r, A r⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) J t) :
    ((LeviCivita g).alternating 2).derivAlongWithin γ
      (fun r => metricHodgeStarTwoFormEndomorphism g o (γ r) (A r)) J t =
      metricHodgeStarTwoFormEndomorphism g o (γ t)
        (((LeviCivita g).alternating 2).derivAlongWithin γ A J t) := by
  exact CovariantDerivative.derivAlongWithin_clm_section_apply_of_parallel
    ((LeviCivita g).alternating 2) ((LeviCivita g).alternating 2)
    (metricHodgeStarTwoFormEndomorphism g o)
    (metricHodgeStarTwoFormEndomorphism g o).mdifferentiableAt
    (congrFun (metricHodgeStarTwoFormEndomorphism_covariantDerivative g o) (γ t))
    ((mdifferentiableWithinAt_totalSpace I _).mp hA).1 hA

/-- Being parallel at a parameter point is preserved and reflected by actual Hodge star. -/
theorem metricHodgeStarTwoFormEndomorphism_derivAlongWithin_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {γ : ℝ → M} {A : ∀ t, TangentSpace I (γ t) [⋀^Fin 2]→L[ℝ] ℝ}
    {J : Set ℝ} {t : ℝ}
    (hA : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r => (⟨γ r, A r⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) J t) :
    ((LeviCivita g).alternating 2).derivAlongWithin γ
        (fun r => metricHodgeStarTwoFormEndomorphism g o (γ r) (A r)) J t = 0 ↔
      ((LeviCivita g).alternating 2).derivAlongWithin γ A J t = 0 := by
  rw [metricHodgeStarTwoFormEndomorphism_derivAlongWithin g o hA]
  have hi : Function.Involutive (metricHodgeStarTwoFormEndomorphism g o (γ t)) := by
    intro a
    exact congrArg (fun L => L a)
      (metricHodgeStarTwoFormEndomorphism_comp_self g o (γ t))
  exact hi.injective.eq_iff' (map_zero _)

/-- The original Hodge star intertwines any actual parallel tangent transport
family. Existence of that family is separate; no star commutation is assumed. -/
theorem metricHodgeStarTwoFormEndomorphism_parallel_family
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {γ : ℝ → M} {s t : ℝ} {J : Set ℝ}
    (T : ∀ r, TangentSpace I (γ s) ≃L[ℝ] TangentSpace I (γ r))
    (hJ : Convex ℝ J) (hs : s ∈ J) (ht : t ∈ J)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun r => (⟨γ r, T r v⟩ : TangentBundle I M)) J)
    (hTp : ∀ v, ∀ r ∈ J, (LeviCivita g).derivAlongWithin γ (fun q => T q v) J r = 0)
    (hTi : ∀ v, T s v = v)
    (a : TangentSpace I (γ s) [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o (γ t)
        ((T t).continuousAlternatingMapCongrLeft a) =
      (T t).continuousAlternatingMapCongrLeft
        (metricHodgeStarTwoFormEndomorphism g o (γ s) a) := by
  let A := fun r => (T r).continuousAlternatingMapCongrLeft a
  let S := metricHodgeStarTwoFormEndomorphism g o
  have hA : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r => (⟨γ r, A r⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) J :=
    fun r hr => mdifferentiableWithinAt_alternating_congrLeft_of_pointwise
      2 γ T a (fun v => hT v r hr)
  have hB : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r => (⟨γ r, S (γ r) (A r)⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) J := by
    intro r hr
    exact (S.mdifferentiableAt.comp_mdifferentiableWithinAt r
      (((mdifferentiableWithinAt_totalSpace I _).mp (hA r hr)).1)).clm_bundle_apply (hA r hr)
  have hBp : ∀ r ∈ J, ((LeviCivita g).alternating 2).derivAlongWithin γ
      (fun q => S (γ q) (A q)) J r = 0 := by
    intro r hr
    rw [metricHodgeStarTwoFormEndomorphism_derivAlongWithin g o (hA r hr)]
    rw [CovariantDerivative.derivAlongWithin_alternating_congrLeft_eq_zero
      (LeviCivita g) 2 γ T a (fun v => hT v r hr) (fun v => hTp v r hr), map_zero]
  have hi : A s = a := by
    have hTs : T s = ContinuousLinearEquiv.refl ℝ (TangentSpace I (γ s)) := by
      ext v
      exact hTi v
    change (T s).continuousAlternatingMapCongrLeft a = a
    rw [hTs]
    rfl
  have h := CovariantDerivative.alternating_eq_congrLeft_of_parallel
    (LeviCivita g) T hJ hs ht hT hTp hTi hB hBp
  rw [hi] at h
  exact h

end IndexTheory
