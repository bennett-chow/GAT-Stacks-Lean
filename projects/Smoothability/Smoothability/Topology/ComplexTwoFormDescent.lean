/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexTwoForm

/-! # Descent of holomorphic two-forms through actual local biholomorphisms -/

public section
noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.ComplexTwoForm

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  [TopologicalSpace N] [ChartedSpace (ℂ × ℂ) N]

/-- Transport a form at one point by the inverse of the actual derivative. -/
@[expose] def pushAt (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (η : ComplexTwoForm M) (x : M) : TangentSpace I (f x) [⋀^Fin 2]→L[ℂ] ℂ :=
  (η x).compContinuousLinearMap
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap

/-- The fibre compatibility condition compares forms on the same actual target tangent space. -/
@[expose] def Compatible (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (η : ComplexTwoForm M) : Prop :=
  ∀ (x y : M) (h : f x = f y), h ▸ pushAt f hf η x = pushAt f hf η y

/-- Choose a preimage and transport its form along the actual derivative. Fibre compatibility
makes this independent of the choice; the displayed equality transports to the correct fibre. -/
@[expose] def descend (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) (η : ComplexTwoForm M) : ComplexTwoForm N := fun y =>
  (Classical.choose_spec (hs y)) ▸ pushAt f hf η (Classical.choose (hs y))

/-- The descended form agrees with transport from every preimage. -/
theorem descend_apply (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) (η : ComplexTwoForm M) (hc : Compatible f hf η) (x : M) :
    descend f hf hs η (f x) = pushAt f hf η x :=
  hc (Classical.choose (hs (f x))) x (Classical.choose_spec (hs (f x)))

/-- Pulling back the descended form gives the original form exactly. -/
theorem pullback_descend (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) (η : ComplexTwoForm M) (hc : Compatible f hf η) :
    pullback f (descend f hf hs η) = η := by
  funext x
  ext v
  rw [pullback_apply, descend_apply f hf hs η hc]
  let e := (hf x).mfderivToContinuousLinearEquiv (by simp)
  change η x (fun i => e.symm (e (v i))) = η x v
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- Compatibility descends holomorphicity on the actual alternating bundle. -/
theorem isHolomorphic_descend [IsManifold I 1 M] [IsManifold I 1 N]
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) (η : ComplexTwoForm M) (hc : Compatible f hf η)
    (hη : η.IsHolomorphic) : (descend f hf hs η).IsHolomorphic := by
  apply isHolomorphic_of_pullback _ f hf hs
  rwa [pullback_descend f hf hs η hc]

/-- A nowhere-zero compatible form remains nowhere zero after descent. -/
theorem descend_ne_zero (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) (η : ComplexTwoForm M) (hc : Compatible f hf η)
    (hη : ∀ x, η x ≠ 0) (y : N) : descend f hf hs η y ≠ 0 := by
  obtain ⟨x, rfl⟩ := hs y
  intro hzero
  apply hη x
  have h := congrFun (pullback_descend f hf hs η hc) x
  rw [pullback, hzero] at h
  exact h.symm.trans (by ext v; rfl)

/-- A surjective local biholomorphism detects equality of the actual forms. -/
theorem pullback_injective (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Function.Surjective f) : Function.Injective (pullback f) := by
  intro η θ h
  funext y
  obtain ⟨x, rfl⟩ := hs y
  exact pullback_injective_at f hf x (congrFun h x)

/-- Compatible forms in two parametrizations give the same form on the common target tangent
space. The comparison uses the actual derivative of the transition map. -/
theorem pushAt_eq_of_local_comparison
    {P : Type*} [TopologicalSpace P] [ChartedSpace (ℂ × ℂ) P]
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (g : P → N) (hg : IsLocalDiffeomorph I I ∞ g)
    (η : ComplexTwoForm M) (θ : ComplexTwoForm P) (T : M → P) (x : M)
    (hT : MDifferentiableAt I I T x) (hF : g ∘ T =ᶠ[𝓝 x] f)
    (hη : pullback T θ x = η x) (h : f x = g (T x)) :
    h ▸ pushAt f hf η x = pushAt g hg θ (T x) := by
  apply eq_of_heq
  rw [eqRec_heq_iff]
  apply heq_of_eq
  let e := (hf x).mfderivToContinuousLinearEquiv (by simp)
  let e' := (hg (T x)).mfderivToContinuousLinearEquiv (by simp)
  have hd : mfderiv I I (g ∘ T) x =
      (tangentSpaceCast I (f x) ((g ∘ T) x)).toContinuousLinearMap.comp
        (mfderiv I I f x) := hF.mfderiv_eq
  rw [mfderiv_comp x ((hg (T x)).mdifferentiableAt (by simp)) hT] at hd
  have hv (v : TangentSpace I (f x)) :
      mfderiv I I T x (e.symm v) = e'.symm v := by
    apply e'.injective
    have he := congrArg (fun L => L (e.symm v)) hd
    change e' (mfderiv I I T x (e.symm v)) = e (e.symm v) at he
    exact he.trans ((e.apply_symm_apply v).trans (e'.apply_symm_apply v).symm)
  ext v
  have he := congrArg (fun a => a (fun i => e.symm (v i))) hη
  change θ (T x) (fun i => mfderiv I I T x (e.symm (v i))) =
    η x (fun i => e.symm (v i)) at he
  simp only [hv] at he
  exact he.symm
/-- The same comparison with a separately named target point. -/
theorem pushAt_eq_of_local_comparison_at
    {P : Type*} [TopologicalSpace P] [ChartedSpace (ℂ × ℂ) P]
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (g : P → N) (hg : IsLocalDiffeomorph I I ∞ g)
    (η : ComplexTwoForm M) (θ : ComplexTwoForm P) (T : M → P) (x : M) (y : P)
    (hT : MDifferentiableAt I I T x) (hF : g ∘ T =ᶠ[𝓝 x] f)
    (hη : pullback T θ x = η x) (hTy : T x = y) (h : f x = g y) :
    h ▸ pushAt f hf η x = pushAt g hg θ y := by
  subst y
  exact pushAt_eq_of_local_comparison f hf g hg η θ T x hT hF hη h

/-- A local symmetry preserving the actual form identifies its two transported values.
The symmetry need only be differentiable at the point; the covering derivatives give the
required inverse maps. -/
theorem pushAt_eq_of_local_symmetry (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (η : ComplexTwoForm M) (T : M → M) (x : M) (hT : MDifferentiableAt I I T x)
    (hF : f ∘ T =ᶠ[𝓝 x] f) (hη : pullback T η x = η x)
    (h : f x = f (T x)) : h ▸ pushAt f hf η x = pushAt f hf η (T x) :=
  pushAt_eq_of_local_comparison f hf f hf η η T x hT hF hη h

/-- Two parametrizations transport the same form when their pullbacks agree on a
common local parametrization. All derivatives are those of the original point maps. -/
theorem pushAt_eq_of_common_param
    {P Q : Type*} [TopologicalSpace P] [ChartedSpace (ℂ × ℂ) P]
    [TopologicalSpace Q] [ChartedSpace (ℂ × ℂ) Q]
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (g : P → N) (hg : IsLocalDiffeomorph I I ∞ g)
    (η : ComplexTwoForm M) (θ : ComplexTwoForm P) (a : Q → M) (b : Q → P) (x : Q)
    (ha : IsLocalDiffeomorphAt I I ∞ a x) (hb : MDifferentiableAt I I b x)
    (hF : g ∘ b =ᶠ[𝓝 x] f ∘ a) (hη : pullback a η x = pullback b θ x)
    (h : f (a x) = g (b x)) :
    h ▸ pushAt f hf η (a x) = pushAt g hg θ (b x) := by
  apply eq_of_heq
  rw [eqRec_heq_iff]
  apply heq_of_eq
  let e := (hf (a x)).mfderivToContinuousLinearEquiv (by simp)
  let e' := (hg (b x)).mfderivToContinuousLinearEquiv (by simp)
  let d := ha.mfderivToContinuousLinearEquiv (by simp)
  have hd : mfderiv I I (g ∘ b) x =
      (tangentSpaceCast I ((f ∘ a) x) ((g ∘ b) x)).toContinuousLinearMap.comp
        (mfderiv I I (f ∘ a) x) := hF.mfderiv_eq
  rw [mfderiv_comp x ((hg (b x)).mdifferentiableAt (by simp)) hb,
    mfderiv_comp x ((hf (a x)).mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp))] at hd
  have hv (v : TangentSpace I (f (a x))) :
      mfderiv I I b x (d.symm (e.symm v)) = e'.symm v := by
    apply e'.injective
    have he := congrArg (fun L => L (d.symm (e.symm v))) hd
    change e' (mfderiv I I b x (d.symm (e.symm v))) =
      e (d (d.symm (e.symm v))) at he
    rw [d.apply_symm_apply] at he
    exact he.trans ((e.apply_symm_apply v).trans (e'.apply_symm_apply v).symm)
  ext v
  have he := congrArg (fun c => c (fun i => d.symm (e.symm (v i)))) hη
  change η (a x) (fun i => d (d.symm (e.symm (v i)))) =
    θ (b x) (fun i => mfderiv I I b x (d.symm (e.symm (v i)))) at he
  change η (a x) (fun i => e.symm (v i)) = θ (b x) (fun i => e'.symm (v i))
  simpa only [d.apply_symm_apply, hv] using he

end Smoothability.ComplexTwoForm
