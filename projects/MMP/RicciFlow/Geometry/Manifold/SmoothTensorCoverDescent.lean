/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Tensor.SmoothTensorLocalPullback
import RicciFlow.Geometry.Manifold.SmoothMapDeckDescent

/-!
# Actual compatible and deck-invariant smooth tensor descent

Inverse tangent derivatives define the fiber compatibility condition. Local
inverse germs prove smoothness of the descended section of the actual bundle.
No metric, positivity, compactness, connectedness or sheet count is required.
-/
noncomputable section
open Bundle Set Topology Filter ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle

namespace SmoothTensorTopology
variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)

private theorem smooth_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by decide

/-- Push a tensor to the image fiber through the actual inverse tangent derivative. -/
def localPushforwardValue (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) x) : Tensor0SSpace 2 𝓘(ℝ, E) (π₀ x) :=
  Tensor0SSpace.ofModel (I := 𝓘(ℝ, E)) (x := π₀ x)
    ((Tensor0SSpace.toModel A).compContinuousLinearMap
      (fun _ : Fin 2 => tangentLinearMapToModel
        (hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x).symm.toContinuousLinearMap))

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
/-- Inverse derivatives act separately on the two actual ordered tangent slots. -/
theorem localPushforwardValue_apply_slots
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) x)
    (slots : Fin 2 → TangentSpace 𝓘(ℝ, E) (π₀ x)) :
    localPushforwardValue π₀ hπ₀ x A slots =
      A (fun j => (hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x).symm (slots j)) := by
  change Tensor0SSpace.eval (localPushforwardValue π₀ hπ₀ x A) slots = _
  rw [localPushforwardValue, Tensor0SSpace.eval_ofModel,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [tangentLinearMapToModel_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Tensor0SSpace.toModel_apply_tangent,
    Tensor0SSpace.eval_eq]

private def pushLM (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) (x : M) :
    Tensor0SSpace 2 𝓘(ℝ, E) x →ₗ[ℝ] Tensor0SSpace 2 𝓘(ℝ, E) (π₀ x) where
  toFun := localPushforwardValue π₀ hπ₀ x
  map_add' A B := by
    apply tensor0SSpace_ext 2 (π₀ x)
    intro v
    simp only [localPushforwardValue_apply_slots, Tensor0SSpace.add_apply]
  map_smul' a A := by
    apply tensor0SSpace_ext 2 (π₀ x)
    intro v
    simp only [localPushforwardValue_apply_slots, Tensor0SSpace.smul_apply, RingHom.id_apply]

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem cast_add {x y : N} (h : x = y)
    (A B : Tensor0SSpace 2 𝓘(ℝ, E) x) :
    h ▸ (A + B) = (h ▸ A) + (h ▸ B) := by cases h; rfl

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem cast_smul {x y : N} (h : x = y)
    (a : ℝ) (A : Tensor0SSpace 2 𝓘(ℝ, E) x) :
    h ▸ (a • A) = a • (h ▸ A) := by cases h; rfl

/-- Fiber compatibility compares the actual pushed tensors at the same image point. -/
def tensorFiberCompatible (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) : Prop :=
  ∀ x y (h : π₀ x = π₀ y),
    h ▸ localPushforwardValue π₀ hπ₀ x (A x) = localPushforwardValue π₀ hπ₀ y (A y)

/-- Smooth tensor sections compatible on every genuine projection fiber. -/
def compatibleSubmodule (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) :
    Submodule ℝ (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) where
  carrier := {A | tensorFiberCompatible π₀ hπ₀ A}
  zero_mem' := by
    intro x y h
    change h ▸ pushLM π₀ hπ₀ x 0 = pushLM π₀ hπ₀ y 0
    rw [map_zero, map_zero]
    have hc : ∀ {a b : N} (hab : a = b),
        hab ▸ (0 : Tensor0SSpace 2 𝓘(ℝ, E) a) = (0 : Tensor0SSpace 2 𝓘(ℝ, E) b) := by
      intro a b hab
      cases hab
      rfl
    exact hc h
  add_mem' hA hB := by
    intro x y h
    change h ▸ pushLM π₀ hπ₀ x (_ + _) = pushLM π₀ hπ₀ y (_ + _)
    rw [map_add, map_add, cast_add]
    exact congrArg₂ (· + ·) (hA x y h) (hB x y h)
  smul_mem' a A hA := by
    intro x y h
    change h ▸ pushLM π₀ hπ₀ x (a • _) = pushLM π₀ hπ₀ y (a • _)
    rw [map_smul, map_smul, cast_smul]
    exact congrArg (a • ·) (hA x y h)

omit [T2Space M] [T2Space N] in
/-- Membership is the actual inverse-tangent fiber compatibility formula. -/
@[simp]
theorem mem_compatibleSubmodule (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    A ∈ compatibleSubmodule π₀ hπ₀ ↔ tensorFiberCompatible π₀ hπ₀ A := Iff.rfl

omit [T2Space N] in
/-- Pushing an actual pullback forward recovers the original tensor fiber. -/
theorem localPushforwardValue_localPullbackLM
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) (x : M)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPushforwardValue π₀ hπ₀ x (localPullbackLM π₀ A x) = A (π₀ x) := by
  apply tensor0SSpace_ext 2 (π₀ x)
  intro slots
  rw [localPushforwardValue_apply_slots, localPullbackLM_apply_slots]
  rw [← hπ₀.mfderivToContinuousLinearEquiv_coe smooth_ne_zero x]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

omit [T2Space N] in
/-- Every genuine tensor pullback satisfies the fiber compatibility condition. -/
theorem localPullbackLM_mem_compatibleSubmodule
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPullbackLM π₀ A ∈ compatibleSubmodule π₀ hπ₀ := by
  intro x y h
  rw [localPushforwardValue_localPullbackLM, localPushforwardValue_localPullbackLM]
  have hc : ∀ {a b : N} (hab : a = b), hab ▸ A a = A b := by
    intro a b hab
    cases hab
    rfl
  exact hc h

private def descendedValue (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (y : N) : Tensor0SSpace 2 𝓘(ℝ, E) y :=
  (hsurj y).choose_spec ▸ localPushforwardValue π₀ hπ₀ (hsurj y).choose (A (hsurj y).choose)

omit [T2Space M] [T2Space N] in
private theorem descendedValue_at_image (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : compatibleSubmodule π₀ hπ₀) (x : M) :
    descendedValue π₀ hπ₀ hsurj A.val (π₀ x) =
      localPushforwardValue π₀ hπ₀ x (A.val x) :=
  A.property (hsurj (π₀ x)).choose x (hsurj (π₀ x)).choose_spec

omit [T2Space M] [T2Space N] in
private theorem descendedValue_of_eq (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : compatibleSubmodule π₀ hπ₀) (x : M) {y : N} (h : π₀ x = y) :
    descendedValue π₀ hπ₀ hsurj A.val y = h ▸ localPushforwardValue π₀ hπ₀ x (A.val x) := by
  subst y
  exact descendedValue_at_image π₀ hπ₀ hsurj A x

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
private theorem cast_push_apply
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (x : M) {y : N} (h : π₀ x = y) (A : Tensor0SSpace 2 𝓘(ℝ, E) x)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, E) y) :
    (h ▸ localPushforwardValue π₀ hπ₀ x A) v =
      A (fun j => (h ▸ hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x).symm (v j)) := by
  cases h
  exact localPushforwardValue_apply_slots π₀ hπ₀ x A v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
private theorem cast_equiv_apply
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {x y : N} (h : x = y) (e : V ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : V) :
    (h ▸ e) v = h ▸ e v := by cases h; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
private theorem cast_tangent_eq_of_heq
    {x y : N} (h : x = y) (v : TangentSpace 𝓘(ℝ, E) x)
    (w : TangentSpace 𝓘(ℝ, E) y) (hvw : HEq v w) : h ▸ v = w := by
  cases h
  exact eq_of_heq hvw

omit [T2Space M] [T2Space N] in
private theorem descendedValue_localSection
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀)
    (v : N → M) (y : N) (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ v y)
    (hid : (π₀ ∘ v : N → N) =ᶠ[𝓝 y] id) :
    descendedValue π₀ hπ₀ hsurj A.val y = localPullbackValue v y (A.val (v y)) := by
  have hmap : π₀ (v y) = y := hid.eq_of_nhds
  rw [descendedValue_of_eq π₀ hπ₀ hsurj A (v y) hmap]
  apply tensor0SSpace_ext 2 y
  intro slots
  rw [cast_push_apply, localPullbackValue_apply_slots]
  have hd := hid.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp y (π₀.contMDiff.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp)), mfderiv_id] at hd
  apply congrArg (fun vs => A.val (v y) vs)
  funext j
  apply (hmap ▸ hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero (v y)).symm_apply_eq.mpr
  rw [cast_equiv_apply]
  change slots j = hmap ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (v y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) v y (slots j))
  exact (cast_tangent_eq_of_heq hmap _ _
    (heq_of_eq (congrArg (fun L : E →L[ℝ] E => L (slots j)) hd))).symm

omit [T2Space M] [T2Space N] in
private theorem descendedValue_localInverse
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀)
    (x : M) (y : N) (hy : y ∈ (hπ₀ x).localInverse.source) :
    descendedValue π₀ hπ₀ hsurj A.val y =
      localPullbackValue (hπ₀ x).localInverse y (A.val ((hπ₀ x).localInverse y)) := by
  let v := (hπ₀ x).localInverse
  apply descendedValue_localSection π₀ hπ₀ hsurj A v y
    ((hπ₀ x).contMDiffOn_localInverse.contMDiffAt (v.open_source.mem_nhds hy))
  filter_upwards [v.open_source.mem_nhds hy] with t ht
  exact (hπ₀ x).localInverse_right_inv ht

omit [T2Space M] in
private theorem contMDiff_descendedValue
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun y => TotalSpace.mk' (Tensor0SModel 2 ℝ E) y
        (descendedValue π₀ hπ₀ hsurj A.val y)) := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  let v := (hπ₀ x).localInverse
  have hy : π₀ x ∈ v.source := (hπ₀ x).localInverse_mem_source
  have hs := contMDiffAt_localPullbackValue v A.val (π₀ x)
    ((hπ₀ x).contMDiffOn_localInverse.contMDiffAt (v.open_source.mem_nhds hy))
  apply hs.congr_of_eventuallyEq
  filter_upwards [v.open_source.mem_nhds hy] with z hz
  exact congrArg (fun T => TotalSpace.mk' (Tensor0SModel 2 ℝ E) z T)
    (descendedValue_localInverse π₀ hπ₀ hsurj A x z hz)

/-- The genuine compatible section descends by inverse tangent pullback at each lift. -/
def desc (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) :
    compatibleSubmodule π₀ hπ₀ →ₗ[ℝ] Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) where
  toFun A := ⟨descendedValue π₀ hπ₀ hsurj A.val, contMDiff_descendedValue π₀ hπ₀ hsurj A⟩
  map_add' A B := by
    apply ContMDiffSection.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change descendedValue π₀ hπ₀ hsurj (A + B).val (π₀ x) =
      descendedValue π₀ hπ₀ hsurj A.val (π₀ x) + descendedValue π₀ hπ₀ hsurj B.val (π₀ x)
    rw [descendedValue_at_image, descendedValue_at_image, descendedValue_at_image]
    exact (pushLM π₀ hπ₀ x).map_add (A.val x) (B.val x)
  map_smul' a A := by
    apply ContMDiffSection.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change descendedValue π₀ hπ₀ hsurj (a • A).val (π₀ x) =
      a • descendedValue π₀ hπ₀ hsurj A.val (π₀ x)
    rw [descendedValue_at_image, descendedValue_at_image]
    exact (pushLM π₀ hπ₀ x).map_smul a (A.val x)

omit [T2Space M] in
/-- Descent evaluates at every lift by the actual inverse tangent derivative. -/
theorem desc_apply_slots (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀)
    (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) (π₀ x)) :
    desc π₀ hπ₀ hsurj A (π₀ x) v =
      A.val x (fun j => (hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x).symm (v j)) := by
  change descendedValue π₀ hπ₀ hsurj A.val (π₀ x) v = _
  rw [descendedValue_at_image, localPushforwardValue_apply_slots]

/-- Pulling the actual descended section back gives the prescribed upstairs tensor. -/
@[simp]
theorem localPullbackLM_desc (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀) :
    localPullbackLM π₀ (desc π₀ hπ₀ hsurj A) = A.val := by
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  rw [localPullbackLM_apply_slots, desc_apply_slots,
    ← hπ₀.mfderivToContinuousLinearEquiv_coe smooth_ne_zero x]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- Descent of the genuine pullback recovers the original downstairs tensor. -/
@[simp]
theorem desc_localPullbackLM
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    desc π₀ hπ₀ hsurj ⟨localPullbackLM π₀ A,
      localPullbackLM_mem_compatibleSubmodule π₀ hπ₀ A⟩ = A :=
  localPullbackLM_injective π₀ hπ₀ hsurj (localPullbackLM_desc π₀ hπ₀ hsurj _)

/-- The genuine image is precisely the compatible section submodule. -/
def compatiblePullbackLinearEquiv (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) ≃ₗ[ℝ] compatibleSubmodule π₀ hπ₀ where
  toFun A := ⟨localPullbackLM π₀ A, localPullbackLM_mem_compatibleSubmodule π₀ hπ₀ A⟩
  invFun := desc π₀ hπ₀ hsurj
  left_inv _ := localPullbackLM_injective π₀ hπ₀ hsurj
    (localPullbackLM_desc π₀ hπ₀ hsurj _)
  right_inv A := Subtype.ext (localPullbackLM_desc π₀ hπ₀ hsurj A)
  map_add' A B := Subtype.ext ((localPullbackLM π₀).map_add A B)
  map_smul' a A := Subtype.ext ((localPullbackLM π₀).map_smul a A)

omit [T2Space M] in
/-- The descended tensor agrees with actual pullback along any smooth local section. -/
theorem desc_eq_localPullbackValue_of_section
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀)
    (v : N → M) {U : Set N} (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ v U)
    (hsec : ∀ y ∈ U, π₀ (v y) = y) (y : N) (hy : y ∈ U) :
    desc π₀ hπ₀ hsurj A y = localPullbackValue v y (A.val (v y)) := by
  apply descendedValue_localSection π₀ hπ₀ hsurj A v y
    (hv.contMDiffAt (hU.mem_nhds hy))
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hsec z hz

/-- The compatible equivalence has exactly the actual pullback as its forward map. -/
theorem compatiblePullbackLinearEquiv_apply
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    (compatiblePullbackLinearEquiv π₀ hπ₀ hsurj A).val = localPullbackLM π₀ A := rfl

/-- The inverse compatible equivalence is the actual smooth descent construction. -/
theorem compatiblePullbackLinearEquiv_symm_apply
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀) :
    (compatiblePullbackLinearEquiv π₀ hπ₀ hsurj).symm A = desc π₀ hπ₀ hsurj A := rfl

/-- Every compatible smooth tensor has exactly one smooth downstairs realization. -/
theorem existsUnique_localPullbackLM_eq
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀) :
    ∃! B, localPullbackLM π₀ B = A.val :=
  ⟨desc π₀ hπ₀ hsurj A, localPullbackLM_desc π₀ hπ₀ hsurj A,
    fun _ hB => localPullbackLM_injective π₀ hπ₀ hsurj
      (hB.trans (localPullbackLM_desc π₀ hπ₀ hsurj A).symm)⟩

/-- Actual tensor sections invariant under every genuine deck transformation. -/
def deckInvariant (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) :
    Submodule ℝ (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) where
  carrier := {A | ∀ d : deck π₀,
    localPullbackLM (deck.diffeomorph hπ₀ d).toContMDiffMap A = A}
  zero_mem' _ := map_zero _
  add_mem' hA hB d := by rw [map_add, hA d, hB d]
  smul_mem' a A hA d := by rw [map_smul, hA d]

omit [T2Space N] in
/-- Every actual pullback is invariant under the entire genuine deck group. -/
theorem localPullbackLM_mem_deckInvariant
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPullbackLM π₀ A ∈ deckInvariant π₀ hπ₀ := by
  intro d
  rw [← localPullbackLM_comp]
  have hcomp : π₀.comp (deck.diffeomorph hπ₀ d).toContMDiffMap = π₀ := by
    ext x
    exact deck.proj_smul d x
  rw [hcomp]

omit [T2Space N] in
private theorem localPushforwardValue_eq_of_fiber_preserving
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hcomp : (π₀ : M → N) ∘ Φ = π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (hA : localPullbackLM Φ.toContMDiffMap A = A) (x : M) :
    congrFun hcomp x ▸ localPushforwardValue π₀ hπ₀ (Φ x) (A (Φ x)) =
      localPushforwardValue π₀ hπ₀ x (A x) := by
  let hmap : π₀ (Φ x) = π₀ x := congrFun hcomp x
  let D : TangentSpace 𝓘(ℝ, E) (Φ x) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (π₀ x) :=
    hmap ▸ hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero (Φ x)
  let B := hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x
  let C := Φ.mfderivToContinuousLinearEquiv smooth_ne_zero x
  have hchain := mfderiv_comp x
    (π₀.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp] at hchain
  have hDC (u : TangentSpace 𝓘(ℝ, E) x) : D (C u) = B u := by
    dsimp only [D, B, C]
    rw [cast_equiv_apply]
    change hmap ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (Φ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ x u
    exact cast_tangent_eq_of_heq hmap _ _
      (heq_of_eq (ContinuousLinearMap.ext_iff.mp hchain u).symm)
  have hinv (v : TangentSpace 𝓘(ℝ, E) (π₀ x)) : D.symm v = C (B.symm v) := by
    apply D.injective
    rw [D.apply_symm_apply, hDC, B.apply_symm_apply]
  apply tensor0SSpace_ext 2 (π₀ x)
  intro slots
  rw [cast_push_apply, localPushforwardValue_apply_slots]
  change A (Φ x) (fun j => D.symm (slots j)) = A x (fun j => B.symm (slots j))
  simp only [hinv]
  have h := congrArg (fun T => T x (fun j => B.symm (slots j))) hA
  rw [localPullbackLM_apply_slots] at h
  exact h

omit [T2Space N] in
/-- Genuine deck invariance implies actual inverse-tangent fiber compatibility. -/
theorem compatible_of_mem_deckInvariant
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hreg : deck.FiberTransitive π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (hA : A ∈ deckInvariant π₀ hπ₀) : tensorFiberCompatible π₀ hπ₀ A := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := hreg y x hxy.symm
  exact localPushforwardValue_eq_of_fiber_preserving π₀ hπ₀
    (deck.diffeomorph hπ₀ d) (funext (deck.proj_smul d)) A (hA d) y

omit [T2Space N] in
private theorem mem_deckInvariant_of_compatible
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (hA : tensorFiberCompatible π₀ hπ₀ A) : A ∈ deckInvariant π₀ hπ₀ := by
  intro d
  let Φ := deck.diffeomorph hπ₀ d
  have hcomp : (π₀ : M → N) ∘ Φ = π₀ := funext (deck.proj_smul d)
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro slots
  rw [localPullbackLM_apply_slots]
  let hmap : π₀ (Φ x) = π₀ x := congrFun hcomp x
  let D : TangentSpace 𝓘(ℝ, E) (Φ x) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (π₀ x) :=
    hmap ▸ hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero (Φ x)
  let B := hπ₀.mfderivToContinuousLinearEquiv smooth_ne_zero x
  have hchain := mfderiv_comp x
    (π₀.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp] at hchain
  have hinv (u : TangentSpace 𝓘(ℝ, E) x) :
      D.symm (B u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u := by
    apply D.symm_apply_eq.mpr
    dsimp only [D, B]
    rw [cast_equiv_apply]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ x u = hmap ▸
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u)
    exact (cast_tangent_eq_of_heq hmap _ _
      (heq_of_eq (ContinuousLinearMap.ext_iff.mp hchain u).symm)).symm
  have h := congrArg (fun T => T (fun j => B (slots j))) (hA (Φ x) x hmap)
  rw [cast_push_apply, localPushforwardValue_apply_slots] at h
  change A (Φ x) (fun j => D.symm (B (slots j))) =
    A x (fun j => B.symm (B (slots j))) at h
  have hslots : (fun j : Fin 2 => B.symm (B (slots j))) = slots := by
    funext j
    exact B.symm_apply_apply (slots j)
  rw [hslots] at h
  simp only [hinv] at h
  convert h using 1
  rfl

omit [T2Space N] in
/-- For a fiber-transitive local diffeomorphism, genuine deck invariance is exactly
fiber compatibility, even when the projection is not surjective. -/
theorem mem_deckInvariant_iff_compatible
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hreg : deck.FiberTransitive π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    A ∈ deckInvariant π₀ hπ₀ ↔ tensorFiberCompatible π₀ hπ₀ A :=
  ⟨compatible_of_mem_deckInvariant π₀ hπ₀ hreg A,
    mem_deckInvariant_of_compatible π₀ hπ₀ A⟩

/-- Pullback identifies all downstairs tensors with the actual invariant submodule. -/
def deckPullbackLinearEquiv
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) ≃ₗ[ℝ] deckInvariant π₀ hπ₀ where
  toFun A := ⟨localPullbackLM π₀ A, localPullbackLM_mem_deckInvariant π₀ hπ₀ A⟩
  invFun A := desc π₀ hπ₀ hsurj
    ⟨A.val, compatible_of_mem_deckInvariant π₀ hπ₀ hreg A.val A.property⟩
  left_inv _ := localPullbackLM_injective π₀ hπ₀ hsurj
    (localPullbackLM_desc π₀ hπ₀ hsurj _)
  right_inv _ := Subtype.ext (localPullbackLM_desc π₀ hπ₀ hsurj _)
  map_add' A B := Subtype.ext ((localPullbackLM π₀).map_add A B)
  map_smul' a A := Subtype.ext ((localPullbackLM π₀).map_smul a A)

/-- The invariant equivalence has precisely the actual section pullback as forward map. -/
theorem deckPullbackLinearEquiv_apply
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    (deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg A).val = localPullbackLM π₀ A := rfl

/-- The invariant inverse is literally the compatible smooth descent construction. -/
theorem deckPullbackLinearEquiv_symm_apply
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (A : deckInvariant π₀ hπ₀) :
    (deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg).symm A = desc π₀ hπ₀ hsurj
      ⟨A.val, compatible_of_mem_deckInvariant π₀ hπ₀ hreg A.val A.property⟩ := rfl

end SmoothTensorTopology
