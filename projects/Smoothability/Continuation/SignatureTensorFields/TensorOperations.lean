import Continuation.SignatureTensorFields.TensorFields
import Continuation.SignatureTensorFields.Permutation
import Continuation.SignatureCurvatureOperator.TensorProduct

/-! Original smooth tensor fields: TensorOperations constructions and proofs. -/

namespace DifferentialGeometry
namespace Tensor0SBundle
noncomputable section


open Bundle Set IsManifold ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable (n : WithTop ℕ∞)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I (n + 1) M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

variable {s q : ℕ}

noncomputable def Tensor0SField.domDomCongr {s s' : ℕ} (e : Fin s ≃ Fin s')
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField n s' (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) := by
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact MultilinearSection.domDomCongr (F := E) (E := TangentSpace I) (IB := I) n e α

@[simp]
theorem Tensor0SField.domDomCongr_apply {s s' : ℕ} (e : Fin s ≃ Fin s')
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M))
    (x : M) :
    Tensor0SField.domDomCongr n e α x = Tensor0SSpace.domDomCongr (α x) e := by
  apply tensor0SSpace_ext (I := I) s' x
  intro v
  change ContinuousMultilinearMap.domDomCongr e
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x (α x)) v = _
  rw [ContinuousMultilinearMap.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  simp only [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]

noncomputable def tensor0SFieldProduct
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M))
    (β : Tensor0SField n q (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField n (s + q) (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) := by
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact MultilinearSection.product (F := E) (E := TangentSpace I) (IB := I) n α β

@[simp]
theorem Tensor0SField.domDomCongr_zero {s s' : ℕ} (e : Fin s ≃ Fin s') :
    Tensor0SField.domDomCongr n e
        (0 : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) = 0 := by
  apply DFunLike.ext _ _
  intro x
  apply tensor0SSpace_ext (I := I) s' x
  intro v
  change Tensor0SSpace.eval
      (Tensor0SSpace.domDomCongr (0 : Tensor0SSpace s I x) e) v =
    Tensor0SSpace.eval (0 : Tensor0SSpace s' I x) v
  rw [Tensor0SSpace.eval_domDomCongr]
  simp

@[simp]
theorem Tensor0SField.domDomCongr_refl {s : ℕ}
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField.domDomCongr n (Equiv.refl (Fin s)) α = α := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold Tensor0SField.domDomCongr
  exact MultilinearSection.domDomCongr_refl n α

theorem Tensor0SField.domDomCongr_trans {s s' s'' : ℕ}
    (e₁ : Fin s ≃ Fin s') (e₂ : Fin s' ≃ Fin s'')
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField.domDomCongr n e₂ (Tensor0SField.domDomCongr n e₁ α) =
      Tensor0SField.domDomCongr n (e₁.trans e₂) α := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold Tensor0SField.domDomCongr
  exact MultilinearSection.domDomCongr_trans n e₁ e₂ α

theorem Tensor0SField.domDomCongr_add {s s' : ℕ} (e : Fin s ≃ Fin s')
    (α β : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField.domDomCongr n e (α + β) =
      Tensor0SField.domDomCongr n e α + Tensor0SField.domDomCongr n e β := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold Tensor0SField.domDomCongr
  exact MultilinearSection.domDomCongr_add n e α β

@[simp]
theorem tensor0SField_product_zero
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    tensor0SFieldProduct n α
        (0 : Tensor0SField n q (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) = 0 := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold tensor0SFieldProduct
  exact MultilinearSection.product_zero n α

theorem tensor0SField_product_add_left
    (α β : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M))
    (γ : Tensor0SField n q (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    tensor0SFieldProduct n (α + β) γ =
      tensor0SFieldProduct n α γ + tensor0SFieldProduct n β γ := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold tensor0SFieldProduct
  exact MultilinearSection.product_add_left n α β γ

theorem tensor0SField_product_domDomCongr_left {s' : ℕ} (e : Fin s ≃ Fin s')
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M))
    (β : Tensor0SField n q (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    tensor0SFieldProduct n (Tensor0SField.domDomCongr n e α) β =
      Tensor0SField.domDomCongr n
        (finSumFinEquiv.symm.trans
          ((Equiv.sumCongr e (Equiv.refl (Fin q))).trans finSumFinEquiv))
        (tensor0SFieldProduct n α β) := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  unfold tensor0SFieldProduct Tensor0SField.domDomCongr
  exact MultilinearSection.product_domDomCongr_left n e α β

theorem Tensor0SField.domDomCongr_id_of_valPres {s : ℕ} (e : Fin s ≃ Fin s)
    (he : ∀ i, ((e i : Fin s) : ℕ) = (i : ℕ))
    (α : Tensor0SField n s (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)) :
    Tensor0SField.domDomCongr n e α = α := by
  have hee : e = Equiv.refl (Fin s) := Equiv.ext fun i => Fin.ext (he i)
  subst e
  apply DFunLike.ext _ _
  intro x
  apply tensor0SSpace_ext (I := I) s x
  intro v
  change Tensor0SSpace.eval (Tensor0SSpace.domDomCongr (α x) (Equiv.refl (Fin s))) v =
    Tensor0SSpace.eval (α x) v
  rw [Tensor0SSpace.eval_domDomCongr]
  rfl

end
end Tensor0SBundle
end DifferentialGeometry
