import Continuation.DiracWeakDomain.Analysis.ClosedRange
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The actual Hilbert-space realization of a faithful H1 graph operator. -/
noncomputable section
namespace Smoothability.DiracWeakDomain
variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Realize D on the actual range of the faithful inclusion J, with the ambient
Hilbert topology. Its value at J u is D u. -/
def realizedOperator (J D : V →L[𝕜] H) (hJ : Function.Injective J) : H →ₗ.[𝕜] H where
  domain := J.range
  toFun := D.toLinearMap.comp (LinearEquiv.ofInjective J.toLinearMap hJ).symm.toLinearMap

/-- The domain is the actual inclusion range, not an abstract copy of V. -/
theorem realizedOperator_domain (J D : V →L[𝕜] H) (hJ : Function.Injective J) :
    (realizedOperator J D hJ).domain = J.range := rfl

/-- The Hilbert realization retains the original value on every domain vector. -/
theorem realizedOperator_apply (J D : V →L[𝕜] H) (hJ : Function.Injective J) (v : V) :
    realizedOperator J D hJ ⟨J v, ⟨v, rfl⟩⟩ = D v := by
  change D ((LinearEquiv.ofInjective J.toLinearMap hJ).symm
    (LinearEquiv.ofInjective J.toLinearMap hJ v)) = D v
  rw [LinearEquiv.symm_apply_apply]

/-- Completed Green is formal symmetry of precisely this actual-domain realization. -/
theorem realizedOperator_isFormalAdjoint (J D : V →L[𝕜] H) (hJ : Function.Injective J)
    (hgreen : ∀ u v, inner 𝕜 (D u) (J v) = inner 𝕜 (J u) (D v)) :
    (realizedOperator J D hJ).IsFormalAdjoint (realizedOperator J D hJ) := by
  rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
  change inner 𝕜 (realizedOperator J D hJ ⟨J u, ⟨u, rfl⟩⟩) (J v) =
    inner 𝕜 (J u) (realizedOperator J D hJ ⟨J v, ⟨v, rfl⟩⟩)
  rw [realizedOperator_apply, realizedOperator_apply]
  exact hgreen u v

variable [CompleteSpace H]

/-- Maximal weak-domain identification and density prove self-adjointness for
this exact partial operator with the actual inclusion-range domain. -/
theorem realizedOperator_isSelfAdjoint (J D : V →L[𝕜] H) (hJ : Function.Injective J)
    (hdense : DenseRange J)
    (hgreen : ∀ u v, inner 𝕜 (D u) (J v) = inner 𝕜 (J u) (D v))
    (hdom : ∀ x y, (∀ v, inner 𝕜 (D v) x = inner 𝕜 (J v) y) →
      ∃ u, J u = x ∧ D u = y) :
    IsSelfAdjoint (realizedOperator J D hJ) := by
  have hd : Dense ((realizedOperator J D hJ).domain : Set H) := hdense
  have hs := realizedOperator_isFormalAdjoint J D hJ hgreen
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hs.le_adjoint hd)
  apply LinearPMap.le_of_eqLocus_ge
  intro x hx
  let X : (realizedOperator J D hJ).adjoint.domain := ⟨x, hx⟩
  have hw : ∀ v, inner 𝕜 (D v) x =
      inner 𝕜 (J v) ((realizedOperator J D hJ).adjoint X) := by
    intro v
    have he := (LinearPMap.adjoint_isFormalAdjoint hd).symm
      (⟨J v, ⟨v, rfl⟩⟩ : (realizedOperator J D hJ).domain) X
    simpa only [realizedOperator_apply] using he
  obtain ⟨u, hJu, hDu⟩ := hdom x ((realizedOperator J D hJ).adjoint X) hw
  subst x
  refine ⟨hx, ⟨u, rfl⟩, ?_⟩
  change (realizedOperator J D hJ).adjoint X =
    realizedOperator J D hJ ⟨J u, ⟨u, rfl⟩⟩
  rw [realizedOperator_apply]
  exact hDu.symm
end Smoothability.DiracWeakDomain
