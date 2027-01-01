import Continuation.DiracWeakDomain.Analysis.ClosedRange

/-! A concrete nonzero weak-domain instance with the actual identity maps. -/
noncomputable section
namespace Smoothability.DiracWeakDomainConsumer

private theorem id_closed :
    IsClosed ((ContinuousLinearMap.id ℂ ℂ).range : Set ℂ) := by
  simp

private theorem id_kernel (z : ℂ)
    (h : ∀ v : ℂ, inner ℂ ((ContinuousLinearMap.id ℂ ℂ) v) z = 0) :
    ∃ k : ℂ, (ContinuousLinearMap.id ℂ ℂ) k = z ∧
      (ContinuousLinearMap.id ℂ ℂ) k = 0 := by
  have hz : z = 0 := inner_self_eq_zero.mp (h z)
  exact ⟨z, rfl, hz⟩

/-- A nonzero weak pair has its unique original-domain representative. -/
theorem identity_weak_pair_one :
    ∃! u : ℂ, (ContinuousLinearMap.id ℂ ℂ) u = 1 ∧
      (ContinuousLinearMap.id ℂ ℂ) u = 1 :=
  DiracWeakDomain.weak_domain_existsUnique_of_closed_range
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ) id_closed
    (fun _ _ => rfl) id_kernel Function.injective_id 1 1 (fun _ => rfl)
end Smoothability.DiracWeakDomainConsumer
