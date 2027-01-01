import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel

/-! Weak-domain identification from closed range and homogeneous regularity. -/

noncomputable section

namespace Smoothability.DiracWeakDomain

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Closed range and homogeneous weak-kernel reconstruction promote the completed
Green identity to maximal weak-domain identification. The reconstruction input
only concerns vectors annihilating the range; it does not assume the conclusion. -/
theorem weak_domain_iff_of_closed_range
    (J D : V →L[𝕜] H)
    (hclosed : IsClosed (D.range : Set H))
    (hgreen : ∀ u v, inner 𝕜 (D u) (J v) = inner 𝕜 (J u) (D v))
    (hkernel : ∀ z : H, (∀ v : V, inner 𝕜 (D v) z = 0) →
      ∃ k : V, J k = z ∧ D k = 0)
    (x y : H) :
    (∀ v : V, inner 𝕜 (D v) x = inner 𝕜 (J v) y) ↔
      ∃ u : V, J u = x ∧ D u = y := by
  constructor
  · intro hweak
    have hyorth : y ∈ D.rangeᗮᗮ := by
      intro z hz
      obtain ⟨k, hJk, hDk⟩ := hkernel z (fun v => hz (D v) ⟨v, rfl⟩)
      have hk := hweak k
      rw [hDk, inner_zero_left, hJk] at hk
      exact hk.symm
    have hyrange : y ∈ D.range := by
      simpa only [D.range.orthogonal_orthogonal_eq_closure,
        hclosed.submodule_topologicalClosure_eq] using hyorth
    obtain ⟨u, hDu⟩ := hyrange
    change D u = y at hDu
    have hres : ∀ v : V, inner 𝕜 (D v) (x - J u) = 0 := by
      intro v
      rw [inner_sub_right, hweak v, hgreen v u, hDu, sub_self]
    obtain ⟨k, hJk, hDk⟩ := hkernel (x - J u) hres
    refine ⟨u + k, ?_, ?_⟩
    · rw [map_add, hJk]
      abel
    · rw [map_add, hDu, hDk, add_zero]
  · rintro ⟨u, rfl, rfl⟩ v
    exact hgreen v u

/-- Faithfulness of the actual inclusion makes this representative unique. -/
theorem weak_domain_existsUnique_of_closed_range
    (J D : V →L[𝕜] H)
    (hclosed : IsClosed (D.range : Set H))
    (hgreen : ∀ u v, inner 𝕜 (D u) (J v) = inner 𝕜 (J u) (D v))
    (hkernel : ∀ z : H, (∀ v : V, inner 𝕜 (D v) z = 0) →
      ∃ k : V, J k = z ∧ D k = 0)
    (hJ : Function.Injective J)
    (x y : H)
    (hweak : ∀ v : V, inner 𝕜 (D v) x = inner 𝕜 (J v) y) :
    ∃! u : V, J u = x ∧ D u = y := by
  obtain ⟨u, hJu, hDu⟩ :=
    (weak_domain_iff_of_closed_range J D hclosed hgreen hkernel x y).mp hweak
  refine ⟨u, ⟨hJu, hDu⟩, ?_⟩
  intro v hv
  exact hJ (hv.1.trans hJu.symm)

end Smoothability.DiracWeakDomain
