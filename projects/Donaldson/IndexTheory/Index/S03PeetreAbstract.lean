import Mathlib.Data.SetLike.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linter

/-!
# S03 Peetre steps: abstract shape lemmas

* `peetre_weaken`: from Codex's two-chirality Peetre lift statement
  (`∃ K ≥ 0, (∀ u f, (u, i f) ∈ Γ → ∃! v, j v = u ∧ R v f ∧ ‖v‖ ≤ K (‖f‖ + ‖u‖)) ∧ _`) keep the
  first chirality, the existence and the norm bound.
* `graph_combine`: the reference weak graph contains `(u, d - w)` when the perturbed graph
  `tG β` contains `(u, d)` through an H1 lift, and `w` is the perturbation `pV β u`.
-/
namespace IndexTheory.Index.S03Peetre

/-- Keep the first chirality, existence and the norm bound of a Peetre lift statement. -/
theorem peetre_weaken {U G F P S : Type*} {_ : SetLike S (U × G)} {_ : Norm U} {_ : Norm F}
    {_ : Norm P} {Γ : S} {i : F → G} {j : P → U} {R : P → F → Prop} {Rest : Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ (∀ (u : U) (f : F), (u, i f) ∈ Γ →
      ∃! v : P, j v = u ∧ R v f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) ∧ Rest) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : U) (f : F), (u, i f) ∈ Γ →
      ∃ v : P, j v = u ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  obtain ⟨K, hK, hp, -⟩ := h
  exact ⟨K, hK, fun u f huf => (hp u f huf).exists.imp fun v hv => ⟨hv.1, hv.2.2⟩⟩

/-- Combine the H1 description and the reference description of a perturbed weak graph. -/
theorem graph_combine {B U G V : Type*} [AddGroup G] (tG : B → U → G → Prop) (rG : U → G → Prop)
    (pV : B → U → G) (D : B → V → G) (i : V → U)
    (hA : ∀ β u f, tG β u f ↔ rG u (f - pV β u))
    (hB : ∀ β u f, tG β u f ↔ ∃ v, i v = u ∧ D β v = f)
    (β : B) (v : V) (u : U) (d w : G) (hu : i v = u) (hd : d = D β v) (hw : pV β u = w) :
    rG u (d - w) := by
  have h := (hA β u d).mp ((hB β u d).mpr ⟨v, hu, hd.symm⟩)
  rwa [hw] at h

end IndexTheory.Index.S03Peetre
#lint- only unusedArguments simpNF checkType synTaut
