import Mathlib.Logic.Function.Basic

/-! Logical composition of an existing weak-domain theorem
and an existing higher graph-domain theorem, with unchanged maps. -/
namespace Smoothability.DiracLocalGraph

/-- Compose genuine lower weak regularity with genuine higher graph regularity.
The higher inclusion is required to be the actual composite inclusion. -/
theorem higher_weak_domain_iff
    {Z V W H K : Type*} (P : H → K → Prop)
    (q : Z → V) (A : Z → W) (i : V → H) (k : W → K)
    (D : V → K) (J : Z → H)
    (hJ : ∀ z, J z = i (q z))
    (hweak : ∀ x y, P x y ↔ ∃ u, i u = x ∧ D u = y)
    (hgraph : ∀ u f, (∃ z, q z = u ∧ A z = f) ↔ D u = k f)
    (x : H) (f : W) :
    P x (k f) ↔ ∃ z, J z = x ∧ A z = f := by
  constructor
  · intro h
    obtain ⟨u, hiu, hDu⟩ := (hweak x (k f)).mp h
    obtain ⟨z, hqz, hAz⟩ := (hgraph u f).mpr hDu
    exact ⟨z, (hJ z).trans ((congrArg i hqz).trans hiu), hAz⟩
  · rintro ⟨z, hJz, hAz⟩
    exact (hweak x (k f)).mpr
      ⟨q z, (hJ z).symm.trans hJz, (hgraph (q z) f).mp ⟨z, rfl, hAz⟩⟩

/-- Faithfulness of the unchanged higher inclusion makes its weak representative unique. -/
theorem higher_weak_domain_existsUnique
    {Z H W : Type*} {P : Prop} (J : Z → H) (A : Z → W)
    (hJ : Function.Injective J) (x : H) (f : W)
    (hdom : P ↔ ∃ z, J z = x ∧ A z = f) (hP : P) :
    ∃! z, J z = x ∧ A z = f := by
  obtain ⟨z, hz⟩ := hdom.mp hP
  exact ⟨z, hz, fun z' hz' => hJ (hz'.1.trans hz.1.symm)⟩

end Smoothability.DiracLocalGraph
