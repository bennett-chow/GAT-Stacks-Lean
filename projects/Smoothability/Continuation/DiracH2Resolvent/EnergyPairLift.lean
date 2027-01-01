import Mathlib.Logic.Function.Basic

/-! Lift a genuine lower Dirac pair through a proved higher graph-domain result. -/
namespace Smoothability.DiracH2Resolvent

/-- Higher regularity preserves the actual opposite-operator equation of a lower pair. -/
theorem exists_lifted_pair {Z V W H K : Type*}
    (q : Z → V) (A : Z → W) (k : W → K) (D : V → K) (E : W → H)
    (hreg : ∀ u v, D u = k v → ∃ z, q z = u ∧ A z = v)
    (u : V) (f : H) (hpair : ∃ v, k v = D u ∧ E v = f) :
    ∃ z, q z = u ∧ E (A z) = f := by
  obtain ⟨v, hv, hEv⟩ := hpair
  obtain ⟨z, hqz, hAz⟩ := hreg u v hv.symm
  exact ⟨z, hqz, (congrArg E hAz).trans hEv⟩

/-- A faithfully retained first entry identifies the composite inclusion. -/
theorem exists_inclusion_of_first_entry {Z V H : Type*} {P : Z → Prop}
    (q : Z → V) (j : Z → H) (i : V → H) (u : V) (b : H)
    (hj : ∀ z, j z = i (q z)) (hi : i u = b)
    (hex : ∃ z, q z = u ∧ P z) : ∃ z, j z = b := by
  obtain ⟨z, hz, _⟩ := hex
  exact ⟨z, (hj z).trans ((congrArg i hz).trans hi)⟩

/-- Faithfulness of the first entry transports a property of a produced lift to any same lift. -/
theorem property_of_first_entry {Z V : Type*} (q : Z → V) (hq : Function.Injective q)
    (P : Z → Prop) (x : Z) (u : V) (hx : q x = u)
    (hex : ∃ z, q z = u ∧ P z) : P x := by
  obtain ⟨z, hz, hPz⟩ := hex
  exact (congrArg P (hq (hx.trans hz.symm))).mpr hPz

end Smoothability.DiracH2Resolvent
