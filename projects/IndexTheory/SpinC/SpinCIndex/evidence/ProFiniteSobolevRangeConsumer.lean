import SpinCIndex.evidence.ProClosedGraphLiftConsumer

/-! Qualitative finite Sobolev gains for a paired first-order system.
The original H4 space is Banach and faithfully included, so three range
gains give a bounded squared-resolvent lift by the closed graph theorem. -/

noncomputable section
namespace IndexTheory.SpinCIndex.ProFiniteSobolevRangeConsumer

variable {H H' V V' W₂ W₃ W₄ : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H']
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
  [NormedAddCommGroup W₃] [NormedSpace ℂ W₃]
  [NormedAddCommGroup W₄] [NormedSpace ℂ W₄] [CompleteSpace W₄]

/-- Three genuine first-order regularity gains, with no numerical estimates
as inputs, give the unique bounded lift of the original resolvent square. -/
theorem exists_unique_squared_resolvent_lift_of_range_gains
    (i : V →L[ℂ] H) (j : V' →L[ℂ] H')
    (D : V →L[ℂ] H') (D' : V' →L[ℂ] H) (S : H →L[ℂ] V)
    (J₂ : W₂ →L[ℂ] H) (J₃ : W₃ →L[ℂ] H') (J₄ : W₄ →L[ℂ] H)
    (hJ₄ : Function.Injective J₄)
    (G : H → H' → Prop) (G' : H' → H → Prop)
    (hgraph : ∀ u, G (i u) (D u)) (hgraph' : ∀ v, G' (j v) (D' v))
    (hpair : ∀ f, ∃ v : V', j v = D (S f) ∧ D' v = f - i (S f))
    (hgain₂ : ∀ (u : H) (v : V'), G u (j v) → ∃ w : W₂, J₂ w = u)
    (hgain₃ : ∀ (u : H') (v : W₂), G' u (J₂ v) → ∃ w : W₃, J₃ w = u)
    (hgain₄ : ∀ (u : H) (v : W₃), G u (J₃ v) → ∃ w : W₄, J₄ w = u) :
    ∃! Q : H →L[ℂ] W₄, J₄.comp Q = (i.comp S).comp (i.comp S) := by
  let R := i.comp S
  have htwo (f : H) : ∃ w : W₂, J₂ w = R f := by
    obtain ⟨v, hv, _⟩ := hpair f
    exact hgain₂ (R f) v (hv ▸ hgraph (S f))
  apply ProClosedGraphLiftConsumer.exists_unique_continuous_lift J₄ (R.comp R) hJ₄
  intro f
  obtain ⟨w₂, hw₂⟩ := htwo (f - R f)
  have hw₂' : J₂ w₂ = R f - R (R f) := by simpa only [map_sub] using hw₂
  obtain ⟨v, hv, hv'⟩ := hpair (R f)
  have hg₃ : G' (D (S (R f))) (J₂ w₂) := by
    rw [hw₂']
    exact hv ▸ hv' ▸ hgraph' v
  obtain ⟨w₃, hw₃⟩ := hgain₃ (D (S (R f))) w₂ hg₃
  exact hgain₄ (R (R f)) w₃ (hw₃ ▸ hgraph (S (R f)))

#check @exists_unique_squared_resolvent_lift_of_range_gains
#print axioms exists_unique_squared_resolvent_lift_of_range_gains

end IndexTheory.SpinCIndex.ProFiniteSobolevRangeConsumer
