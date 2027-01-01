import Continuation.KirbySiebenmannAlexanderPLCone.All

/-! Coning a joint PL family on a real line fiber, with identity outside its compact interval. -/
noncomputable section
open Set TauCeti Smoothability.AlexanderScale
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

example (s : Set A) (hs : IsCompact s) (f : A × ℝ → ℝ) (hf : IsPLOn f (s ×ˢ univ))
    (R : ℝ) (hfix : ∀ p ∈ s, ∀ v, R ≤ |v| → f (p, v) = v) :
    IsPLOn (coneFiberEvaluation f) (coneFiberDomain (E := ℝ) s) := by
  let L : Bool → ℝ →L[ℝ] ℝ
    | false => ContinuousLinearMap.id ℝ ℝ
    | true => -ContinuousLinearMap.id ℝ ℝ
  have hK : {v | ∀ i, L i v ≤ R} = Icc (-R) R := by
    ext v
    change (∀ i, L i v ≤ R) ↔ -R ≤ v ∧ v ≤ R
    constructor
    · intro h
      exact ⟨neg_le.mp (h true), h false⟩
    · rintro ⟨hl, hr⟩ (_ | _)
      · exact hr
      · exact neg_le.mpr hl
  apply isPLOn_coneFiberEvaluation_of_compact_support s hs f hf L R (hK ▸ isCompact_Icc)
  · intro v hv
    apply le_antisymm (hv false)
    exact neg_nonpos.mp (show -v ≤ 0 from hv true)
  · rintro p hp v ⟨i, hi⟩
    apply hfix p hp v
    cases i with
    | false => exact hi.trans (le_abs_self _)
    | true => exact hi.trans (neg_le_abs _)
