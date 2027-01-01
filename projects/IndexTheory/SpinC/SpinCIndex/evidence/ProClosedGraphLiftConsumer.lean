import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.Basic

/-! Bounded lifting through a faithful continuous inclusion of a Banach
space. The closed graph theorem supplies continuity from actual range
containment; no bound is assumed for the chosen representatives. -/

noncomputable section
namespace IndexTheory.SpinCIndex.ProClosedGraphLiftConsumer

variable {H W : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- A continuous operator whose image lies in a faithfully embedded Banach
space has a unique continuous linear lift into that same space. -/
theorem exists_unique_continuous_lift
    (J : W →L[ℂ] H) (R : H →L[ℂ] H) (hJ : Function.Injective J)
    (hrange : ∀ x, ∃ w, J w = R x) :
    ∃! Q : H →L[ℂ] W, J.comp Q = R := by
  let q : H → W := fun x => Classical.choose (hrange x)
  have hq (x : H) : J (q x) = R x := Classical.choose_spec (hrange x)
  let L : H →ₗ[ℂ] W :=
    { toFun := q
      map_add' := fun x y => hJ (by rw [map_add, hq, hq, hq, map_add])
      map_smul' := fun z x => hJ (by rw [map_smul, hq, hq, map_smul]; rfl) }
  have hclosed : IsClosed (L.graph : Set (H × W)) := by
    have he : (L.graph : Set (H × W)) = {p | J p.2 = R p.1} := by
      ext p
      change p.2 = q p.1 ↔ J p.2 = R p.1
      rw [← hq p.1]
      exact ⟨congrArg J, fun h => hJ h⟩
    rw [he]
    exact isClosed_eq (J.continuous.comp continuous_snd) (R.continuous.comp continuous_fst)
  let Q := ContinuousLinearMap.ofIsClosedGraph hclosed
  have hQ : J.comp Q = R := by ext x; exact hq x
  refine ⟨Q, hQ, ?_⟩
  intro Q' hQ'
  ext x
  apply hJ
  exact congrArg (fun T : H →L[ℂ] H => T x) (hQ'.trans hQ.symm)

#check @exists_unique_continuous_lift
#print axioms exists_unique_continuous_lift

end IndexTheory.SpinCIndex.ProClosedGraphLiftConsumer
