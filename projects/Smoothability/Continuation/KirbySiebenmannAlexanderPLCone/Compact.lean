import Continuation.KirbySiebenmannAlexanderPLCone.Conical
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact supports give finite affine data for the actual whole-fiber cone. -/
noncomputable section
open Set TauCeti
namespace Smoothability.AlexanderScale
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- In an arbitrary finite-dimensional normed real model, a locally PL map on a
compact set has a finite affine presentation on that set, by genuine linear coordinates. -/
theorem piecewiseAffine_of_compact_model {s : Set V} {f : V → W} (hf : IsPLOn f s)
    (hs : IsCompact s) : IsPiecewiseAffineOn f s := by
  let e := (Module.finBasis ℝ V).equivFunL
  let A := e.toContinuousLinearMap.toContinuousAffineMap
  let B := e.symm.toContinuousLinearMap.toContinuousAffineMap
  have h₁ : MapsTo B (e '' s) s := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.symm_apply_apply x).symm ▸ hx
  have h₂ : IsPLOn (f ∘ B) (e '' s) := hf.comp (isPLOn_continuousAffineMap B _) h₁
  have h₃ := h₂.isPiecewiseAffineOn_of_isCompact (hs.image e.continuous)
  have h₄ := h₃.comp (isPiecewiseAffineOn_continuousAffineMap A s) (fun x hx => ⟨x, hx, rfl⟩)
  exact h₄.congr fun x _ => congrArg f (e.symm_apply_apply x).symm

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The original joint PL formula on all fiber vectors gives a joint PL extension on
the entire coned parameter domain when the change is supported inside a compact
polyhedral cut. The original map fixes the boundary of the cut as well. -/
theorem isPLOn_coneFiberEvaluation_of_compact_support {ι : Type*} [Finite ι]
    (s : Set A) (hs : IsCompact s) (f : A × E → E) (hf : IsPLOn f (s ×ˢ univ))
    (L : ι → E →L[ℝ] ℝ) (R : ℝ) (hK : IsCompact {v | ∀ i, L i v ≤ R})
    (hsep : ∀ v, (∀ i, L i v ≤ 0) → v = 0)
    (hfix : ∀ p ∈ s, ∀ v, (∃ i, R ≤ L i v) → f (p, v) = v) :
    IsPLOn (coneFiberEvaluation f) (coneFiberDomain (E := E) s) :=
  (piecewiseAffine_coneFiberEvaluation s f L R hsep
    (piecewiseAffine_of_compact_model (hf.mono (fun _ hx => ⟨hx.1, trivial⟩)) (hs.prod hK))
    hfix).isPLOn

end Smoothability.AlexanderScale
