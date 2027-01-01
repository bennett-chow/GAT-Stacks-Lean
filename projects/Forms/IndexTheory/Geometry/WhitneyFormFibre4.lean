import IndexTheory.Geometry.WhitneyFormSection
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# The Whitney fibre of four-dimensional forms

The wedge with a covector as a continuous linear map in Whitney coordinates, and the fibre
`Λ⁰ × ⋯ × Λ⁴` of all form degrees with its projections.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Whitney fibres of four-dimensional forms and the wedge with a covector (APS step A2.4(a)) -/

namespace Whitney

section WedgeCoord

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The wedge `θ ∧ β = uncurryFin (θ.smulRight β)` with a fixed covector `θ`, as a continuous
linear map in `β`. -/
def wedgeCoord (k : ℕ) (θ : V →L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ →L[ℝ] V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.uncurryFinCLM (𝕜 := ℝ) (E := V) (F := ℝ) (n := k)).comp
    (ContinuousLinearMap.smulRightL ℝ V (V [⋀^Fin k]→L[ℝ] ℝ) θ)

theorem wedgeCoord_apply (k : ℕ) (θ : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCoord k θ β = ContinuousAlternatingMap.uncurryFin (θ.smulRight β) := rfl

theorem continuous_wedgeCoord (k : ℕ) : Continuous (wedgeCoord (V := V) k) :=
  ((ContinuousLinearMap.compL ℝ (V [⋀^Fin k]→L[ℝ] ℝ) (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)
    (V [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (ContinuousAlternatingMap.uncurryFinCLM (𝕜 := ℝ) (E := V) (F := ℝ) (n := k))).comp
    (ContinuousLinearMap.smulRightL ℝ V (V [⋀^Fin k]→L[ℝ] ℝ))).continuous

end WedgeCoord

/-- The Whitney model fibre of all forms on a four-manifold: `Λ⁰ V* × Λ¹ V* × Λ² V* × Λ³ V* × Λ⁴ V*`. -/
def FormFibre4 (n : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)

instance (n : ℕ) : NormedAddCommGroup (FormFibre4 n) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

instance (n : ℕ) : NormedSpace ℝ (FormFibre4 n) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

namespace FormFibre4

variable {n : ℕ}

/-- Building an element of `FormFibre4 n` from its five components. -/
def mk (a₀ : EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) (a₁ : EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) (a₃ : EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)
    (a₄ : EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) : FormFibre4 n :=
  (a₀, a₁, a₂, a₃, a₄)

/-- Building a continuous linear map into `FormFibre4 n` from its five components. -/
def mkL {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A₀ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)
    (A₁ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A₂ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)
    (A₃ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)
    (A₄ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) : Z →L[ℝ] FormFibre4 n :=
  A₀.prod (A₁.prod (A₂.prod (A₃.prod A₄)))

theorem mkL_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A₀ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)
    (A₁ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A₂ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)
    (A₃ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)
    (A₄ : Z →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) (z : Z) :
    mkL A₀ A₁ A₂ A₃ A₄ z = mk (A₀ z) (A₁ z) (A₂ z) (A₃ z) (A₄ z) := rfl

/-- Projections of `FormFibre4 n`. -/
def pr₀ : FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ _ _
def pr₁ : FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def pr₂ : FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))
def pr₃ : FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem pr₀_mk (a₀ a₁ a₂ a₃ a₄) : pr₀ (mk (n := n) a₀ a₁ a₂ a₃ a₄) = a₀ := rfl
theorem pr₁_mk (a₀ a₁ a₂ a₃ a₄) : pr₁ (mk (n := n) a₀ a₁ a₂ a₃ a₄) = a₁ := rfl
theorem pr₂_mk (a₀ a₁ a₂ a₃ a₄) : pr₂ (mk (n := n) a₀ a₁ a₂ a₃ a₄) = a₂ := rfl
theorem pr₃_mk (a₀ a₁ a₂ a₃ a₄) : pr₃ (mk (n := n) a₀ a₁ a₂ a₃ a₄) = a₃ := rfl

end FormFibre4

end Whitney

/-- Alternating four-forms on a three-dimensional space vanish. -/
theorem alternating_four_eq_zero_of_three
    (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 4]→L[ℝ] ℝ) : β = 0 := by
  ext v
  have hli : ¬ LinearIndependent ℝ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
  exact β.toAlternatingMap.map_linearDependent v hli

end IndexTheory
