import RicciFlow.CheegerNaber2015.CodimensionTwo.CoordinateDirichlet.AffineEnergy

/-! Record a sharper lower bound on the actual Dirichlet disk. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

def EllipticCoeff.withCoercivity {Ω : Set (Euc d)} (A : EllipticCoeff d Ω) (l : ℝ) (hl : 0 < l)
    (h : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, l * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (A.a x) ξ⟫) :
    EllipticCoeff d Ω where
  a := A.a
  lam := l
  Λ := max l A.Λ
  measurable_comp := A.measurable_comp
  hlam := hl
  hΛ := le_max_left _ _
  coercive := h
  coercive_inv := by
    filter_upwards [A.coercive_inv] with x hx
    intro ξ
    exact (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (A.Λ_pos.trans_le (le_max_right l A.Λ)) A.Λ_pos).mpr (le_max_right _ _))
      (sq_nonneg _)).trans (hx ξ)

end DeGiorgi
