import Continuation.DeterminantComparison.Topology.SSetCohomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CapProduct

/-! The original front and back face product of real simplicial cochains. -/
noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

/-! ### The Alexander–Whitney cup product of simplicial cochains -/

section SSetCup

variable {X : SSet.{u}}

/-- The `a`-dimensional sub-simplex of an `N`-simplex on the vertices `s, …, s + a`
(for `s + a ≤ N`); `ssetSub σ 0 p _` is the front `p`-face and `ssetSub σ p q _` the back
`q`-face of a `(p + q)`-simplex. -/
def ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a ≤ N) : X _⦋a⦌ :=
  X.map (SimplexCategory.subinterval s a h).op σ

/-- The Alexander–Whitney cup product of a `p`-cochain and a `q`-cochain, with values on
`N`-simplices for `N = p + q`: `σ ↦ f (front p-face of σ) * g (back q-face of σ)`. -/
def ssetCupTo (N : ℕ) {p q : ℕ} (hN : p + q = N) :
    SSetCochain X p →ₗ[ℝ] SSetCochain X q →ₗ[ℝ] SSetCochain X N :=
  LinearMap.mk₂ ℝ (fun f g σ => f (ssetSub σ 0 p (by omega)) * g (ssetSub σ p q (by omega)))
    (fun f₁ f₂ g => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun f g₁ g₂ => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

theorem ssetCupTo_apply (N : ℕ) {p q : ℕ} (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) (σ : X _⦋N⦌) :
    ssetCupTo N hN f g σ = f (ssetSub σ 0 p (by omega)) * g (ssetSub σ p q (by omega)) :=
  rfl

end SSetCup
end IndexTheory.DeRham
