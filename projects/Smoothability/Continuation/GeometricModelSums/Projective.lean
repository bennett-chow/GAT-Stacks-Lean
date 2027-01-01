import Continuation.GeometricModelSums.Model
import Smoothability.LinearAlgebra.BilinearForm.SignedDiagonal

/-! The actual oriented projective-plane sum with one plane for each prescribed diagonal unit. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
namespace Smoothability.Realization.OrientedFourModel

def projectiveSum : (n : ℕ) → (d : Fin n → ℤ) → (∀ i, IsUnit (d i)) → OrientedFourModel
  | 0, _, _ => sphere
  | 1, d, hd => projective (d 0) (hd 0)
  | n + 2, d, hd => sum (projective (d 0) (hd 0))
      (projectiveSum (n + 1) (Fin.tail d) (fun i => hd i.succ))

private def one_diagonal (d : Fin 1 → ℤ) : (integralLine (d 0)).IsometryEquiv
    (integralDiagonal d) where
  toLinearEquiv := (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  map_app' x y := by simp [integralDiagonal_apply]

private theorem projective_form (ε : ℤ) (hε : IsUnit ε) :
    Nonempty ((intersectionForm (projective ε hε).fundamental).IsometryEquiv (integralLine ε)) :=
  (projectivePlane_realizes_integralLine ε hε).choose_spec.2

/-- Its integral form in singular cohomology records the sign of each original plane. -/
theorem projectiveSum_intersection_form : ∀ (n : ℕ) (d : Fin n → ℤ) (hd : ∀ i, IsUnit (d i)),
    Nonempty ((intersectionForm (projectiveSum n d hd).fundamental).IsometryEquiv
      (integralDiagonal d))
  | 0, d, _ => by
    change Nonempty ((intersectionForm sphere.fundamental).IsometryEquiv (integralDiagonal d))
    let : Subsingleton (IntegralH2 sphere.carrier) := sphere4_integralH2_subsingleton
    refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩
    intro x y
    rw [show x = 0 from Subsingleton.elim _ _]
    simp
  | 1, d, hd => by
    obtain ⟨e⟩ := projective_form (d 0) (hd 0)
    exact ⟨e.trans (one_diagonal d)⟩
  | n + 2, d, hd => by
    rw [projectiveSum]
    let A := projective (d 0) (hd 0)
    let B := projectiveSum (n + 1) (Fin.tail d) (fun i => hd i.succ)
    obtain ⟨e⟩ := sum_intersection_isometry A B
    obtain ⟨eA⟩ := projective_form (d 0) (hd 0)
    obtain ⟨eB⟩ := projectiveSum_intersection_form (n + 1) (Fin.tail d) (fun i => hd i.succ)
    let : Module ℤ (IntegralH2 A.carrier × IntegralH2 B.carrier) := Prod.instModule
    let : Module ℤ (ℤ × (Fin (n + 1) → ℤ)) := Prod.instModule
    refine ⟨?_⟩
    simpa only [Fin.cons_self_tail] using
      (e.trans (eA.prodCongr eB)).trans (integralDiagonalConsIsometry (d 0) (Fin.tail d))

/-- The ordered list contains p projective planes with positive orientation and q with
opposite orientation. At p=q=0 it gives the four-sphere. -/
def signedProjectiveSum (p q : ℕ) : OrientedFourModel :=
  projectiveSum (p + q) (signedDiagonalWeights p q) (isUnit_signedDiagonalWeights p q)

theorem signedProjectiveSum_intersection_form (p q : ℕ) :
    Nonempty ((intersectionForm (signedProjectiveSum p q).fundamental).IsometryEquiv
      (integralSignedDiagonal p q)) :=
  projectiveSum_intersection_form _ _ _

end Smoothability.Realization.OrientedFourModel
