import Smoothability.Topology.CechNervePoint
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! Recovering a continuous simplex in the original Čech nerve from one fixed chart tuple. -/
noncomputable section
open CategoryTheory Set TopologicalSpace
namespace Smoothability
universe u
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {n : ℕ}

/-- A connected parameter space has one fixed tuple of cover indices throughout a
continuous map into the original degree-n Čech space. -/
theorem cech_indices_eq_at (s : C(P, CechNerveSpace U n)) (i : Fin (n + 1)) (p q : P) :
    (cechNerveComponent U n i (s p)).1 = (cechNerveComponent U n i (s q)).1 := by
  have h : IsLocallyConstant (fun z : (Σ i, U i) => z.1) := fun t => isOpen_sigma_fst_preimage t
  have h' : IsLocallyConstant (fun z => (cechNerveComponent U n i (s z)).1) :=
    h.comp_continuous ((cechNerveComponent U n i).hom.continuous.comp s.continuous)
  exact h'.apply_eq_of_preconnectedSpace p q

/-- The ambient point of the simplex lies throughout the represented overlap. -/
def cechOverlapLift (s : C(P, CechNerveSpace U n)) (p : P) :
    C(P, ↥(cechOverlap (fun i => (U i : Set X))
      (fun i => (cechNerveComponent U n i (s p)).1))) :=
  ⟨fun q => ⟨cechNerveBase U n (s q), fun i => by
    change cechNerveBase U n (s q) ∈ U (cechNerveComponent U n i (s p)).1
    rw [← cech_indices_eq_at U s i q p]
    exact cechNerveBase_mem U n i (s q)⟩,
    ((cechNerveBase U n).hom.continuous.comp s.continuous).subtype_mk _⟩

theorem cechOverlap_congr_of_point {a b : Fin (n + 1) → ι} (hab : a = b)
    (x : cechOverlap (fun i => (U i : Set X)) a)
    (y : cechOverlap (fun i => (U i : Set X)) b) (hxy : x.1 = y.1) :
    cechOverlapToNerve U a x = cechOverlapToNerve U b y := by
  subst b
  exact congrArg _ (Subtype.ext hxy)

theorem cechOverlapLift_recover (s : C(P, CechNerveSpace U n)) (p : P) (q : P) :
    cechOverlapToNerve U (fun i => (cechNerveComponent U n i (s p)).1)
      (cechOverlapLift U s p q) = s q := by
  have h := funext (fun i => cech_indices_eq_at U s i p q)
  exact (cechOverlap_congr_of_point U h _ _ rfl).trans (cechOverlapToNerve_recover U n (s q))

end Smoothability
