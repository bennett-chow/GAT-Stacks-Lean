import Continuation.KirbySiebenmannHomogeneousBar.Homogeneous

/-! Actual left cosets of diagonal right multiplication on the homogeneous simplex tuples. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {A : Type u} [Group A]

/-- The subgroup acting by constant right multiplication on the whole tuple. -/
def homogeneousRightSubgroup (N : ℕ) (H : Subgroup A) : Subgroup (Fin (N + 1) → A) :=
  H.map (MonoidHom.pi fun _ => MonoidHom.id A)

/-- Equality of cosets is right multiplication in every coordinate by one identical
element of the original subgroup. -/
theorem homogeneous_orbit_eq_iff (N : ℕ) (H : Subgroup A) (a b : Fin (N + 1) → A) :
    QuotientGroup.mk (s := homogeneousRightSubgroup N H) a = QuotientGroup.mk b ↔
      ∃ h ∈ H, ∀ i, b i = a i * h := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun i => ?_⟩
    have hi : (a i)⁻¹ * b i = g := (congrFun he i).symm
    exact inv_mul_eq_iff_eq_mul.mp hi
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, funext fun i => ?_⟩
    change g = (a i)⁻¹ * b i
    rw [he, inv_mul_cancel_left]

variable (G : SimplicialObject GrpCat.{u}) (H : ∀ n, Subgroup (G.obj n))
  (hH : ∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : G.obj n), g ∈ H n → G.map f g ∈ H m)

private def homogeneousOrbitMap {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (Fin (n.unop.len + 1) → G.obj n) ⧸ homogeneousRightSubgroup n.unop.len (H n) →
      (Fin (m.unop.len + 1) → G.obj m) ⧸ homogeneousRightSubgroup m.unop.len (H m) :=
  Quotient.map' (fun a i => G.map f (a (f.unop.toOrderHom i))) fun a b h => by
    obtain ⟨g, hg, he⟩ := (homogeneous_orbit_eq_iff n.unop.len (H n) a b).mp (Quotient.sound' h)
    apply Quotient.exact'
    apply (homogeneous_orbit_eq_iff m.unop.len (H m) _ _).mpr
    refine ⟨G.map f g, hH f g hg, fun i => ?_⟩
    rw [he, (G.map f).hom.map_mul]

/-- The honest degreewise homogeneous orbit simplicial set. Its objects are Mathlib
left cosets of the diagonal subgroup, without any normality assumption. -/
def homogeneousOrbitSSet : SSet.{u} where
  obj n := (Fin (n.unop.len + 1) → G.obj n) ⧸ homogeneousRightSubgroup n.unop.len (H n)
  map f := ↾(homogeneousOrbitMap G H hH f)
  map_id n := by
    ext q
    refine QuotientGroup.induction_on q fun a => ?_
    exact congrArg (QuotientGroup.mk (s := homogeneousRightSubgroup n.unop.len (H n)))
      (congrArg (fun h : (homogeneousGroup G).obj n ⟶ (homogeneousGroup G).obj n => h a)
        ((homogeneousGroup G).map_id n))
  map_comp f g := by
    ext q
    refine QuotientGroup.induction_on q fun a => ?_
    exact congrArg QuotientGroup.mk
      (congrArg (fun h : (homogeneousGroup G).obj _ ⟶ (homogeneousGroup G).obj _ => h a)
        ((homogeneousGroup G).map_comp f g))

/-- The canonical simplicial orbit projection uses the actual original homogeneous tuple. -/
def homogeneousOrbitProjection : homogeneousEG G ⟶ homogeneousOrbitSSet G H hH where
  app n := ↾(QuotientGroup.mk (s := homogeneousRightSubgroup n.unop.len (H n)))
  naturality _ _ _ := by ext; rfl

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- EG/H for the original TOP parameter families and their actual joint PL subgroup. -/
def topHomogeneousPLOrbits : SSet :=
  homogeneousOrbitSSet (simplicial F) (fun n => simplexPLSubgroup F n.unop)
    (fun f _ h => simplexPullback_mem_plSubgroup F f.unop h)

/-- EG/G for the same TOP families and the full right action. -/
def topHomogeneousOrbits : SSet :=
  homogeneousOrbitSSet (simplicial F) (fun _ => ⊤) (fun _ _ _ => trivial)

end Smoothability.TopologicalHomeomorphismFamily
