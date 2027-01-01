import Continuation.KirbySiebenmannHomogeneousBar.Comparison

/-! The common paired-frame model for the original PL homogeneous comparison. -/
noncomputable section
open CategoryTheory MonoidalCategory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "T[" n "]" => TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F
local notation "H[" n "]" => simplexPLSubgroup F n

/-- On a TOP tuple c and the orbit of a PL tuple b, take the original PL orbit
of the TOP tuple (cᵢ bᵢ). Changing b by one common right multiplier does the same
to this output. -/
def multiplyPLFrame (n : SimplexCategory) (c : Fin (n.len + 1) → T[n])
    (q : (homogeneousFullOrbits (plSimplicial F)).obj (op n)) :
    (topHomogeneousPLOrbits F).obj (op n) :=
  Quotient.liftOn' q (fun b : Fin (n.len + 1) → H[n] =>
    QuotientGroup.mk (s := homogeneousRightSubgroup n.len H[n]) (fun i => c i * (b i).val))
    (fun a b h => by
      obtain ⟨g, _, hg⟩ := (homogeneous_orbit_eq_iff n.len (⊤ : Subgroup H[n]) a b).mp
        (Quotient.sound' h)
      exact (homogeneous_orbit_eq_iff _ H[n] _ _).mpr ⟨g.val, g.property, fun i => by
        change c i * (b i).val = (c i * (a i).val) * g.val
        exact (congrArg (fun z : H[n] => c i * z.val) (hg i)).trans
          (mul_assoc (c i) (a i).val g.val).symm⟩)

/-- The common frame space in invariant coordinates (aᵢ bᵢ⁻¹,[b]). Its second
coordinate is the original PL bar orbit; the first is a genuine homogeneous TOP tuple. -/
abbrev joinedFrameSpace : SSet :=
  homogeneousEG (simplicial F) ⊗ homogeneousFullOrbits (plSimplicial F)

/-- Recover the original TOP tuple up to common PL right multiplication from the
invariant coordinates in the paired-frame space. -/
def joinedFrameProjection : joinedFrameSpace F ⟶ topHomogeneousPLOrbits F where
  app n := ↾fun z => multiplyPLFrame F n.unop z.1 z.2
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    rintro ⟨c, q⟩
    refine QuotientGroup.induction_on q fun b => ?_
    apply congrArg (QuotientGroup.mk (s := homogeneousRightSubgroup m.unop.len H[m.unop]))
    funext i
    exact ((pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom).map_mul _ _).symm

/-- The coordinate of an arbitrary PL tuple b over a given TOP frame a. -/
def joinedFrameCoordinate (n : SimplexCategory) (a : Fin (n.len + 1) → T[n])
    (b : Fin (n.len + 1) → H[n]) : (joinedFrameSpace F).obj (op n) :=
  (fun i => a i * (b i).val⁻¹,
    QuotientGroup.mk (s := homogeneousRightSubgroup n.len (⊤ : Subgroup H[n])) b)

theorem joinedFrameCoordinate_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (a : (homogeneousEG (simplicial F)).obj n) (b : (homogeneousEG (plSimplicial F)).obj n) :
    (joinedFrameSpace F).map f (joinedFrameCoordinate F n.unop a b) =
      joinedFrameCoordinate F m.unop ((homogeneousEG (simplicial F)).map f a)
        ((homogeneousEG (plSimplicial F)).map f b) := by
  apply Prod.ext
  · funext i
    let h := pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom
    let x : T[n.unop] := a (f.unop.toOrderHom i)
    let y : T[n.unop] := (b (f.unop.toOrderHom i)).val
    exact (h.map_mul x y⁻¹).trans (congrArg (h x * ·) (h.map_inv y))
  · rfl

theorem joinedFrameCoordinate_projection (n : SimplexCategory) (a : Fin (n.len + 1) → T[n])
    (b : Fin (n.len + 1) → H[n]) :
    (joinedFrameProjection F).app (op n) (joinedFrameCoordinate F n a b) =
      QuotientGroup.mk (s := homogeneousRightSubgroup n.len H[n]) a := by
  apply congrArg (QuotientGroup.mk (s := homogeneousRightSubgroup n.len H[n]))
  funext i
  exact inv_mul_cancel_right (a i) (b i).val

end Smoothability.TopologicalHomeomorphismFamily
