import Continuation.KirbySiebenmannAlexanderNull.Cylinder
import Continuation.KirbySiebenmannStableHomotopy.Pointed

/-! Uniform displacement kills actual strictly based TOP families and their stable coset classes. -/
noncomputable section
open CategoryTheory MonoidalCategory SSet Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original constant identity family is the pointed TOP vertex. -/
def identityFamilyVertex (F : Type) [NormedAddCommGroup F] : (simplicialSet F) _⦋0⦌ :=
  (1 : (simplicial F).obj (op ⦋0⦌))

omit [NormedSpace ℝ F] in
private theorem bounds_restrictions {d : ℕ} (f : Δ[d] ⟶ simplicialSet F)
    (hf : hasBoundedDisplacement (SSet.yonedaEquiv f)) :
    ∀ n x, hasBoundedDisplacement (f.app n x) := by
  intro n x
  obtain ⟨C, hC⟩ := hf
  let a := SSet.yonedaEquiv f
  have he : f.app n x = (simplicialSet F).map (stdSimplex.objEquiv x).op a :=
    (congrArg (fun k : Δ[d] ⟶ simplicialSet F => k.app n x)
      (SSet.yonedaEquiv.symm_apply_apply f)).symm
  rw [he]
  exact ⟨C, fun p v => hC (SimplexCategory.toTop₀.map (stdSimplex.objEquiv x) p) v⟩

/-- A genuine pointed simplex of original TOP families, equal to the identity on
its full boundary and with bounded displacement on the generating geometric simplex,
represents the trivial class. -/
theorem bounded_pointed_TOP_class_eq_one {d : ℕ}
    (p : (simplicialSet F).PtSimplex d (identityFamilyVertex F))
    (h : hasBoundedDisplacement (SSet.yonedaEquiv p.map)) : KanComplex.π.mk p = 1 := by
  let hf := bounds_restrictions p.map h
  apply Eq.symm
  apply KanComplex.π.mk_eq_mk_of_homotopy (p := .const)
  refine {
    h := boundedFamilyCylinder p.map hf
    h₀ := boundedFamilyCylinder_zero p.map hf
    h₁ := boundedFamilyCylinder_one p.map hf
    rel := ?_ }
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, e⟩
  have hconst : (simplicialSet F).map (n.unop.const _ 0).op (identityFamilyVertex F) =
      (1 : (simplicial F).obj n) := ((simplicial F).map (n.unop.const _ 0).op).hom.map_one
  have hx : p.map.app n x.val = (1 : (simplicial F).obj n) := (p.map_coe x).trans hconst
  exact (boundedFamilyCylinder_fixed p.map hf n x.val e hx).trans hconst.symm

/-- Project through the genuine TOP-to-PL-coset quotient and then adjoin arbitrarily many
fixed real axes. The original bounded strictly based class maps to the stable identity. -/
theorem bounded_pointed_TOP_stable_coset_eq_one (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d k : ℕ)
    (p : (simplicialSet (realAxisModel F k)).PtSimplex d (identityFamilyVertex (realAxisModel F k)))
    (h : hasBoundedDisplacement (SSet.yonedaEquiv p.map)) :
    stableCosetStagePi F k d (KanComplex.π.map (topPLProjection (realAxisModel F k))
      (y := topPLIdentityVertex (realAxisModel F k)) rfl (KanComplex.π.mk p)) = 1 := by
  let V := realAxisModel F k
  let q := KanComplex.π.map (n := d) (x := identityFamilyVertex V) (y := topPLIdentityVertex V)
    (topPLProjection V) rfl
  have hq : q 1 = 1 := KanComplex.π.map_one (x := identityFamilyVertex V)
    (y := topPLIdentityVertex V) (topPLProjection V) rfl
  have hs := KanComplex.π.map_one (X := (topPLCosetTower F).obj k) (n := d) _
    (stableCoset_stage_vertex F k)
  have he := (congrArg q (bounded_pointed_TOP_class_eq_one p h)).trans hq
  exact (congrArg (stableCosetStagePi F k d) he).trans hs

end Smoothability.TopologicalHomeomorphismFamily
