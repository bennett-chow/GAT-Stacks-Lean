import Continuation.KirbySiebenmannHomogeneousBar.Quotient

/-! The full homogeneous orbit of an original simplicial group is its original diagonal bar. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable (G : SimplicialObject GrpCat.{u})

/-- The homogeneous row uses Mathlib's difference functor, whose i → j arrow is aⱼ aᵢ⁻¹. -/
def homogeneousBarMap : homogeneousEG G ⟶ diagonalBar.obj G where
  app n := ↾fun a : Fin (n.unop.len + 1) → G.obj n =>
    SingleObj.differenceFunctor (G := G.obj n) a
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change G.map f (a (f.unop.toOrderHom j)) * (G.map f (a (f.unop.toOrderHom i)))⁻¹ =
      G.map f (a (f.unop.toOrderHom j) * (a (f.unop.toOrderHom i))⁻¹)
    let h := (G.map f).hom
    let u : G.obj m := a (f.unop.toOrderHom j)
    let v : G.obj m := a (f.unop.toOrderHom i)
    exact ((h.map_mul u v⁻¹).trans (congrArg (h u * ·) (h.map_inv v))).symm

private theorem barMap_eq_iff (n : SimplexCategory)
    (a b : Fin (n.len + 1) → G.obj (op n)) :
    (homogeneousBarMap G).app (op n) a = (homogeneousBarMap G).app (op n) b ↔
      ∃ h ∈ (⊤ : Subgroup (G.obj (op n))), ∀ i, b i = a i * h := by
  constructor
  · intro he
    refine ⟨(a 0)⁻¹ * b 0, trivial, fun i => ?_⟩
    have h : a i * (a 0)⁻¹ = b i * (b 0)⁻¹ := congrArg
      (fun c : ComposableArrows (SingleObj (G.obj (op n))) n.len =>
        c.map (homOfLE (Fin.zero_le i))) he
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).trans (mul_assoc _ _ _)
  · rintro ⟨g, _, hab⟩
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change a j * (a i)⁻¹ = b j * (b i)⁻¹
    rw [hab, hab, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

private theorem barMap_surjective (n : SimplexCategory) :
    Function.Surjective ((homogeneousBarMap G).app (op n)) := by
  intro b
  let c : ComposableArrows (SingleObj (G.obj (op n))) n.len := b
  let a (i : Fin (n.len + 1)) : G.obj (op n) := c.map (homOfLE (Fin.zero_le i))
  refine ⟨a, CategoryTheory.Functor.ext (fun _ => rfl) ?_⟩
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let h : G.obj (op n) := c.map f
  change a j * (a i)⁻¹ = h
  exact mul_inv_eq_iff_eq_mul.mpr (c.map_comp (homOfLE (Fin.zero_le i)) f)

/-- The full homogeneous right-orbit simplicial set on this same G. -/
abbrev homogeneousFullOrbits : SSet.{u} :=
  homogeneousOrbitSSet G (fun _ => ⊤) (fun _ _ _ => trivial)

private def fullOrbitEquiv (n : SimplexCategory) :
    (homogeneousFullOrbits G).obj (op n) ≃ (diagonalBar.obj G).obj (op n) := by
  let toBar : (homogeneousFullOrbits G).obj (op n) → (diagonalBar.obj G).obj (op n) :=
    fun q => Quotient.liftOn' q ((homogeneousBarMap G).app (op n)) fun a b h =>
      (barMap_eq_iff G n a b).mpr
        ((homogeneous_orbit_eq_iff n.len (⊤ : Subgroup (G.obj (op n))) a b).mp (Quotient.sound' h))
  apply Equiv.ofBijective toBar
  constructor
  · intro q r
    refine QuotientGroup.induction_on q fun a => ?_
    refine QuotientGroup.induction_on r fun b h => ?_
    exact (homogeneous_orbit_eq_iff n.len (⊤ : Subgroup (G.obj (op n))) a b).mpr
      ((barMap_eq_iff G n a b).mp h)
  · intro b
    obtain ⟨a, ha⟩ := barMap_surjective G n b
    exact ⟨QuotientGroup.mk a, ha⟩

/-- The orbit EG/G is naturally isomorphic to the actual original diagonal bar. -/
def homogeneousOrbitIsoBar : homogeneousFullOrbits G ≅ diagonalBar.obj G :=
  NatIso.ofComponents (fun n => (fullOrbitEquiv G n.unop).toIso) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    exact ConcreteCategory.congr_hom ((homogeneousBarMap G).naturality f) a)

theorem homogeneousOrbitIsoBar_mk (n : SimplexCategory) (a : Fin (n.len + 1) → G.obj (op n)) :
    (homogeneousOrbitIsoBar G).hom.app (op n)
      (QuotientGroup.mk (s := homogeneousRightSubgroup n.len (⊤ : Subgroup (G.obj (op n)))) a) =
        SingleObj.differenceFunctor a := rfl

end Smoothability.TopologicalHomeomorphismFamily
