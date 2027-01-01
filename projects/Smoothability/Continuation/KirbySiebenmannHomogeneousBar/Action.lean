import Continuation.KirbySiebenmannHomogeneousBar.Quotient

/-! The orbit of each homogeneous TOP tuple under PL is its genuine coset-action nerve simplex. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "T[" n "]" => TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F

/-- The ith object is the left PL coset of aᵢ and the label i → j is aⱼ aᵢ⁻¹,
using the original parameter families and composition order. -/
def homogeneousActionChain (n : SimplexCategory) (a : Fin (n.len + 1) → T[n]) :
    ComposableArrows (topPLActionCategory F n) n.len where
  obj i := ActionCategory.objEquiv (T[n]) (topPLCosets F n) (QuotientGroup.mk (a i))
  map {i j} _ := Functor.Elements.homMk (a j * (a i)⁻¹) (by
    change QuotientGroup.mk ((a j * (a i)⁻¹) * a i) =
      QuotientGroup.mk (s := simplexPLSubgroup F n) (a j)
    rw [inv_mul_cancel_right])
  map_id i := Functor.Elements.hom_ext (mul_inv_cancel (a i))
  map_comp {i j k} _ _ := Functor.Elements.hom_ext (by
    change a k * (a i)⁻¹ = (a k * (a j)⁻¹) * (a j * (a i)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left])

/-- The genuine simplex assignment from EG to the original diagonal action bar. -/
def homogeneousToActionBar : homogeneousEG (simplicial F) ⟶ topPLActionBar F where
  app n := ↾(homogeneousActionChain F n.unop)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro a
    apply cosetActionFunctor_ext
    · intro _
      rfl
    · intro i j _
      let k := pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom
      change k (a (f.unop.toOrderHom j)) * (k (a (f.unop.toOrderHom i)))⁻¹ =
        k (a (f.unop.toOrderHom j) * (a (f.unop.toOrderHom i))⁻¹)
      let u : T[n.unop] := a (f.unop.toOrderHom j)
      let v : T[n.unop] := a (f.unop.toOrderHom i)
      exact ((k.map_mul u v⁻¹).trans (congrArg (k u * ·) (k.map_inv v))).symm

/-- Each actual action chain has a homogeneous tuple representative obtained from one
representative of its initial coset and the genuine labels from its initial vertex. -/
theorem homogeneousActionChain_surjective (n : SimplexCategory) :
    Function.Surjective (homogeneousActionChain F n) := by
  intro u
  obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (s := simplexPLSubgroup F n) (u.obj 0).back
  let g (i : Fin (n.len + 1)) : T[n] := (u.map (homOfLE (Fin.zero_le i))).hom
  refine ⟨fun i => g i * r, ?_⟩
  apply cosetActionFunctor_ext
  · intro i
    have hact : g i • (u.obj 0).back = (u.obj i).back := (u.map (homOfLE (Fin.zero_le i))).map_val
    exact (congrArg (g i • ·) hr).trans hact
  · intro i j f
    let t : T[n] := (u.map f).hom
    have hj : g j = t * g i := congrArg Functor.Elements.Hom.hom
      (u.map_comp (homOfLE (Fin.zero_le i)) f)
    change (g j * r) * (g i * r)⁻¹ = t
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [hj, mul_assoc]

/-- The fibers of the genuine action chain map are precisely the orbits of free right
multiplication by an element of the same PL group in all tuple coordinates. -/
theorem homogeneousActionChain_eq_iff (n : SimplexCategory) (a b : Fin (n.len + 1) → T[n]) :
    homogeneousActionChain F n a = homogeneousActionChain F n b ↔
      ∃ h ∈ simplexPLSubgroup F n, ∀ i, b i = a i * h := by
  constructor
  · intro he
    have hq : QuotientGroup.mk (s := simplexPLSubgroup F n) (a 0) = QuotientGroup.mk (b 0) :=
      congrArg (fun c : ComposableArrows (topPLActionCategory F n) n.len => (c.obj 0).back) he
    refine ⟨(a 0)⁻¹ * b 0, QuotientGroup.eq.mp hq, fun i => ?_⟩
    have h : a i * (a 0)⁻¹ = b i * (b 0)⁻¹ := congrArg
      (fun c : ComposableArrows (topPLActionCategory F n) n.len =>
        (c.map (homOfLE (Fin.zero_le i))).hom) he
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).trans (mul_assoc _ _ _)
  · rintro ⟨g, hg, hab⟩
    apply cosetActionFunctor_ext
    · intro i
      change QuotientGroup.mk (s := simplexPLSubgroup F n) (a i) = QuotientGroup.mk (b i)
      rw [hab, QuotientGroup.mk_mul_of_mem _ hg]
    · intro i j _
      change a j * (a i)⁻¹ = b j * (b i)⁻¹
      rw [hab, hab, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

private def plOrbitEquiv (n : SimplexCategory) :
    (topHomogeneousPLOrbits F).obj (op n) ≃ (topPLActionBar F).obj (op n) := by
  let toBar : (topHomogeneousPLOrbits F).obj (op n) → (topPLActionBar F).obj (op n) :=
    fun q => Quotient.liftOn' q (homogeneousActionChain F n) (fun a b he =>
      (homogeneousActionChain_eq_iff F n a b).mpr
        ((homogeneous_orbit_eq_iff n.len (simplexPLSubgroup F n) a b).mp (Quotient.sound' he)))
  apply Equiv.ofBijective toBar
  constructor
  · intro q r
    refine QuotientGroup.induction_on q fun a => ?_
    refine QuotientGroup.induction_on r fun b h => ?_
    exact (homogeneous_orbit_eq_iff n.len (simplexPLSubgroup F n) a b).mpr
      ((homogeneousActionChain_eq_iff F n a b).mp h)
  · intro u
    obtain ⟨a, ha⟩ := homogeneousActionChain_surjective F n u
    exact ⟨QuotientGroup.mk a, ha⟩

/-- The ordinary homogeneous EG/PL cosets are isomorphic as a simplicial set to the actual
diagonal action-groupoid bar. The isomorphism sends every original tuple to its coset chain. -/
def homogeneousPLOrbitIsoActionBar : topHomogeneousPLOrbits F ≅ topPLActionBar F :=
  NatIso.ofComponents (fun n => (plOrbitEquiv F n.unop).toIso) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    exact ConcreteCategory.congr_hom ((homogeneousToActionBar F).naturality f) a)

theorem homogeneousPLOrbitIsoActionBar_mk (n : SimplexCategory) (a : Fin (n.len + 1) → T[n]) :
    (homogeneousPLOrbitIsoActionBar F).hom.app (op n) (QuotientGroup.mk
      (s := homogeneousRightSubgroup n.len (simplexPLSubgroup F n)) a) =
        homogeneousActionChain F n a := rfl

end Smoothability.TopologicalHomeomorphismFamily
