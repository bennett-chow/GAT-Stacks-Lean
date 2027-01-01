import Continuation.KirbySiebenmannBarFiberFibration.Transport

/-! Trivialize the original action nerve over an actual homogeneous TOP frame. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "T[" n "]" => TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F

/-- At a TOP frame a, the coset coordinate q places the ith vertex at aᵢ • q and
the i-to-j arrow has the actual TOP label aⱼ aᵢ⁻¹. -/
def actionRowInFrame (n : SimplexCategory) (a : Fin (n.len + 1) → T[n]) (q : topPLCosets F n) :
    ComposableArrows (topPLActionCategory F n) n.len where
  obj i := ActionCategory.objEquiv (T[n]) (topPLCosets F n) (a i • q)
  map {i j} _ := Functor.Elements.homMk (a j * (a i)⁻¹) (by
    change (a j * (a i)⁻¹) • (a i • q) = a j • q
    rw [← mul_smul, inv_mul_cancel_right])
  map_id i := Functor.Elements.hom_ext (mul_inv_cancel (a i))
  map_comp {i j k} _ _ := Functor.Elements.hom_ext (by
    change a k * (a i)⁻¹ = (a k * (a j)⁻¹) * (a j * (a i)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left])

/-- Changing the parameter simplex pulls back both the entire frame and the original coset. -/
theorem actionRowInFrame_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (a : (homogeneousEG (simplicial F)).obj n) (q : topPLCosets F n.unop) :
    (topPLActionBar F).map f (actionRowInFrame F n.unop a q) =
      actionRowInFrame F m.unop ((homogeneousEG (simplicial F)).map f a)
        ((topPLCosetSSet F).map f q) := by
  apply cosetActionFunctor_ext
  · intro i
    refine QuotientGroup.induction_on q fun x => ?_
    exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup F m.unop))
      ((pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom).map_mul _ x)
  · intro i j _
    let h := pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom
    let b : T[n.unop] := a (f.unop.toOrderHom j)
    let c : T[n.unop] := a (f.unop.toOrderHom i)
    exact (h.map_mul b c⁻¹).trans (congrArg (h b * ·) (h.map_inv c))

/-- Forgetting the framed coset recovers precisely the actual homogeneous TOP bar. -/
theorem actionRowInFrame_projection (n : SimplexCategory) (a : Fin (n.len + 1) → T[n])
    (q : topPLCosets F n) : (actionBarProjection F).app (op n) (actionRowInFrame F n a q) =
      (homogeneousBarMap (simplicial F)).app (op n) a :=
  CategoryTheory.Functor.ext (fun _ => rfl)

/-- Every action simplex above the fixed TOP frame is given by one and only one
original jointly-PL coset. Its coordinate is a₀⁻¹ applied to its initial vertex. -/
theorem actionRowInFrame_unique (n : SimplexCategory) (a : Fin (n.len + 1) → T[n])
    (y : (topPLActionBar F).obj (op n))
    (he : (homogeneousBarMap (simplicial F)).app (op n) a = (actionBarProjection F).app (op n) y) :
    ∃! q : topPLCosets F n, actionRowInFrame F n a q = y := by
  let q₀ : topPLCosets F n := (y.obj 0).back
  let q := (a 0)⁻¹ • q₀
  have arrows {i j : Fin (n.len + 1)} (f : i ⟶ j) : a j * (a i)⁻¹ = (y.map f).hom :=
    congrArg (fun b : ComposableArrows (SingleObj (T[n])) n.len => b.map f) he
  refine ⟨q, ?_, fun r hr => ?_⟩
  · apply cosetActionFunctor_ext
    · intro i
      change a i • ((a 0)⁻¹ • q₀) = _
      rw [← mul_smul, arrows (homOfLE (Fin.zero_le i))]
      exact (y.map (homOfLE (Fin.zero_le i))).map_val
    · exact fun _ _ f => arrows f
  · have h : a 0 • r = q₀ := congrArg
      (fun b : ComposableArrows (topPLActionCategory F n) n.len => (b.obj 0).back) hr
    change r = (a 0)⁻¹ • q₀
    rw [← h, inv_smul_smul]

end Smoothability.TopologicalHomeomorphismFamily
