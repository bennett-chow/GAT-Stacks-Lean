import Continuation.KirbySiebenmannActionGroupoid.Fiber

/-! An action-bar simplex is determined by its original TOP label string and its starting coset. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev G (n : SimplexCategory) :=
  TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F

/-- An arrow of the original diagonal TOP bar simplex, viewed on its original group carrier. -/
def topBarArrow (n : SimplexCategory) (b : (topBar F).obj (op n))
    {i j : Fin (n.len + 1)} (a : i ⟶ j) :
    TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F := b.map a

private def liftCosetChain (n : SimplexCategory) (b : ComposableArrows (SingleObj (G F n)) n.len)
    (q : topPLCosets F n) : ComposableArrows (topPLActionCategory F n) n.len where
  obj i := ActionCategory.objEquiv (G F n) (topPLCosets F n)
    (topBarArrow F n b (homOfLE (Fin.zero_le i)) • q)
  map {i j} a := Functor.Elements.homMk (b.map a) (by
    change topBarArrow F n b a • (topBarArrow F n b (homOfLE (Fin.zero_le i)) • q) =
      topBarArrow F n b (homOfLE (Fin.zero_le j)) • q
    have h := b.map_comp (homOfLE (Fin.zero_le i)) a
    change topBarArrow F n b (homOfLE (Fin.zero_le j)) =
      topBarArrow F n b a * topBarArrow F n b (homOfLE (Fin.zero_le i)) at h
    rw [← mul_smul, ← h])
  map_id i := Functor.Elements.hom_ext (b.map_id i)
  map_comp a c := Functor.Elements.hom_ext (b.map_comp a c)

/-- In every diagonal degree a TOP string and its original starting coset lift to a
unique action-groupoid string. The equivalence uses the actual labels along 0 → j. -/
def actionBarDegreeEquiv (n : SimplexCategory) :
    (topPLActionBar F).obj (op n) ≃ (topBar F).obj (op n) × topPLCosets F n where
  toFun u := ((actionBarProjection F).app (op n) u, (u.obj 0).back)
  invFun z := liftCosetChain F n z.1 z.2
  left_inv u := by
    apply cosetActionFunctor_ext
    · intro i
      exact (u.map (homOfLE (Fin.zero_le i))).map_val
    · intro _ _ _
      rfl
  right_inv := by
    rintro ⟨b, q⟩
    apply Prod.ext
    · exact CategoryTheory.Functor.ext (fun _ => rfl)
    · change topBarArrow F n b (homOfLE (Fin.zero_le (0 : Fin (n.len + 1)))) • q = q
      have h : topBarArrow F n b (homOfLE (Fin.zero_le (0 : Fin (n.len + 1)))) = 1 := b.map_id 0
      rw [h, one_smul]

/-- Every vertex of the lifted action string is the actual left translate of the
specified starting coset by the original arrow from the first vertex. -/
theorem actionBarDegreeEquiv_symm_vertex (n : SimplexCategory) (b : (topBar F).obj (op n))
    (q : topPLCosets F n) (i : Fin (n.len + 1)) :
    (((actionBarDegreeEquiv F n).symm (b, q)).obj i).back =
      topBarArrow F n b (homOfLE (Fin.zero_le i)) • q := rfl

end Smoothability.TopologicalHomeomorphismFamily
