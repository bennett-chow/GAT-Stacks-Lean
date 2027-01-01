import Continuation.KirbySiebenmannHomogeneousBar.Comparison

/-! Lifting over a simplex by trivializing relative to a chosen original frame. -/
noncomputable section
open CategoryTheory SSet
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

/-- Over any target simplex admitting a frame in U, lift a prescribed map through p.
The unique fiber coordinate in K must extend along the given inclusion j. -/
theorem lifting_of_framed_fibers {A D U E₀ Q K : SSet.{u}} (j : A ⟶ D)
    (v : U ⟶ Q) (p : E₀ ⟶ Q) (act : ∀ n, U.obj n → K.obj n → E₀.obj n)
    (hmap : ∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) x k,
      E₀.map f (act n x k) = act m (U.map f x) (K.map f k))
    (hproj : ∀ n x k, p.app n (act n x k) = v.app n x)
    (htrans : ∀ n (x : U.obj n) (y : E₀.obj n),
      v.app n x = p.app n y → ∃! k, act n x k = y)
    (hframe : ∀ b : D ⟶ Q, ∃ s : D ⟶ U, s ≫ v = b)
    (hfill : ∀ f : A ⟶ K, ∃ g : D ⟶ K, f = j ≫ g) : HasLiftingProperty j p := by
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨s, hs⟩ := hframe b
  let c := j ≫ s
  have hca : c ≫ v = a ≫ p := (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hs).trans sq.w.symm)
  have hu (d : SimplexCategoryᵒᵖ) (z : A.obj d) : ∃! k, act d (c.app d z) k = a.app d z :=
    htrans d _ _ (congrArg (fun l : A ⟶ Q => l.app d z) hca)
  let correction : A ⟶ K :=
    { app d := ↾fun z => (hu d z).choose
      naturality := by
        intro d t f
        apply ConcreteCategory.hom_ext
        intro z
        have hc := ConcreteCategory.congr_hom (c.naturality f) z
        have ha := ConcreteCategory.congr_hom (a.naturality f) z
        change c.app t (A.map f z) = U.map f (c.app d z) at hc
        change a.app t (A.map f z) = E₀.map f (a.app d z) at ha
        apply (hu t (A.map f z)).unique (hu t (A.map f z)).choose_spec.1
        change act t (c.app t (A.map f z)) (K.map f (hu d z).choose) = a.app t (A.map f z)
        rw [hc, ← hmap, (hu d z).choose_spec.1, ha] }
  obtain ⟨k, hk⟩ := hfill correction
  let l : D ⟶ E₀ :=
    { app d := ↾fun z => act d (s.app d z) (k.app d z)
      naturality := by
        intro d t f
        apply ConcreteCategory.hom_ext
        intro x
        have hn := ConcreteCategory.congr_hom (s.naturality f) x
        have hn' := ConcreteCategory.congr_hom (k.naturality f) x
        change s.app t (D.map f x) = U.map f (s.app d x) at hn
        change k.app t (D.map f x) = K.map f (k.app d x) at hn'
        change act t (s.app t (D.map f x)) (k.app t (D.map f x)) =
          E₀.map f (act d (s.app d x) (k.app d x))
        rw [hn, hn', hmap] }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    have hv := congrArg (fun t : A ⟶ K => t.app d z) hk
    change (hu d z).choose = k.app d (j.app d z) at hv
    change act d (c.app d z) (k.app d (j.app d z)) = a.app d z
    exact (congrArg (act d (c.app d z)) hv.symm).trans (hu d z).choose_spec.1
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact (hproj d _ _).trans (congrArg (fun t : D ⟶ Q => t.app d z) hs)

end Smoothability.TopologicalHomeomorphismFamily
