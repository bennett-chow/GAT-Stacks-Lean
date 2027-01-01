import Continuation.KirbySiebenmannHomogeneousBar.Homogeneous

/-! Relative horn lifting for simplicial quotients with unique group-valued transporters. -/
noncomputable section
open CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

/-- A degreewise surjective simplicial projection admits relative Kan fillers when its
strict fibers have unique transporters in a simplicial group, natural under all simplex
operators. The proof fills the transporter in that actual group. -/
theorem fibration_of_unique_simplicial_transport {E₀ Q : SSet.{u}} (p : E₀ ⟶ Q)
    (K : SimplicialObject GrpCat.{u}) (act : ∀ n, E₀.obj n → K.obj n → E₀.obj n)
    (hmap : ∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) x k,
      E₀.map f (act n x k) = act m (E₀.map f x) (K.map f k))
    (hproj : ∀ n x k, p.app n (act n x k) = p.app n x)
    (htrans : ∀ n (x y : E₀.obj n), p.app n x = p.app n y → ∃! k, act n x k = y)
    (hsur : ∀ n, Function.Surjective (p.app n)) : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨e, he⟩ := hsur (.op ⦋n + 1⦌) (SSet.yonedaEquiv b)
  let s : Δ[n + 1] ⟶ E₀ := SSet.yonedaEquiv.symm e
  have hs : s ≫ p = b := by
    rw [show s = SSet.yonedaEquiv.symm e from rfl, SSet.yonedaEquiv_symm_comp, he,
      Equiv.symm_apply_apply]
  let A := (horn.{u} (n + 1) i : SSet)
  let j : A ⟶ Δ[n + 1] := (horn (n + 1) i).ι
  let c := j ≫ s
  have hca : c ≫ p = a ≫ p := (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hs).trans sq.w.symm)
  have hu (d : SimplexCategoryᵒᵖ) (z : A.obj d) : ∃! k, act d (c.app d z) k = a.app d z :=
    htrans d _ _ (congrArg (fun l : A ⟶ Q => l.app d z) hca)
  let correction : A ⟶ K ⋙ forget GrpCat :=
    { app d := ↾fun z => (hu d z).choose
      naturality := by
        intro d t f
        apply ConcreteCategory.hom_ext
        intro z
        have hc := ConcreteCategory.congr_hom (c.naturality f) z
        have ha := ConcreteCategory.congr_hom (a.naturality f) z
        change c.app t (A.map f z) = E₀.map f (c.app d z) at hc
        change a.app t (A.map f z) = E₀.map f (a.app d z) at ha
        apply (hu t (A.map f z)).unique (hu t (A.map f z)).choose_spec.1
        change act t (c.app t (A.map f z)) (K.map f (hu d z).choose) = a.app t (A.map f z)
        rw [hc, ← hmap, (hu d z).choose_spec.1, ha] }
  obtain ⟨k, hk⟩ := KanComplex.hornFilling correction
  let l : Δ[n + 1] ⟶ E₀ :=
    { app d := ↾fun z => act d (s.app d z) (k.app d z)
      naturality := by
        intro d t f
        apply ConcreteCategory.hom_ext
        intro x
        have hn := ConcreteCategory.congr_hom (s.naturality f) x
        have hn' := ConcreteCategory.congr_hom (k.naturality f) x
        change s.app t (Δ[n + 1].map f x) = E₀.map f (s.app d x) at hn
        change k.app t (Δ[n + 1].map f x) = K.map f (k.app d x) at hn'
        change act t (s.app t (Δ[n + 1].map f x)) (k.app t (Δ[n + 1].map f x)) =
          E₀.map f (act d (s.app d x) (k.app d x))
        rw [hn, hn', hmap] }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    have hv := congrArg (fun t : A ⟶ K ⋙ forget GrpCat => t.app d z) hk
    change (hu d z).choose = k.app d (j.app d z) at hv
    change act d (c.app d z) (k.app d (j.app d z)) = a.app d z
    exact (congrArg (act d (c.app d z)) hv.symm).trans (hu d z).choose_spec.1
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact (hproj d _ _).trans (congrArg (fun t : Δ[n + 1] ⟶ Q => t.app d z) hs)

end Smoothability.TopologicalHomeomorphismFamily
