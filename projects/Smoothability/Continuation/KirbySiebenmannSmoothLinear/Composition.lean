import Continuation.KirbySiebenmannSmoothLinear.PLGerm

/-! Composition and the triple-overlap law for the actual diagonal PL germ representatives. -/
noncomputable section
open Set
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E]

/-- Taking displacement coordinates preserves composition as an equality of open partial
homeomorphisms, including both directions and the domain of composition. -/
theorem diagonalChangeHomeomorph_trans (s t : OpenPartialHomeomorph E E) :
    (diagonalChangeHomeomorph s).trans (diagonalChangeHomeomorph t) =
      diagonalChangeHomeomorph (s.trans t) := by
  let h := (Homeomorph.shearAddRight E).toOpenPartialHomeomorph
  have hcancel (k : OpenPartialHomeomorph (E × E) (E × E)) :
      h.symm.trans (h.trans k) = k := by
    rw [← OpenPartialHomeomorph.trans_assoc, Homeomorph.toOpenPartialHomeomorph_symm_trans_self,
      OpenPartialHomeomorph.refl_trans]
  change ((h.trans (s.prod s)).trans h.symm).trans ((h.trans (t.prod t)).trans h.symm) =
    (h.trans ((s.trans t).prod (s.trans t))).trans h.symm
  rw [← OpenPartialHomeomorph.prod_trans s t s t]
  simp only [OpenPartialHomeomorph.trans_assoc, hcancel]

/-- On the genuine triple overlap the two chart changes agree with the direct change
as stabilized maps. The intermediate chart is only cancelled where both represented
points belong to its actual source. -/
theorem stabilized_diagonalChangeHomeomorph_triple {M V : Type*}
    [TopologicalSpace M] [TopologicalSpace V] (e f g : OpenPartialHomeomorph M E) :
    let D (a b : OpenPartialHomeomorph M E) :=
      (diagonalChangeHomeomorph (a.symm.trans b)).prod (OpenPartialHomeomorph.refl V)
    EqOn ((D e f).trans (D f g)) (D e g) ((D e f).trans (D f g)).source := by
  intro D z hz
  have hef : z.1 ∈ (diagonalChangeHomeomorph (e.symm.trans f)).source := hz.1.1
  rw [diagonalChangeHomeomorph_source] at hef
  let a := f (e.symm z.1.1)
  let b := f (e.symm (z.1.1 + z.1.2))
  let k := fun y => g (f.symm y)
  have h₀ : k a = g (e.symm z.1.1) := congrArg g (f.left_inv hef.1.2)
  have h₁ : k b = g (e.symm (z.1.1 + z.1.2)) := congrArg g (f.left_inv hef.2.2)
  change ((k a, -k a + k (a + (-a + b))), z.2) =
    ((g (e.symm z.1.1), -g (e.symm z.1.1) + g (e.symm (z.1.1 + z.1.2))), z.2)
  rw [add_neg_cancel_left, h₀, h₁]

end Smoothability
