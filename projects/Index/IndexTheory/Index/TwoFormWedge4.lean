import DifferentialGeometry.Tensor.Alternating.Wedge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Basic
import IndexTheory.Index.TwoFormRepresentation4

/-!
# The actual wedge product of two two-forms in four-frame coordinates

The six-term coefficient follows from PC/GC's existing continuous alternating
map wedge product, including its factorial normalization. No new exterior
product is defined here.
-/

namespace IndexTheory.Index.TwoFormWedge4

noncomputable section

open ContinuousAlternatingMap

private theorem sum_perm_succ {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : Equiv.Perm (Fin (n + 1)) → A) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  calc
    _ = ∑ z : Fin (n + 1) × Equiv.Perm (Fin n),
        f (Equiv.Perm.decomposeFin.symm z) :=
      (Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm
    _ = _ := Fintype.sum_prod_type _

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem twoForm_swap (α : V [⋀^Fin 2]→L[ℝ] 𝕜) (u v : V) :
    α ![v, u] = -α ![u, v] := by
  have h := α.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    ext i
    fin_cases i <;> rfl
  exact he ▸ h

private theorem twoForm_castAdd (α : V [⋀^Fin 2]→L[ℝ] 𝕜) (v : Fin 4 → V) :
    α (v ∘ Fin.castAdd 2) = α ![v 0, v 1] := by
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem decomposeFin_apply_two {n : ℕ}
    (p : Fin (n + 3)) (σ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (p, σ) 2 = Equiv.swap 0 p (σ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ σ p 1

private theorem decomposeFin_apply_three
    (p : Fin 4) (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, σ) 3 = Equiv.swap 0 p (σ 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ σ p 2

private theorem twoForm_natAdd (α : V [⋀^Fin 2]→L[ℝ] 𝕜) (v : Fin 4 → V) :
    α (v ∘ Fin.natAdd 2) = α ![v 2, v 3] := by
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Actual wedge evaluation on any ordered four vectors; no basis or independence
hypothesis is required. The six terms use increasing two-form arguments. -/
theorem wedge_apply (α β : V [⋀^Fin 2]→L[ℝ] 𝕜) (v : Fin 4 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ 𝕜) v =
      α ![v 0, v 1] * β ![v 2, v 3] -
      α ![v 0, v 2] * β ![v 1, v 3] +
      α ![v 0, v 3] * β ![v 1, v 2] +
      α ![v 1, v 2] * β ![v 0, v 3] -
      α ![v 1, v 3] * β ![v 0, v 2] +
      α ![v 2, v 3] * β ![v 0, v 1] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.coe_coe, tensorProductMap_apply,
    ContinuousLinearMap.mul_apply']
  simp_rw [twoForm_castAdd α, twoForm_natAdd β]
  simp [sum_perm_succ, Fin.sum_univ_succ, decomposeFin_apply_two,
    decomposeFin_apply_three, Equiv.swap_apply_def, RCLike.real_smul_eq_coe_mul]
  rw [twoForm_swap α (v 0) (v 1), twoForm_swap α (v 0) (v 2),
    twoForm_swap α (v 0) (v 3), twoForm_swap α (v 1) (v 2),
    twoForm_swap α (v 1) (v 3), twoForm_swap α (v 2) (v 3),
    twoForm_swap β (v 0) (v 1), twoForm_swap β (v 0) (v 2),
    twoForm_swap β (v 0) (v 3), twoForm_swap β (v 1) (v 2),
    twoForm_swap β (v 1) (v 3), twoForm_swap β (v 2) (v 3)]
  norm_num only [map_ofNat]
  ring

/-- The actual two-form evaluated on the six increasing frame pairs. -/
def coordinates (α : V [⋀^Fin 2]→L[ℝ] 𝕜) (v : Fin 4 → V) : Fin 6 → 𝕜 :=
  fun p => α ![v (TwoFormRepresentation4.pairFirst p),
    v (TwoFormRepresentation4.pairSecond p)]

/-- The common real coordinate polynomial is the actual exterior product. -/
theorem wedge_apply_eq_wedgeTop (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) v =
      TwoFormRepresentation4.wedgeTop (coordinates α v) (coordinates β v) := by
  rw [wedge_apply]
  rfl

/-- The trace of the exterior square of a skew matrix of actual two-forms is
minus twice the sum over increasing frame pairs. -/
theorem trace_wedge_eq_neg_two
    (Ω : Fin 4 → Fin 4 → V [⋀^Fin 2]→L[ℝ] 𝕜)
    (hskew : ∀ i j, Ω j i = -Ω i j) (v : Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      wedgeProduct (Ω i j) (Ω j i) (ContinuousLinearMap.mul ℝ 𝕜) v) =
      -2 * ∑ p : Fin 6,
        wedgeProduct (Ω (TwoFormRepresentation4.pairFirst p)
          (TwoFormRepresentation4.pairSecond p))
          (Ω (TwoFormRepresentation4.pairFirst p)
            (TwoFormRepresentation4.pairSecond p))
          (ContinuousLinearMap.mul ℝ 𝕜) v := by
  have hdiag (i : Fin 4) : Ω i i = 0 := by
    ext w
    have h := congrArg (fun α : V [⋀^Fin 2]→L[ℝ] 𝕜 => α w) (hskew i i)
    exact CharZero.eq_neg_self_iff.mp h
  simp [wedge_apply, Fin.sum_univ_succ, TwoFormRepresentation4.pairFirst,
    TwoFormRepresentation4.pairSecond, hdiag, hskew 0 1, hskew 0 2,
    hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  ring

end
end IndexTheory.Index.TwoFormWedge4
