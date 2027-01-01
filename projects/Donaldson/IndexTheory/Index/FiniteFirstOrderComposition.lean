import IndexTheory.Index.FirstOrderGraphMollification
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.FiniteFirstOrderComposition
open FirstOrderGraphMollification
open scoped BigOperators ContDiff
variable {E F G H ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [Fintype κ]

/-- The ordered directional second derivative is the actual second Fréchet derivative.
Only C2 at the point is used. -/
theorem directional_second {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ u z v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdu (differentiableAt_const v)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, zero_apply, map_zero, zero_add]

/-- Smoothness of order two justifies the exchange of these actual ordered derivatives. -/
theorem directional_second_comm {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ u z v) x w =
      fderiv ℝ (fun z => fderiv ℝ u z w) x v := by
  rw [directional_second hu, directional_second hu]
  exact (hu.isSymmSndFDerivAt (by norm_num)) w v

/-- First derivative of a finite first-order expression, with every coefficient
and potential derivative explicit and finite C1/C2 regularity. -/
theorem fderiv_firstOrder (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G)
    (v : ι → E) {u : E → F} {x : E}
    (ha : ∀ j, ContDiffAt ℝ 1 (a j) x) (hb : ContDiffAt ℝ 1 b x)
    (hu : ContDiffAt ℝ 2 u x) (w : E) :
    fderiv ℝ (firstOrder a b v u) x w =
      (∑ j, (a j x (fderiv ℝ (fun z => fderiv ℝ u z (v j)) x w) +
        (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j)))) +
      b x (fderiv ℝ u x w) + (fderiv ℝ b x w) (u x) := by
  have hu' := hu.differentiableAt (by norm_num)
  have hdu (j : ι) : DifferentiableAt ℝ (fun z => fderiv ℝ u z (v j)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hp (j : ι) : DifferentiableAt ℝ (fun z => a j z (fderiv ℝ u z (v j))) x :=
    ((ha j).differentiableAt (by norm_num)).clm_apply (hdu j)
  have hq : DifferentiableAt ℝ (fun z => b z (u z)) x :=
    (hb.differentiableAt (by norm_num)).clm_apply hu'
  unfold firstOrder
  rw [fderiv_fun_add (DifferentiableAt.fun_sum (fun j _ => hp j)) hq,
    fderiv_fun_sum (fun j _ => hp j), fderiv_clm_apply (hb.differentiableAt (by norm_num)) hu']
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_clm_apply ((ha j).differentiableAt (by norm_num)) (hdu j)]
  rfl

/-- Exact finite composition. The six terms are second-order principal,
principal-coefficient derivative, potential derivative, the two first-order
potential terms, and the zeroth product. No remainder term is omitted. -/
theorem firstOrder_comp (A : κ → E → G →L[ℝ] H) (B : E → G →L[ℝ] H)
    (w : κ → E) (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G)
    (v : ι → E) {u : E → F} {x : E}
    (ha : ∀ j, ContDiffAt ℝ 1 (a j) x) (hb : ContDiffAt ℝ 1 b x)
    (hu : ContDiffAt ℝ 2 u x) :
    firstOrder A B w (firstOrder a b v u) x =
      (∑ i, ∑ j, A i x (a j x (fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (w i)))) +
      (∑ i, ∑ j, A i x ((fderiv ℝ (a j) x (w i)) (fderiv ℝ u x (v j)))) +
      (∑ i, A i x ((fderiv ℝ b x (w i)) (u x))) +
      (∑ i, A i x (b x (fderiv ℝ u x (w i)))) +
      (∑ j, B x (a j x (fderiv ℝ u x (v j)))) + B x (b x (u x)) := by
  change (∑ i, A i x (fderiv ℝ (firstOrder a b v u) x (w i))) +
    B x ((∑ j, a j x (fderiv ℝ u x (v j))) + b x (u x)) = _
  simp_rw [fderiv_firstOrder a b v ha hb hu, map_add, map_sum]
  simp only [map_add, Finset.sum_add_distrib]
  abel

end IndexTheory.Index.FiniteFirstOrderComposition
