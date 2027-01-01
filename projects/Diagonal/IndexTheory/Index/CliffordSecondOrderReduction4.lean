import IndexTheory.Index.CliffordSecondOrder4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CliffordSecondOrderReduction4
open BundleCliffordCompatibility4 FiniteFirstOrderComposition FirstOrderGraphMollification
open CliffordSecondOrder4
open scoped BigOperators ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

/-- The literal five lower-order groups. This contains no second derivative of u. -/
def lowerRemainder (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F)
    (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G)
    (v : ι → E) (u : E → F) (x : E) : F :=
  (∑ i, ∑ j, A i x ((fderiv ℝ (a j) x (v i)) (fderiv ℝ u x (v j)))) +
  (∑ i, A i x ((fderiv ℝ b x (v i)) (u x))) +
  (∑ i, A i x (b x (fderiv ℝ u x (v i)))) +
  (∑ j, B x (a j x (fderiv ℝ u x (v j)))) + B x (b x (u x))

private theorem firstOrder_eq_zero_of_eventually
    (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F) (v : ι → E)
    {z : E → G} {x : E} (hz : ∀ᶠ y in 𝓝 x, z y = 0) :
    firstOrder A B v z x = 0 := by
  have hz' : z =ᶠ[𝓝 x] fun _ => 0 := hz
  have hd : fderiv ℝ z x = 0 := by
    rw [hz'.fderiv_eq]
    exact fderiv_const_apply 0
  simp only [firstOrder, hd, zero_apply, map_zero, Finset.sum_const_zero,
    hz'.eq_of_nhds, zero_add]

/-- Exact positive-input cross-chiral composition, with the actual negative metric principal part. -/
theorem positive_composition
    (c : ι → E → E4) (v : ι → E)
    (b : E → positiveSpinors →L[ℝ] negativeSpinors)
    (B : E → negativeSpinors →L[ℝ] positiveSpinors) {x : E}
    (hc : ∀ j, ContDiffAt ℝ 1 (c j) x) (hb : ContDiffAt ℝ 1 b x)
    {u : E → positiveSpinors} (hu : ContDiffAt ℝ 2 u x) :
    firstOrder (fun i y => negativeCliffordAction (c i y)) B v
      (firstOrder (fun j y => positiveCliffordAction (c j y)) b v u) x =
      -(∑ i, ∑ j, inner ℝ (c i x) (c j x) •
        fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) +
      lowerRemainder (fun i y => negativeCliffordAction (c i y)) B
        (fun j y => positiveCliffordAction (c j y)) b v u x := by
  rw [firstOrder_comp (fun i y => negativeCliffordAction (c i y)) B v
    (fun j y => positiveCliffordAction (c j y)) b v
    (fun j => positiveCliffordAction.contDiff.contDiffAt.comp x (hc j)) hb hu]
  rw [positive_principal_hessian (fun i => c i x) v hu]
  unfold lowerRemainder
  abel

/-- Actual neighborhood kernel equation gives the scalar second-order equation;
no second-order equation is an input. -/
theorem positive_kernel_reduction
    (c : ι → E → E4) (v : ι → E)
    (b : E → positiveSpinors →L[ℝ] negativeSpinors)
    (B : E → negativeSpinors →L[ℝ] positiveSpinors) {x : E}
    (hc : ∀ j, ContDiffAt ℝ 1 (c j) x) (hb : ContDiffAt ℝ 1 b x)
    {u : E → positiveSpinors} (hu : ContDiffAt ℝ 2 u x)
    (hker : ∀ᶠ y in 𝓝 x,
      firstOrder (fun j z => positiveCliffordAction (c j z)) b v u y = 0) :
    (∑ i, ∑ j, inner ℝ (c i x) (c j x) •
      fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) =
      lowerRemainder (fun i y => negativeCliffordAction (c i y)) B
        (fun j y => positiveCliffordAction (c j y)) b v u x := by
  have h := positive_composition c v b B hc hb hu
  rw [firstOrder_eq_zero_of_eventually _ _ _ hker] at h
  exact neg_add_eq_zero.mp h.symm

/-- Exact negative-input cross-chiral composition, with the actual negative metric principal part. -/
theorem negative_composition
    (c : ι → E → E4) (v : ι → E)
    (b : E → negativeSpinors →L[ℝ] positiveSpinors)
    (B : E → positiveSpinors →L[ℝ] negativeSpinors) {x : E}
    (hc : ∀ j, ContDiffAt ℝ 1 (c j) x) (hb : ContDiffAt ℝ 1 b x)
    {u : E → negativeSpinors} (hu : ContDiffAt ℝ 2 u x) :
    firstOrder (fun i y => positiveCliffordAction (c i y)) B v
      (firstOrder (fun j y => negativeCliffordAction (c j y)) b v u) x =
      -(∑ i, ∑ j, inner ℝ (c i x) (c j x) •
        fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) +
      lowerRemainder (fun i y => positiveCliffordAction (c i y)) B
        (fun j y => negativeCliffordAction (c j y)) b v u x := by
  rw [firstOrder_comp (fun i y => positiveCliffordAction (c i y)) B v
    (fun j y => negativeCliffordAction (c j y)) b v
    (fun j => negativeCliffordAction.contDiff.contDiffAt.comp x (hc j)) hb hu]
  rw [negative_principal_hessian (fun i => c i x) v hu]
  unfold lowerRemainder
  abel

/-- Actual neighborhood kernel equation gives the scalar second-order equation;
no second-order equation is an input. -/
theorem negative_kernel_reduction
    (c : ι → E → E4) (v : ι → E)
    (b : E → negativeSpinors →L[ℝ] positiveSpinors)
    (B : E → positiveSpinors →L[ℝ] negativeSpinors) {x : E}
    (hc : ∀ j, ContDiffAt ℝ 1 (c j) x) (hb : ContDiffAt ℝ 1 b x)
    {u : E → negativeSpinors} (hu : ContDiffAt ℝ 2 u x)
    (hker : ∀ᶠ y in 𝓝 x,
      firstOrder (fun j z => negativeCliffordAction (c j z)) b v u y = 0) :
    (∑ i, ∑ j, inner ℝ (c i x) (c j x) •
      fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) =
      lowerRemainder (fun i y => positiveCliffordAction (c i y)) B
        (fun j y => negativeCliffordAction (c j y)) b v u x := by
  have h := negative_composition c v b B hc hb hu
  rw [firstOrder_eq_zero_of_eventually _ _ _ hker] at h
  exact neg_add_eq_zero.mp h.symm

end IndexTheory.Index.Spin4.CliffordSecondOrderReduction4
