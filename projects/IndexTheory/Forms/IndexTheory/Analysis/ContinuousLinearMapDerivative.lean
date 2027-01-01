import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Derivatives of operator families with finite-dimensional domain -/
noncomputable section
open Filter Topology
open scoped BigOperators
namespace ContinuousLinearMap
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For a finite-dimensional domain, a family of operators is differentiable
in operator norm if every vector evaluation has the indicated derivative. -/
theorem hasDerivAt_of_apply {f : ℝ → V →L[ℝ] W} {f' : V →L[ℝ] W} {t : ℝ}
    (h : ∀ v, HasDerivAt (fun s => f s v) (f' v) t) : HasDerivAt f f' t := by
  classical
  let b := Module.finBasis ℝ V
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have he (A : V →L[ℝ] W) : A = ∑ i, (c i).smulRight (A (b i)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply, smulRight_apply, c, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul A _ _
  have hd : HasDerivAt (fun s => ∑ i, (c i).smulRight (f s (b i)))
      (∑ i, (c i).smulRight (f' (b i))) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact ((smulRightL ℝ V W) (c i)).hasFDerivAt.comp_hasDerivAt t (h (b i))
  rw [← he f'] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => he (f s))

end ContinuousLinearMap
