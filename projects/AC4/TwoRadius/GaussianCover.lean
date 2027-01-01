import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
namespace TwoRadius.Gaussian
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a Euclidean universal cover the two normalized shrinker equations
determine the center and the additive constant. -/
theorem potential_on_euclidean_cover {f : E → ℝ}
    (hess : ∀ x, HasFDerivAt (gradient f) ((1/2 : ℝ) • ContinuousLinearMap.id ℝ E) x)
    (energy : ∀ x, ‖gradient f x‖^2=f x) :
    ∃! c : E, ∀ x, f x=‖x-c‖^2/4 := by
  let c := (-2 : ℝ) • gradient f 0
  have affine (x : E) : HasFDerivAt (fun y : E => (1/2 : ℝ) • y+gradient f 0)
      ((1/2 : ℝ) • ContinuousLinearMap.id ℝ E) x := by
    exact ((hasFDerivAt_id x).const_smul (1/2 : ℝ)).add_const _
  have grad := eq_of_fderiv_eq (fun x => (hess x).differentiableAt)
    (fun x => (affine x).differentiableAt) (fun x => (hess x).fderiv.trans (affine x).fderiv.symm)
    (0:E) (by simp)
  have center (x : E) : f x=‖x-c‖^2/4 := by
    have hx : gradient f x=(1/2:ℝ) • (x-c) := by
      rw [grad]; dsimp [c]; module
    rw [← energy x,hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    ring
  refine ⟨c,center,?_⟩
  intro y hy
  have hh := (center y).symm.trans (hy y)
  exact sub_eq_zero.mp (by simpa using hh)

/-- A potential-preserving free deck action on a normalized Euclidean cover
is trivial. Finiteness of the group is unnecessary at this step. -/
theorem deck_trivial {G : Type*} [Group G] [MulAction G E] {f : E → ℝ}
    (hess : ∀ x, HasFDerivAt (gradient f) ((1/2 : ℝ) • ContinuousLinearMap.id ℝ E) x)
    (energy : ∀ x, ‖gradient f x‖^2=f x)
    (preserves : ∀ d : G, ∀ x : E, f (d • x)=f x)
    (free : ∀ d : G, ∀ x : E, d • x=x → d=1) : Subsingleton G := by
  obtain ⟨c,h,_⟩ := potential_on_euclidean_cover hess energy
  have fixes (d : G) : d • c=c := by
    have hh := (h (d • c)).symm.trans ((preserves d c).trans (h c))
    exact sub_eq_zero.mp (by simpa using hh)
  exact ⟨fun a b => (free a c (fixes a)).trans (free b c (fixes b)).symm⟩

end TwoRadius.Gaussian
