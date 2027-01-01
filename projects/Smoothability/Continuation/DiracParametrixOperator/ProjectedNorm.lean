import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Promote an original full-source energy-ball estimate through the actual chiral maps. -/
noncomputable section
namespace ContinuousLinearMap
variable {V S T W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- An energy-ball bound gives the unchanged projected operator norm when inclusion
preserves the original source energy and projection is its actual left inverse. -/
theorem opNorm_projected_remainder_le
    (energy : S → ℝ) (inc : V →L[ℂ] S) (proj : S →L[ℂ] V) (out : T →L[ℂ] W)
    (he : ∀ v, energy (inc v) = ‖v‖ ^ 2) (hp : ∀ v, proj (inc v) = v)
    (Q : S →L[ℂ] T) (K : V →L[ℂ] W) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, energy u ≤ 1 → ‖out (Q u) - K (proj u)‖ ≤ C) :
    ‖out.comp (Q.comp inc) - K‖ ≤ C := by
  apply opNorm_le_of_unit_norm hC
  intro v hv
  have he' : energy (inc v) ≤ 1 := by rw [he, hv]; norm_num
  simpa only [sub_apply, comp_apply, hp] using h (inc v) he'
end ContinuousLinearMap
