import Mathlib.Analysis.Normed.Operator.Extend

/-! Dense linear extension with an existing commuting square and a pointwise norm bound.
The proof is factored over abstract normed spaces to avoid bundle-dictionary elaboration. -/
noncomputable section
namespace Smoothability.DiracH2Operator
open Set

variable {𝕜 S X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup S] [Module 𝕜 S]
  [NormedAddCommGroup X] [Module 𝕜 X] [IsBoundedSMul 𝕜 X]
  [NormedAddCommGroup Y] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [Module 𝕜 Z]

/-- A bounded smooth map has a unique continuous extension preserving its given square. -/
theorem exists_unique_extension_with_square_pointwise
    (f : S →ₗ[𝕜] Y) (e : S →ₗ[𝕜] X) (he : DenseRange e)
    (p : Y →L[𝕜] Z) (q : X →L[𝕜] Z)
    (hcomm : ∀ s, p (f s) = q (e s))
    {K : ℝ} (hbound : ∀ s, ‖f s‖ ≤ K * ‖e s‖) :
    ∃! D : X →L[𝕜] Y,
      (∀ s, D (e s) = f s) ∧ (∀ x, p (D x) = q x) ∧
        (∀ x, ‖D x‖ ≤ K * ‖x‖) := by
  let D := f.extendOfNorm e
  have hD (s) : D (e s) = f s := LinearMap.extendOfNorm_eq he ⟨K, hbound⟩ s
  refine ⟨D, ⟨hD, ?_, fun x => LinearMap.norm_extendOfNorm_apply_le he K hbound x⟩, ?_⟩
  · intro x
    apply isClosed_property he (isClosed_eq (p.continuous.comp D.continuous) q.continuous)
    intro s
    change p (D (e s)) = q (e s)
    rw [hD]
    exact hcomm s
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro x
    apply isClosed_property he (isClosed_eq Q.continuous D.continuous)
    intro s
    exact (hQ.1 s).trans (hD s).symm

end Smoothability.DiracH2Operator
