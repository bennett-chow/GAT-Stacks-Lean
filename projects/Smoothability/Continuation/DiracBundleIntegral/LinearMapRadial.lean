import Continuation.DiracRadialIntegral.RadialIntegral

/-! Evaluation commutes with the radial integral of continuous linear maps. -/

noncomputable section

open Set

namespace MeasureTheory

theorem radialIntegral_clm_apply
    {𝕜 E A F : Type*} [RCLike 𝕜]
    [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [IsScalarTower ℝ 𝕜 F]
    (k : ℕ) (f : E → A →L[𝕜] F) (x : E)
    (hf : IntervalIntegrable (fun r : ℝ => r ^ k • f (r • x)) volume 0 1) (v : A) :
    radialIntegral k f x v = radialIntegral k (fun y => f y v) x := by
  unfold radialIntegral
  rw [ContinuousLinearMap.intervalIntegral_apply hf]
  rfl

end MeasureTheory
