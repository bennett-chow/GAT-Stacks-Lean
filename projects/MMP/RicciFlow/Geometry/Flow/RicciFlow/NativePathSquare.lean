/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartDistance

/-! # A quadratic inequality along the volume path -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Transport every scalar quadratic along the interval, allowing
the derivative witnesses to be chosen separately at each interior
point. No endpoint derivative or strict positivity is needed. -/
def nativePathSquareContract : Prop :=
  ∀ (F G : ℝ → ℝ) (A : ℝ), ContinuousOn F (Icc 0 1) → ContinuousOn G (Icc 0 1) →
    (∀ s ∈ Ioo (0 : ℝ) 1, ∃ f g : ℝ, HasDerivAt F f s ∧ HasDerivAt G g s ∧
      ∀ t : ℝ, 0 ≤ A * (t * t) - 2 * f * t - g) →
    (F 1 - F 0) ^ 2 ≤ A * (G 0 - G 1)

/-- Test each constant slope separately before taking the
discriminant. This keeps the endpoint difference with its sign. -/
theorem native_path_square : nativePathSquareContract := by
  intro F G A hF hG hs
  have h (t : ℝ) :
      0 ≤ A * (t * t) + (-2 * (F 1 - F 0)) * t + (G 0 - G 1) := by
    let H := fun s => A * (t * t) * s - 2 * F s * t - G s
    have hc : ContinuousOn H (Icc 0 1) :=
      ((continuousOn_const.mul continuousOn_id).sub
        ((continuousOn_const.mul hF).mul continuousOn_const)).sub hG
    have hd (s : ℝ) (hs' : s ∈ interior (Icc (0 : ℝ) 1)) :
        ∃ d : ℝ, HasDerivAt H d s ∧ 0 ≤ d := by
      rw [interior_Icc] at hs'
      obtain ⟨f, g, hf, hg, hfg⟩ := hs s hs'
      refine ⟨_, ((((hasDerivAt_id' s).const_mul (A * (t * t))).sub
        ((hf.const_mul 2).mul_const t)).sub hg), ?_⟩
      simpa only [mul_one] using hfg t
    have hm : MonotoneOn H (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
      · intro s hsi
        obtain ⟨_, hds, _⟩ := hd s hsi
        exact hds.differentiableAt.differentiableWithinAt
      intro s hsi
      obtain ⟨_, hds, he⟩ := hd s hsi
      rwa [hds.deriv]
    have he := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    unfold H at he
    linarith only [he]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end DifferentialGeometry.PDE.RicciFlow
end
