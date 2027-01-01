/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartAnalytic

/-! # Projective Levi positivity and injectivity -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Positivity of the projective logarithmic Levi form
detects the injectivity of the normalized lift derivative. -/
def nativeDiscLeviInjectionContract : Prop :=
  ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (W : E → ι → ℂ) (x : E), AnalyticAt ℂ W x → (∃ i, W x i ≠ 0) →
    (∀ v, v ≠ 0 → 0 < nativeDiscLevi (fun z => Real.log (∑ i, ‖W z i‖ ^ 2)) x v) →
    Function.Injective (fderiv ℂ W x)

/-- Pull back the smooth logarithmic norm near the nonzero
coordinate vector. A kernel direction would have zero Levi form. -/
theorem native_disc_levi_injection : nativeDiscLeviInjectionContract := by
  intro E ι _ _ _ W x hw hn hp
  let f := fun y : ι → ℂ => Real.log (∑ i, ‖y i‖ ^ 2)
  have hf : ContDiffAt ℝ 2 f (W x) :=
    (native_disc_log_sum (fun i (y : ι → ℂ) => y i) (W x)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).contDiff.contDiffAt)
      hn).1
  have he := (native_disc_pullback W f x hw.contDiffAt hf).2
  intro u v huv
  by_contra h
  have h₀ : fderiv ℂ W x (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h₁ : 0 < nativeDiscLevi (f ∘ W) x (u - v) := hp _ (sub_ne_zero.mpr h)
  rw [he, h₀] at h₁
  simp [nativeDiscLevi] at h₁

end DifferentialGeometry.PDE.RicciFlow
end
