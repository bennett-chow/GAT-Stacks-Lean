/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.KernelOverlap

/-! # Dimensional cancellation in the kernel-overlap distance bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Matching dimensional factors in the kernel upper bounds and positive
overlap cancel. The actual Wasserstein distance is then at most a fixed
coefficient times the radius. The common density scale is arbitrary. -/
theorem IsHnCenter.wassersteinOne_le_of_scaled_kernel_overlap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s T₀ T₁ U V c d r L₀ L₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hs₀ : s < T₀) (h₀b : T₀ ≤ b) (hs₁ : s < T₁) (h₁b : T₁ ≤ b)
    {p q z w : M} (hz : IsHnCenter g K p T₀ s z) (hw : IsHnCenter g K q T₁ s w)
    (hr : 0 < r) (hd : 0 < d) (hL₀ : T₀ - s ≤ L₀ * r ^ 2)
    (hL₁ : T₁ - s ≤ L₁ * r ^ 2)
    (hU : ∀ x, K p T₀ x s ≤ U / d) (hV : ∀ x, K q T₁ x s ≤ V / d)
    (hc : 0 < c) (hoverlap : c / d ≤ ∫ x, K p T₀ x s * K q T₁ x s ∂sliceVolume g s) :
    (riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has hs₀.le h₀b p)
      (conjugateKernelProbability g K hK has hs₁.le h₁b q)).toReal ≤
      r * (Real.sqrt (Hn (Module.finrank ℝ E) * L₀) +
        Real.sqrt (Hn (Module.finrank ℝ E) * L₁) +
        Real.sqrt ((2 * V * (Hn (Module.finrank ℝ E) * L₀) +
          2 * U * (Hn (Module.finrank ℝ E) * L₁)) / c)) := by
  let H := Hn (Module.finrank ℝ E)
  have hH : 0 < H := Hn_pos _
  have hU0 : 0 ≤ U := (mul_pos (hK.positive s T₀ has hs₀ h₀b p p) hd).le.trans
    ((le_div_iff₀ hd).mp (hU p))
  have hV0 : 0 ≤ V := (mul_pos (hK.positive s T₁ has hs₁ h₁b q p) hd).le.trans
    ((le_div_iff₀ hd).mp (hV p))
  have hbase := hz.wassersteinOne_le_of_kernel_overlap hK has hs₀ h₀b hs₁ h₁b hw
    hU hV (div_pos hc hd) hoverlap
  have hroot (τ L : ℝ) (hτ : τ ≤ L * r ^ 2) :
      Real.sqrt (H * τ) ≤ r * Real.sqrt (H * L) := by
    calc
      _ ≤ Real.sqrt (H * (L * r ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ hH.le)
      _ = _ := by
        rw [← mul_assoc, mul_comm (H * L), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hmoment₀ := mul_le_mul_of_nonneg_left hL₀
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV0) hH.le)
  have hmoment₁ := mul_le_mul_of_nonneg_left hL₁
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hU0) hH.le)
  have hnum : 2 * V * (H * (T₀ - s)) + 2 * U * (H * (T₁ - s)) ≤
      (2 * V * (H * L₀) + 2 * U * (H * L₁)) * r ^ 2 := by
    nlinarith only [hmoment₀, hmoment₁]
  have hsep : Real.sqrt ((2 * (V / d) * (H * (T₀ - s)) +
      2 * (U / d) * (H * (T₁ - s))) / (c / d)) ≤
      r * Real.sqrt ((2 * V * (H * L₀) + 2 * U * (H * L₁)) / c) := by
    have heq : (2 * (V / d) * (H * (T₀ - s)) +
        2 * (U / d) * (H * (T₁ - s))) / (c / d) =
        (2 * V * (H * (T₀ - s)) + 2 * U * (H * (T₁ - s))) / c := by
      field_simp
    rw [heq]
    calc
      _ ≤ Real.sqrt (((2 * V * (H * L₀) + 2 * U * (H * L₁)) * r ^ 2) / c) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum hc.le)
      _ = _ := by
        rw [mul_div_right_comm, mul_comm _ (r ^ 2),
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hh := hbase.trans (add_le_add (add_le_add (hroot _ _ hL₀) (hroot _ _ hL₁)) hsep)
  convert hh using 1
  dsimp only [H]
  ring

end RicciFlow.Analysis.Heat.Evolving
