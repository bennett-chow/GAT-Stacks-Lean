/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry

/-!
# Original pointed Nash entropy under parabolic rescaling

The metric, actual Riemannian source volume, supplied kernel and both
physical times are rescaled together. The inverse volume density factor
cancels the measure factor, and its logarithm cancels the time normalization.
This is the original-reference identity used in the normalization step of
Bamler I, arXiv:2008.07093v3, Theorem 10.2.

No Ricci equation or metric time regularity is needed for the identity.
The full rescaled-kernel producer is a separate geometric theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Parabolic rescaling preserves the original pointed Nash entropy of the
same actual kernel, including either outer time face of its closed slab. -/
theorem pointedNashEntropy_parabolic_rescale
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) (x : M) :
    pointedNashEntropy (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (s - t₀)) (c * (t - t₀)) x =
        pointedNashEntropy g K s t x := by
  let q : ℝ := c ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hq : 0 < q := Real.rpow_pos_of_pos hc _
  have hs : t₀ + c * (s - t₀) / c = s := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have ht : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hk (y : M) :
      rescaledKernel (Module.finrank ℝ E) K c t₀ x
          (c * (t - t₀)) y (c * (s - t₀)) = q * K x t y s := by
    simp only [rescaledKernel, hs, ht, q]
  have hlog : Continuous (fun y => Real.log (K x t y s)) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)).log
        (fun y => (hK.positive s t has hst htb x y).ne')
  have hconst := hK.integrableEarlier s t has hst htb x
    (fun _ => Real.log q) continuous_const
  have hent := hK.integrableEarlier s t has hst htb x _ hlog
  have hint :
      (∫ y, rescaledKernel (Module.finrank ℝ E) K c t₀ x
          (c * (t - t₀)) y (c * (s - t₀)) *
        Real.log (rescaledKernel (Module.finrank ℝ E) K c t₀ x
          (c * (t - t₀)) y (c * (s - t₀)))
        ∂sliceVolume (rescaledMetricFamily g c hc t₀) (c * (s - t₀))) =
      Real.log q + ∫ y, K x t y s * Real.log (K x t y s) ∂sliceVolume g s := by
    calc
      _ = ∫ y, q * (K x t y s * Real.log (q * K x t y s))
          ∂sliceVolume (rescaledMetricFamily g c hc t₀) (c * (s - t₀)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by simp only [hk, mul_assoc]
      _ = ∫ y, K x t y s * Real.log (q * K x t y s) ∂sliceVolume g s := by
        simpa only [hs, q] using integral_inverseVolume_rescaled
          g c hc t₀ (c * (s - t₀))
          (fun y => K x t y s * Real.log (q * K x t y s))
      _ = ∫ y, K x t y s * Real.log q + K x t y s * Real.log (K x t y s)
          ∂sliceVolume g s := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change K x t y s * Real.log (q * K x t y s) =
            K x t y s * Real.log q + K x t y s * Real.log (K x t y s)
          rw [Real.log_mul hq.ne' (hK.positive s t has hst htb x y).ne', mul_add]
      _ = _ := by
        rw [integral_add hconst hent, integral_mul_const, hK.mass s t has hst htb x,
          one_mul]
  have htime :
      Real.log (4 * Real.pi * (c * (t - t₀) - c * (s - t₀))) =
        Real.log c + Real.log (4 * Real.pi * (t - s)) := by
    rw [show 4 * Real.pi * (c * (t - t₀) - c * (s - t₀)) =
        c * (4 * Real.pi * (t - s)) by ring,
      Real.log_mul hc.ne' (by positivity)]
  unfold pointedNashEntropy
  rw [hint, htime, show Real.log q =
    (-(Module.finrank ℝ E : ℝ) / 2) * Real.log c from Real.log_rpow hc _]
  ring

end RicciFlow.Bamler.Entropy
