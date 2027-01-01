/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.Bamler.Entropy.ParabolicScaling
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracketScaling

/-! # Exact scaling of the actual scalar selfsimilarity error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar-error integral, including its actual pointed Nash anchor,
is unchanged at corresponding physical times. Only the original kernel
contract and the physical anchor/slice domains are needed. -/
theorem selfsimilarScalarError_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < T) (hTb : T ≤ b)
    (hr : 0 < r) (har : a ≤ T - r ^ 2) {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (p : M) :
    selfsimilarScalarError (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) (Real.sqrt c * r) p (c * (s - t₀)) =
      selfsimilarScalarError g K T r p s := by
  let G := rescaledMetricFamily g c hc t₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  have htime (t : ℝ) : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hpot : kernelPotential G K' (c * (s - t₀)) (c * (T - t₀)) p =
      kernelPotential g K s T p := by
    funext x
    exact kernelPotential_rescaled g K hc hst t₀ p x (hK.positive s T has hst hTb p x).ne'
  have hanchor : pointedNashEntropy G K'
      (c * (T - t₀) - (Real.sqrt c * r) ^ 2) (c * (T - t₀)) p =
      pointedNashEntropy g K (T - r ^ 2) T p := by
    have he : c * (T - t₀) - (Real.sqrt c * r) ^ 2 = c * (T - r ^ 2 - t₀) := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      ring
    rw [he]
    exact pointedNashEntropy_rescaled hK har (sub_lt_self T (sq_pos_of_pos hr)) hTb hc t₀ p
  have hgap : c * (T - t₀) - c * (s - t₀) = c * (T - s) := by ring
  unfold selfsimilarScalarError
  rw [conjugateKernelMeasure_rescaled]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal |perelmanDifferentialBracket (G (c * (s - t₀)))
      (c * (T - t₀) - c * (s - t₀))
      (kernelPotential G K' (c * (s - t₀)) (c * (T - t₀)) p) x -
      pointedNashEntropy G K' (c * (T - t₀) - (Real.sqrt c * r) ^ 2)
        (c * (T - t₀)) p| = _
  rw [hpot, hanchor, hgap]
  dsimp only [G, rescaledMetricFamily]
  rw [htime]
  rw [perelmanDifferentialBracket_scaleMetric (g s)
    ((kernelPotential_contMDiff hK has hst hTb p).contMDiffAt.of_le (by simp)) hc]

end RicciFlow.Bamler.Structure
