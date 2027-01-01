/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Structure.SplittingBandScaling
import RicciFlow.Analysis.Heat.Evolving.KernelSpacetimeScaling
import RicciFlow.Bamler.Entropy.ParabolicScaling
import RicciFlow.Geometry.Curvature.SolitonScaling

/-! # Invariance of the full integrated selfsimilar tensor defect -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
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

/-- The actual tensor-error integral is unchanged under canonical
parabolic rescaling. The full original band lies in the actual kernel
slab, so the potential identity uses genuine positive density. No Ricci
equation or separately assumed rescaled kernel contract is required. -/
theorem selfsimilarTensorError_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (ha : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (p : M) :
    selfsimilarTensorError (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p = selfsimilarTensorError g K T ε r p := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  let G := rescaledMetricFamily g c hc t₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  let f (t : ℝ) (x : M) := ENNReal.ofReal ((T - t) * normSq0S (g t) x 2
    (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t T p) x -
      (1 / (2 * (T - t))) • metricTensor0S (g t) x))
  have hband : (fun t : ℝ => t₀ + t / c) ⁻¹' A = B :=
    preimage_splitting_band_rescaled hc t₀ T ε r
  have he (t : ℝ) : c * (t₀ + t / c - t₀) = t := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have hpoint (t : ℝ) (ht : t ∈ B) (x : M) :
      ENNReal.ofReal ((c * (T - t₀) - t) * normSq0S (G t) x 2
        (metricRicciAt (G t) x + hessTensorAt (G t)
          (kernelPotential G K' t (c * (T - t₀)) p) x -
          (1 / (2 * (c * (T - t₀) - t))) • metricTensor0S (G t) x)) =
        ENNReal.ofReal c⁻¹ * f (t₀ + t / c) x := by
    have hat : t₀ + t / c ∈ A := (Set.ext_iff.mp hband t).mpr ht
    have has : a ≤ t₀ + t / c := ha.trans hat.1
    have hst : t₀ + t / c < T := hat.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
    have hpot : kernelPotential G K' t (c * (T - t₀)) p =
        kernelPotential g K (t₀ + t / c) T p := by
      funext y
      simpa only [he] using kernelPotential_rescaled g K hc hst t₀ p y
        (hK.positive _ T has hst hTb p y).ne'
    have hgap : c * (T - t₀) - t = c * (T - (t₀ + t / c)) := by
      rw [mul_sub, mul_sub, mul_add, mul_div_cancel₀ _ hc.ne']
      ring
    rw [hpot, hgap]
    dsimp only [G, rescaledMetricFamily]
    rw [weighted_soliton_defect_scaleMetric, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  have hh := conjugate_spacetime_lintegral_rescaled g K hc t₀ T p A f
  rw [hband] at hh
  change (∫⁻ t in B, ∫⁻ x, _ ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) = _
  calc
    _ = ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal c⁻¹ * f (t₀ + t / c) x
        ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact lintegral_congr (hpoint t ht)
    _ = _ := hh

end RicciFlow.Bamler.Structure
