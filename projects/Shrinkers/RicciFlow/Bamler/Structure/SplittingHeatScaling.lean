/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting
import RicciFlow.Bamler.Structure.SplittingBandScaling
import RicciFlow.Analysis.Heat.Evolving.KernelSpacetimeScaling
import RicciFlow.Analysis.Parabolic.HeatResidualScaling

/-! # Exact normalized heat-error invariance with endpoint derivatives -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full normalized weak heat error is invariant under actual
parabolic metric, density and coordinate rescaling. Derivatives remain
within their original closed bands, including both endpoints. No heat
kernel equation, Ricci equation or metric-family regularity is assumed. -/
theorem splittingHeatError_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T : ℝ) {ε r : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) :
    splittingHeatError (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p
      (fun t x => Real.sqrt c * u (t₀ + t / c) x) =
      splittingHeatError g K T ε r p u := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  let G := rescaledMetricFamily g c hc t₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  let u' := fun t x => Real.sqrt c * u (t₀ + t / c) x
  let α := Real.sqrt c / c
  let f (t : ℝ) (x : M) := ENNReal.ofReal
    |derivWithin (fun s => u s x) A t - sliceLaplacian g t (u t) x|
  let f' (t : ℝ) (x : M) := ENNReal.ofReal
    |derivWithin (fun s => u' s x) B t - sliceLaplacian G t (u' t) x|
  have hα : 0 ≤ α := div_nonneg (Real.sqrt_nonneg c) hc.le
  have hband : (fun t : ℝ => t₀ + t / c) ⁻¹' A = B :=
    preimage_splitting_band_rescaled hc t₀ T ε r
  have hmaps : MapsTo (fun t : ℝ => t₀ + t / c) B A :=
    fun t ht => (Set.ext_iff.mp hband t).mpr ht
  have hB : UniqueDiffOn ℝ B := uniqueDiffOn_Icc
    (splitting_time_order (T := c * (T - t₀)) hε.1 hε.2
      (mul_pos (Real.sqrt_pos.mpr hc) hr)).1
  have hf (t : ℝ) (ht : t ∈ B) (x : M) :
      f' t x = ENNReal.ofReal α * f (t₀ + t / c) x := by
    have hat := hmaps ht
    have hs : ContMDiff I 𝓘(ℝ) 2 (u (t₀ + t / c)) :=
      (splitting_component_contMDiff hu hat).of_le (by simp)
    have hd : DifferentiableWithinAt ℝ (fun s => u s x) A (t₀ + t / c) := by
      have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s => u s x) A :=
        hu.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hh => ⟨hh, mem_univ x⟩)
      exact hh.contDiffOn.differentiableOn (by simp) _ hat
    have he := heat_residualWithin_rescaled (g (t₀ + t / c)) u hc t₀ (Real.sqrt c) t x
      (hB t ht) hmaps hs hd
    dsimp only [f', f, G, u', rescaledMetricFamily, sliceLaplacian]
    rw [he, abs_mul, abs_of_nonneg hα, ENNReal.ofReal_mul hα]
  let V := ∫⁻ t in B, ∫⁻ x, f (t₀ + t / c) x
    ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t
  have hnew : (∫⁻ t in B, ∫⁻ x, f' t x
      ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) = ENNReal.ofReal α * V := by
    calc
      _ = ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal α * f (t₀ + t / c) x
          ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        exact lintegral_congr (hf t ht)
      _ = _ := by simp only [V, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htrans : ENNReal.ofReal c⁻¹ * V =
      ∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t := by
    have hh := conjugate_spacetime_lintegral_rescaled g K hc t₀ T p A f
    rw [hband] at hh
    simpa only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hh
  have hfactor : (Real.sqrt c * r)⁻¹ * α = r⁻¹ * c⁻¹ := by
    calc
      _ = r⁻¹ * ((Real.sqrt c)⁻¹ * Real.sqrt c) * c⁻¹ := by
        dsimp only [α]
        simp only [mul_inv_rev, div_eq_mul_inv]
        ring
      _ = _ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', mul_one]
  have hfactorE : ENNReal.ofReal (Real.sqrt c * r)⁻¹ * ENNReal.ofReal α =
      ENNReal.ofReal r⁻¹ * ENNReal.ofReal c⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg c) hr.le)),
      hfactor, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  change ENNReal.ofReal (Real.sqrt c * r)⁻¹ *
      (∫⁻ t in B, ∫⁻ x, f' t x ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) =
    ENNReal.ofReal r⁻¹ * (∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t)
  rw [hnew, ← mul_assoc, hfactorE, mul_assoc, htrans]

end RicciFlow.Bamler.Structure
