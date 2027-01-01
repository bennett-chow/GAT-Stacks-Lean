/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Bamler.Structure.SplittingGramScaling
import RicciFlow.Analysis.Parabolic.HeatResidualScaling

/-! # Parabolic transport of actual strong splitting coordinates -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Parabolic transport preserves closed-band heat equations, the full
Gram error and every zero-mean condition. The transported functions are
exactly the original coordinates multiplied by sqrt(c), at affine time. -/
theorem IsStrongSplittingMap.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T ε r p y)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsStrongSplittingMap (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p (rescaledSplittingCoordinates c t₀ y) := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  have hmaps : MapsTo (fun t : ℝ => t₀ + t / c) B A :=
    fun t ht => (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) t).mpr ht
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_Icc (splitting_time_order hε.1 hε.2 hr).1
  have hB : UniqueDiffOn ℝ B := uniqueDiffOn_Icc
    (splitting_time_order (T := c * (T - t₀)) hε.1 hε.2
      (mul_pos (Real.sqrt_pos.mpr hc) hr)).1
  have hsmooth := rescaledSplittingCoordinates_smooth hc t₀ hy.smooth
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · intro i t ht x
    have hat := hmaps ht
    have hold := hy.heat i (t₀ + t / c) hat x
    have hnew : DifferentiableWithinAt ℝ
        (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t := by
      have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
          (fun s => rescaledSplittingCoordinates c t₀ y i s x) B :=
        (hsmooth i).comp (contMDiffOn_id.prodMk contMDiffOn_const)
          (fun _ hh => ⟨hh, mem_univ x⟩)
      exact hh.contDiffOn.differentiableOn (by simp) _ ht
    apply hnew.hasDerivWithinAt.congr_deriv
    have he := heat_residualWithin_rescaled (g (t₀ + t / c)) (y i) hc t₀
      (Real.sqrt c) t x (hB t ht) hmaps
      ((splitting_component_contMDiff (hy.smooth i) hat).of_le (by simp))
      hold.differentiableWithinAt
    have hzero : derivWithin (fun s => y i s x) A (t₀ + t / c) -
        sliceLaplacian g (t₀ + t / c) (y i (t₀ + t / c)) x = 0 := by
      rw [hold.derivWithin (hA _ hat), sub_self]
    have hh : derivWithin (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t -
        sliceLaplacian (rescaledMetricFamily g c hc t₀) t
          (rescaledSplittingCoordinates c t₀ y i t) x = 0 := by
      exact he.trans ((congrArg (fun v : ℝ => (Real.sqrt c / c) * v) hzero).trans
        (mul_zero _))
    exact sub_eq_zero.mp hh
  · intro i j
    rw [splittingGramError_rescaled g K hc t₀ T ε r p y hy.smooth i j]
    exact hy.gram i j
  · intro i t ht
    have hat := hmaps ht
    have he : c * (t₀ + t / c - t₀) = t := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    have hμ := conjugateKernelMeasure_rescaled g K hc t₀ T (t₀ + t / c) p
    rw [he] at hμ
    change (∫ x, Real.sqrt c * y i (t₀ + t / c) x ∂_) = 0
    rw [hμ, integral_const_mul, hy.mean i (t₀ + t / c) hat, mul_zero]

/-- Existence of strong splitting transports the original witness,
retaining the source's signed dimension convention. -/
theorem IsStronglySplit.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℤ} (h : IsStronglySplit g K T ε r p k)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsStronglySplit (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨rescaledSplittingCoordinates c t₀ y, hy.rescaled hc t₀ hε hr⟩

end RicciFlow.Bamler.Structure
