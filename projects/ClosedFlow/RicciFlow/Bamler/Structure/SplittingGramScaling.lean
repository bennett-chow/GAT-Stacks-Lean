/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingCoordinatesScaling
import RicciFlow.Analysis.Heat.Evolving.KernelSpacetimeScaling
import RicciFlow.Geometry.Operator.Gradient.PairingScaling

/-! # Exact normalized Gram-error invariance -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both the actual conjugate measure and the coordinate Gram matrix
transform canonically, so the complete normalized error is unchanged.
No kernel equation or flow equation is required; infinite errors and
empty bands are included. -/
theorem splittingGramError_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T ε r : ℝ) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) (i j : Fin k) :
    splittingGramError (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p (rescaledSplittingCoordinates c t₀ y) i j =
      splittingGramError g K T ε r p y i j := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  let G := rescaledMetricFamily g c hc t₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  let y' := rescaledSplittingCoordinates c t₀ y
  let f (t : ℝ) (x : M) := ENNReal.ofReal |(g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
    (if i = j then 1 else 0)|
  let f' (t : ℝ) (x : M) := ENNReal.ofReal |(G t).inner x
    (gradientFun (G t) (y' i t) x) (gradientFun (G t) (y' j t) x) -
    (if i = j then 1 else 0)|
  have hband : (fun t : ℝ => t₀ + t / c) ⁻¹' A = B :=
    preimage_splitting_band_rescaled hc t₀ T ε r
  have hf (t : ℝ) (ht : t ∈ B) (x : M) : f' t x = f (t₀ + t / c) x := by
    have hat : t₀ + t / c ∈ A := (Set.ext_iff.mp hband t).mpr ht
    have hdiff (l : Fin k) : MDifferentiableAt I 𝓘(ℝ) (y l (t₀ + t / c)) x :=
      (splitting_component_contMDiff (hy l) hat).mdifferentiableAt (by simp)
    have hgrad (l : Fin k) : gradientFun (g (t₀ + t / c)) (y' l t) x =
        Real.sqrt c • gradientFun (g (t₀ + t / c)) (y l (t₀ + t / c)) x :=
      gradientFun_const_smul _ _ (hdiff l)
    dsimp only [f', f, G, rescaledMetricFamily]
    rw [gradient_pairing_scaleMetric, hgrad i, hgrad j]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have he (v : ℝ) : c⁻¹ * (Real.sqrt c * (Real.sqrt c * v)) = v := by
      rw [← mul_assoc (Real.sqrt c), ← pow_two, Real.sq_sqrt hc.le]
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [he]
  have hraw : ENNReal.ofReal c⁻¹ *
      (∫⁻ t in B, ∫⁻ x, f' t x ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) =
        ∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t := by
    have hh := conjugate_spacetime_lintegral_rescaled g K hc t₀ T p A f
    rw [hband] at hh
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
    rw [← hh]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact lintegral_congr (hf t ht)
  have hfactor : (Real.sqrt c * r)⁻¹ ^ 2 = c⁻¹ * r⁻¹ ^ 2 := by
    rw [mul_inv_rev, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hc.le]
    ring
  change ENNReal.ofReal ((Real.sqrt c * r)⁻¹ ^ 2) *
      (∫⁻ t in B, ∫⁻ x, f' t x ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) =
    ENNReal.ofReal (r⁻¹ ^ 2) * (∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t)
  rw [hfactor, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    mul_assoc, mul_left_comm, hraw]

end RicciFlow.Bamler.Structure
