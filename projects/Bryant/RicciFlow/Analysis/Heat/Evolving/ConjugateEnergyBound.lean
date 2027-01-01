/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConjugateEnergy
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # Conjugate energy controlled by a bounded test and its heat residual -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded smooth test has final square energy plus twice its accumulated
gradient energy bounded by its initial square energy and twice the bound
times its actual L1 heat residual. All integrability is derived, and the
residual uses only derivatives within the original closed time band. -/
theorem conjugate_square_energy_le_of_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hbound : ∀ t ∈ Icc s d, ∀ x, |u t x| ≤ C) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ x, u d x ^ 2 ∂ν d) +
        2 * (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t) ≤
      (∫ x, u s x ^ 2 ∂ν s) +
        2 * C * (∫ t in s..d, ∫ x,
          |derivWithin (fun r => u r x) (Icc s d) t -
            laplacian (LeviCivita (g t)) (g t) (u t) x| ∂ν t) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => u t x * R t x) (fun t x => |R t x|) (fun _ _ => 0)
    (hu.continuousOn.mul hRc) hRc.abs continuousOn_const C (fun t ht x => by
      rw [add_zero]
      calc
        u t x * R t x ≤ |u t x * R t x| := le_abs_self _
        _ = |u t x| * |R t x| := abs_mul _ _
        _ ≤ C * |R t x| := mul_le_mul_of_nonneg_right (hbound t ht x) (abs_nonneg _))
  simp only [integral_zero, intervalIntegral.integral_zero, add_zero] at hb
  rw [conjugate_square_energy hK hg has hsd hdT hTb p u hu]
  dsimp only [R] at hb
  nlinarith only [hb]

end RicciFlow.Analysis.Heat.Evolving
