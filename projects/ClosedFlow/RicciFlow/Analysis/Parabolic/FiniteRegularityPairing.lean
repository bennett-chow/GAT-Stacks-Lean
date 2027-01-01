/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.DivergenceTheorem.FiniteRegularity
import RicciFlow.Analysis.Integration.Measure.TimeC1Variation

/-! # Adjoint pairing under finite regularity

Time-C1 integrands and C2 spatial slices suffice. The proof uses actual volume
variation, the actual adjoint PDE and the finite-C2 Green identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_mul_hasDerivAt_of_adjoint_heat_finiteRegularity
    {g : ℝ → SmoothRiemannianMetric I M} {u v : ℝ → M → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hud : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1) (U ×ˢ univ))
    (hut : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => u r x) s)
    (hus : ContMDiff I 𝓘(ℝ) 2 (u t))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    (hvd : ContinuousOn (fun p : ℝ × M => deriv (fun s => v s p.2) p.1) (U ×ˢ univ))
    (hvt : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => v r x) s)
    (hvs : ContMDiff I 𝓘(ℝ) 2 (v t))
    (hheat : ∀ x, HasDerivAt (fun r => v r x)
      (-laplacian (LeviCivita (g t)) (g t) (v t) x -
        (1/2) * traceTimeDerivMetric I g t x * v t x) t) :
    HasDerivAt (fun r => ∫ x, u r x * v r x ∂riemannianMeasureFamily g r)
      (∫ x, (deriv (fun r => u r x) t - laplacian (LeviCivita (g t)) (g t) (u t) x) *
        v t x ∂riemannianMeasureFamily g t) t := by
  let : IsFiniteMeasure (riemannianMeasureFamily g t) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hdu : Continuous (fun x => deriv (fun r => u r x) t) :=
    hud.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hi₁ : Integrable (fun x => deriv (fun r => u r x) t * v t x)
      (riemannianMeasureFamily g t) :=
    (hdu.mul hvs.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x => u t x * laplacian (LeviCivita (g t)) (g t) (v t) x)
      (riemannianMeasureFamily g t) :=
    Continuous.integrable_of_hasCompactSupport
      (hus.continuous.mul (laplacian_continuous_of_contMDiff_two (g t) hvs))
      (HasCompactSupport.of_compactSpace _)
  have hi₃ : Integrable (fun x => v t x * laplacian (LeviCivita (g t)) (g t) (u t) x)
      (riemannianMeasureFamily g t) :=
    Continuous.integrable_of_hasCompactSupport
      (hvs.continuous.mul (laplacian_continuous_of_contMDiff_two (g t) hus))
      (HasCompactSupport.of_compactSpace _)
  have h := first_variation_of_pairing_timeC1 hU ht hg hu hud hut hv hvd hvt
  apply h.congr_deriv
  have he₁ : (fun x => deriv (fun r => u r x) t * v t x + u t x * deriv (fun r => v r x) t +
      (1/2) * traceTimeDerivMetric I g t x * (u t x * v t x)) =
      fun x => deriv (fun r => u r x) t * v t x -
        u t x * laplacian (LeviCivita (g t)) (g t) (v t) x := by
    funext x
    rw [(hheat x).deriv]
    ring
  have he₂ : (fun x => (deriv (fun r => u r x) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x) * v t x) =
      fun x => deriv (fun r => u r x) t * v t x -
        v t x * laplacian (LeviCivita (g t)) (g t) (u t) x := by funext x; ring
  rw [he₁, he₂, integral_sub hi₁ hi₂, integral_sub hi₁ hi₃]
  congr 1
  exact green_second_of_contMDiff_two (g t) hus hvs
end DifferentialGeometry.Analysis.Parabolic
