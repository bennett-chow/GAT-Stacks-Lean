/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.FiniteVolumeVariation
import RicciFlow.Analysis.Integration.C2Green
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-!
# Exactly C2 spatial regularity in the actual heat-adjoint pairing

Continuous actual time derivatives and C2 spatial slices suffice for the
genuine signed pairing identity at interior times.
The metric, Laplacians, volume rate and all measures are the original objects.
-/

set_option autoImplicit false

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Curvature

/-- The genuine heat-adjoint pairing needs only continuous actual time
derivatives and C2 spatial slices at the differentiation time. Joint
spacetime smoothness of either scalar factor is not an input. -/
theorem heat_adjoint_pairing_hasDerivAt_C2
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u v du dv : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (J ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (J ×ˢ univ))
    (hdv : ContinuousOn (Function.uncurry dv) (J ×ˢ univ))
    (hu' : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hv' : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => v s x) (dv r x) r)
    {t : ℝ} (ht : t ∈ J)
    (hsu : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hsv : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t)) :
    HasDerivAt (fun r => ∫ x, u r x * v r x ∂riemannianVolumeMeasure (I := I) (M := M) (g r))
      (∫ x, (du t x - laplacian (LeviCivita (g t)) (g t) (u t) x) * v t x -
        u t x * (-dv t x - laplacian (LeviCivita (g t)) (g t) (v t) x -
          (1 / 2) * traceTimeDerivMetric I g t x * v t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) t := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hraw := hasDerivAt_integral_riemannianVolume_of_continuous_derivative g hJ hg
    (fun r x => u r x * v r x) (fun r x => du r x * v r x + u r x * dv r x)
    (hu.mul hv) ((hdu.mul hv).add (hu.mul hdv))
    (fun r hr x => (hu' r hr x).mul (hv' r hr x)) ht
  let A : M → ℝ := fun x => du t x * v t x + u t x * dv t x +
    (1 / 2) * traceTimeDerivMetric I g t x * (u t x * v t x)
  let B : M → ℝ := fun x => u t x * laplacian (LeviCivita (g t)) (g t) (v t) x -
    v t x * laplacian (LeviCivita (g t)) (g t) (u t) x
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    chartGramMatrix_joint_contMDiffOn g J hg α i j
  have htrace0 : ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric I g p.1 p.2)
      (J ×ˢ univ) := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ hgram
  have htrace : Continuous (fun x => traceTimeDerivMetric I g t x) :=
    htrace0.comp_continuous (f := fun x : M => (t, x))
      ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hcdu : Continuous (du t) := hdu.comp_continuous (f := fun x : M => (t, x))
    ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hcdv : Continuous (dv t) := hdv.comp_continuous (f := fun x : M => (t, x))
    ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hA : Integrable A (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    (((hcdu.mul hsv.continuous).add (hsu.continuous.mul hcdv)).add
      ((continuous_const.mul htrace).mul
        (hsu.continuous.mul hsv.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hlu : Continuous (laplacian (LeviCivita (g t)) (g t) (u t)) :=
    (contMDiff_laplacian_leviCivita_of_contMDiff_add_two (g t) 0 hsu).continuous
  have hlv : Continuous (laplacian (LeviCivita (g t)) (g t) (v t)) :=
    (contMDiff_laplacian_leviCivita_of_contMDiff_add_two (g t) 0 hsv).continuous
  have hB : Integrable B (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    ((hsu.continuous.mul hlv).sub (hsv.continuous.mul hlu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ x, B x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) = 0 :=
    RicciFlow.Analysis.Integration.integral_mul_laplacian_sub_eq_zero_C2 (g t) hsu hsv
  apply hraw.congr_deriv
  calc
    _ = ∫ x, A x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := rfl
    _ = ∫ x, A x + B x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := by
      rw [integral_add hA hB, hzero, add_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [A, B]
      ring

end DifferentialGeometry.Analysis.Parabolic
