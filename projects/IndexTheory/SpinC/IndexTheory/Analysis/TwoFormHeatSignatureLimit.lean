import IndexTheory.Analysis.TwoFormHeatKernelSignature
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The de Rham signature from a bounded small-time limit of the star trace

The integrated star trace of the actual heat kernel is the de Rham signature at
every positive time. A uniformly bounded pointwise small-time limit of the
diagonal star trace therefore integrates to the signature. The bound and the
pointwise limit are hypotheses here; this theorem does not prove the local
heat-kernel asymptotic.
-/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If the diagonal star trace of the actual two-form heat kernel is uniformly
bounded for small positive times and converges pointwise to a density as time
tends to zero, then the signature of the de Rham wedge pairing is the integral
of that density. Only the uniform bound and the pointwise limit are supplied by
the caller; the heat trace identity is the actual spectral theorem. -/
theorem deRham_signature_eq_integral_of_tendsto_twoFormHeatKernel_starTrace
    (ρ : M → ℝ) (t₀ B : ℝ) (ht₀ : 0 < t₀)
    (hB : ∀ (t : ℝ) (ht : 0 < t), t ≤ t₀ → ∀ x : M,
      |LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap| ≤ B)
    (hlim : ∀ x : M, Tendsto (fun t : ℝ => if ht : 0 < t then
        LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp
            (twoFormHeatKernel g o t ht x x)).toLinearMap else 0)
      (𝓝[>] 0) (𝓝 (ρ x))) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      ∫ x, ρ x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let F : ℝ → M → ℝ := fun t x => if ht : 0 < t then
    LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap else 0
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 t₀ := Ioc_mem_nhdsGT ht₀
  have hF (t : ℝ) (ht : 0 < t) : F t = fun x =>
      LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap := by
    funext x
    exact dite_eq_left ht
  have hmeas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F t) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    filter_upwards [hpos] with t ht
    rw [hF t ht]
    exact (continuous_twoFormHeatKernel_starTrace g o t ht).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, ‖F t x‖ ≤ B := by
    filter_upwards [hsmall] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [hF t ht.1, Real.norm_eq_abs]
    exact hB t ht.1 ht.2 x
  have hint := tendsto_integral_filter_of_dominated_convergence (fun _ : M => B)
    hmeas hbound (integrable_const B) (Eventually.of_forall hlim)
  have hconst : (fun t => ∫ x, F t x ∂riemannianVolumeMeasure (I := I) (M := M) g)
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ =>
        (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
          (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) := by
    filter_upwards [hpos] with t ht
    rw [hF t ht]
    exact integral_twoFormHeatKernel_starTrace_eq_deRham_signature g o t ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hint

end IndexTheory.Analysis
