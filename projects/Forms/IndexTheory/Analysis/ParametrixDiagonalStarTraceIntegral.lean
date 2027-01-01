import IndexTheory.Analysis.ParametrixDiagonalStarTrace
import IndexTheory.Geometry.WhitneyFormOperator
import IndexTheory.Geometry.WhitneyFormEmbedding

/-!
# Integrated diagonal star-trace limit for two-form parametrices

The diagonal star trace `tr(⋆_x ∘ G(x, x))` equals the trace of `⋆̃_x ∘ G̃(x, x)` in Whitney
coordinates, so it is continuous when the transferred kernel is. For a two-form kernel within
`C t ‖β‖` of the true heat kernel on the diagonal, `∫ φ tr(⋆ G_t(x, x)) dμ → ∫ φ L dμ` for every
integrable weight `φ` and any measure `μ` (e.g. the Riemannian volume, or its restriction to `K`).
-/

noncomputable section

namespace IndexTheory

section ParametrixDiagonalStarTraceIntegral
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open IndexTheory.Analysis
open scoped Manifold ContDiff BigOperators

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

private local instance pdsiFD (x : M) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))).finiteDimensional_of_finite

private local instance pdsiFDW (W : Whitney.Data Euclidean4 M) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

omit [CompactSpace M] in
/-- The star trace of a kernel on the diagonal, read in Whitney coordinates:
`tr(⋆_x ∘ G(x, x)) = tr(⋆̃_x ∘ G̃(x, x))`. -/
theorem starTrace_eq_trace_opCoord_transfer (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (G : M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp (G x x)).toLinearMap =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)
        ((W.opCoord (metricHodgeStarTwoForm g o).toLinearMap x).comp
          (W.transfer 2 G x x)).toLinearMap := by
  let S := metricHodgeStarTwoFormEndomorphism g o x
  let T := W.transfer 2 G x x
  have hG : G x x = (W.ρ 2 x).comp (T.comp (W.ι 2 x)) := (W.ρ_transfer_ι 2 G x x).symm
  have hop : (W.ι 2 x).comp (S.comp (W.ρ 2 x)) =
      W.opCoord (metricHodgeStarTwoForm g o).toLinearMap x := by
    refine ContinuousLinearMap.ext fun β => ?_
    rw [Whitney.Data.opCoord_apply]
    change W.ι 2 x (S (W.ρ 2 x β)) = W.ι 2 x (metricHodgeStarTwoForm g o (W.constForm 2 β) x)
    rw [← metricHodgeStarTwoFormEndomorphism_apply_section, W.constForm_apply]
  let f : (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (S.comp ((W.ρ 2 x).comp T)).toLinearMap
  let h : (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) := (W.ι 2 x).toLinearMap
  have e1 : (S.comp (G x x)).toLinearMap = f ∘ₗ h := by
    rw [hG]; rfl
  have e2 : h ∘ₗ f = ((W.opCoord (metricHodgeStarTwoForm g o).toLinearMap x).comp T).toLinearMap := by
    rw [← hop]; rfl
  calc LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        (S.comp (G x x)).toLinearMap =
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) (f ∘ₗ h) :=
        congrArg _ e1
    _ = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) (h ∘ₗ f) :=
        LinearMap.trace_comp_comm' h f
    _ = _ := congrArg _ e2

omit [CompactSpace M] in
/-- Continuity of the diagonal star trace of a kernel with continuous diagonal transfer. -/
theorem continuous_starTrace_of_transfer (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (G : M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
    (hG : Continuous fun x => W.transfer 2 G x x) :
    Continuous fun x => LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp (G x x)).toLinearMap := by
  simp_rw [starTrace_eq_trace_opCoord_transfer g o W G]
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)
  have htr : ∀ A : (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) A.toLinearMap =
        ∑ i, b.coord i (A (b i)) := by
    intro A
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    rfl
  simp_rw [htr]
  have hA := (W.continuous_opCoord (metricHodgeStarTwoForm g o).toLinearMap).clm_comp hG
  exact continuous_finsetSum _ fun i _ =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (hA.clm_apply continuous_const)

/-- **Integrated diagonal star-trace limit.** Let `G` be a two-form kernel with continuous
diagonal transfer for `t > 0` whose diagonal columns are within `C t ‖β‖` of the true heat kernel.
Then for every finite-integral weight `φ` (any measure `μ` on `M`, e.g. the Riemannian volume, or
its restriction to a compact set `K`),
`∫ φ(x) tr(⋆ G_t(x, x)) dμ → ∫ φ(x) L(x) dμ` as `t → 0⁺`, with `L = metricSignatureDensity4`. -/
theorem tendsto_integral_mul_starTrace_of_heatKernel_bound [MeasurableSpace M] [BorelSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (G : ℝ → M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (C : ℝ)
    (hC : ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x : M)
      (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g x).inner
        (@HSub.hSub (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x x (W.ρ 2 x β)) (G t x x (W.ρ 2 x β)))
        (@HSub.hSub (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x x (W.ρ 2 x β)) (G t x x (W.ρ 2 x β))) ≤
        (C * t * ‖β‖) ^ 2)
    (μ : Measure M) (φ : M → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun t : ℝ => ∫ x, φ x * LinearMap.trace ℝ
        (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, φ x * metricSignatureDensity4 g o x ∂μ)) := by
  obtain ⟨C', hC'0, hb⟩ :=
    exists_abs_starTrace_sub_metricSignatureDensity4_le_of_heatKernel_bound g o W G C hC
  let F : ℝ → M → ℝ := fun t x => LinearMap.trace ℝ
    (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
    ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap
  have hL : Continuous (metricSignatureDensity4 g o) := (metricSignatureDensity4_contMDiff g o).continuous
  have hFc : ∀ t : ℝ, 0 < t → Continuous (F t) := by
    intro t ht
    refine continuous_starTrace_of_transfer g o W (G t) ?_
    have hmap : Continuous fun x : M => ((t, x, x) : ℝ × M × M) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_id)
    exact hP1.comp_continuous hmap (fun x => ⟨ht, mem_univ _⟩)
  have hint : ∀ f : M → ℝ, Continuous f → Integrable (fun x => φ x * f x) μ := by
    intro f hf
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact hφ.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun x => hB x (mem_univ x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C' * t * ∫ x, ‖φ x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => C' * t * ∫ x, ‖φ x‖ ∂μ) (𝓝 0) (𝓝 (C' * 0 * ∫ x, ‖φ x‖ ∂μ)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
    rw [mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  change ‖(∫ x, φ x * F t x ∂μ) - ∫ x, φ x * metricSignatureDensity4 g o x ∂μ‖ ≤ _
  rw [← integral_sub (hint _ (hFc t ht.1)) (hint _ hL), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.norm.const_mul (C' * t)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [← mul_sub, norm_mul, Real.norm_eq_abs (F t x - _)]
  calc ‖φ x‖ * |F t x - metricSignatureDensity4 g o x| ≤ ‖φ x‖ * (C' * t) :=
        mul_le_mul_of_nonneg_left (hb t ht x) (norm_nonneg _)
    _ = C' * t * ‖φ x‖ := by ring

end ParametrixDiagonalStarTraceIntegral

end IndexTheory
