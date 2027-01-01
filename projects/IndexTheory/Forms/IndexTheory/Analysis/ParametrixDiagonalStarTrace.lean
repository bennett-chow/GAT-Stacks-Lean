import IndexTheory.Analysis.DeRhamSignatureFormula
import IndexTheory.Geometry.TwoFormStarTraceBound
import IndexTheory.Geometry.WhitneyFormMetricBound

/-!
# Uniform diagonal star-trace limit for two-form parametrices

On a closed oriented Riemannian four-manifold the diagonal star trace of the true two-form heat
kernel is within `C t` of the signature density `metricSignatureDensity4`, uniformly in the point,
for `0 < t ≤ 1` (from the tracked centre-uniform column expansion and compactness). Consequently any
two-form kernel `G` whose diagonal columns are within `C t ‖β‖` of the true heat kernel has the same
property: `|tr(⋆ G_t(x, x)) − L(x)| ≤ C' t` uniformly in `x`.
-/

noncomputable section

namespace IndexTheory

section ParametrixDiagonalStarTrace
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open IndexTheory.Analysis
open scoped Manifold ContDiff BigOperators

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
private theorem pdst_twoFormMetricData_inner_eq_two_mul
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- **Uniform star-trace expansion of the two-form heat kernel.** On a closed oriented
Riemannian four-manifold there is `C` with `|tr(⋆ K_t(x, x)) − L(x)| ≤ C t` for all `x` and
`0 < t ≤ 1`, where `K` is the two-form heat kernel and `L = metricSignatureDensity4`. -/
theorem exists_abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_uniform
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp
            (twoFormHeatKernel g o t ht x x)).toLinearMap -
        metricSignatureDensity4 g o x| ≤ C * t := by
  have hloc : ∀ c : M, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
            ((metricHodgeStarTwoFormEndomorphism g o p).comp
              (twoFormHeatKernel g o t ht p p)).toLinearMap -
          metricSignatureDensity4 g o p| ≤ A * t := by
    intro c
    obtain ⟨U, hUo, hcU, A, hA0, hU⟩ := exists_uniform_twoFormHeatKernel_radial_column_expansion g o c
    exact ⟨U, hUo, hcU, _, by positivity, fun p hp t ht ht1 =>
      abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_of_column_bound g o p 6
        (by norm_num) A hA0 (hU p hp) t ht ht1⟩
  choose U hU hcU A hA0 hA using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hcU x⟩)
  refine ⟨∑ c ∈ s, A c, Finset.sum_nonneg (fun c _ => hA0 c), fun t ht ht1 x => ?_⟩
  obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact (hA c x hxc t ht ht1).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun c _ => hA0 c) hcs) ht.le)

/-- **Uniform diagonal star-trace limit for a kernel close to the heat kernel.** If a two-form
kernel `G` satisfies `|K_t(x, x)(ρ_x β) − G_t(x, x)(ρ_x β)| ≤ C t ‖β‖` on the diagonal (fibre
metric at `x`), for `0 < t ≤ 1`, then `|tr(⋆ G_t(x, x)) − L(x)| ≤ C' t` uniformly in `x`, where
`L = metricSignatureDensity4`. In particular `tr(⋆ G_t(x, x)) → L(x)` uniformly as `t → 0⁺`. -/
theorem exists_abs_starTrace_sub_metricSignatureDensity4_le_of_heatKernel_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (G : ℝ → M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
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
        (C * t * ‖β‖) ^ 2) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M,
      |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap -
        metricSignatureDensity4 g o x| ≤ C' * t := by
  obtain ⟨C₁, hC₁0, hK⟩ := exists_abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_uniform
    g o
  obtain ⟨Cι, hCι0, hι⟩ := W.exists_norm_ι_le g 2
  let d : ℝ := Module.finrank ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨C₁ + d * (|C| * Cι), by positivity, fun t ht x => ?_⟩
  let K := twoFormHeatKernel g o t ht.1 x x
  let Gx : (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) := G t x x
  let T : (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) := K - Gx
  have hCt : 0 ≤ |C| * t := mul_nonneg (abs_nonneg C) ht.1.le
  have hδ : 0 ≤ |C| * t * Cι := mul_nonneg hCt hCι0
  have hT : ∀ a, (twoFormMetricData g x).inner (T a) (T a) ≤
      (|C| * t * Cι) ^ 2 * (twoFormMetricData g x).inner a a := by
    intro a
    have h1 := hC t ht x (W.ι 2 x a)
    have e : W.ρ 2 x (W.ι 2 x a) = a := W.ρ_ι 2 x a
    have hTa : T a = T (W.ρ 2 x (W.ι 2 x a)) := congrArg T e.symm
    have h2 := hι x a
    have hm : 0 ≤ metricExteriorInnerAt g x a a := metricExteriorInnerAt_self_nonneg g x a
    have h3 : (C * t * ‖W.ι 2 x a‖) ^ 2 ≤ (|C| * t * Cι) ^ 2 * metricExteriorInnerAt g x a a := by
      have h4 : |C| * t * ‖W.ι 2 x a‖ ≤ |C| * t * (Cι * √(metricExteriorInnerAt g x a a)) :=
        mul_le_mul_of_nonneg_left h2 hCt
      calc (C * t * ‖W.ι 2 x a‖) ^ 2 = (|C| * t * ‖W.ι 2 x a‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
        _ ≤ (|C| * t * (Cι * √(metricExteriorInnerAt g x a a))) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hCt (norm_nonneg _)) h4 2
        _ = (|C| * t * Cι) ^ 2 * metricExteriorInnerAt g x a a := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm]; ring
    rw [pdst_twoFormMetricData_inner_eq_two_mul g x a a]
    rw [hTa]
    calc (twoFormMetricData g x).inner (T (W.ρ 2 x (W.ι 2 x a))) (T (W.ρ 2 x (W.ι 2 x a))) ≤
          (C * t * ‖W.ι 2 x a‖) ^ 2 := h1
      _ ≤ (|C| * t * Cι) ^ 2 * metricExteriorInnerAt g x a a := h3
      _ ≤ (|C| * t * Cι) ^ 2 * (2 * metricExteriorInnerAt g x a a) := by
          have : 0 ≤ (|C| * t * Cι) ^ 2 := sq_nonneg _
          nlinarith
  have htr := abs_trace_hodgeStar_comp_le_of_fiber_bound g o x T hδ hT
  have hsplit : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap =
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp K).toLinearMap -
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp T).toLinearMap := by
    have hc : (metricHodgeStarTwoFormEndomorphism g o x).comp Gx =
        (metricHodgeStarTwoFormEndomorphism g o x).comp K -
          (metricHodgeStarTwoFormEndomorphism g o x).comp T := by
      rw [← ContinuousLinearMap.comp_sub]
      exact congrArg _ (sub_sub_cancel K Gx).symm
    change LinearMap.trace ℝ _ ((metricHodgeStarTwoFormEndomorphism g o x).comp Gx).toLinearMap = _
    rw [hc, ContinuousLinearMap.toLinearMap_sub]
    exact map_sub (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)) _ _
  have hK' := hK t ht.1 ht.2 x
  have hdx : (Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ) = d := rfl
  rw [hdx] at htr
  rw [hsplit]
  calc _ = |(LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp K).toLinearMap -
          metricSignatureDensity4 g o x) -
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp T).toLinearMap| := by ring_nf
    _ ≤ C₁ * t + d * (|C| * t * Cι) := (abs_sub _ _).trans (add_le_add hK' htr)
    _ = (C₁ + d * (|C| * Cι)) * t := by ring

/-- **Uniform convergence of the diagonal star trace.** Under the hypotheses of
`exists_abs_starTrace_sub_metricSignatureDensity4_le_of_heatKernel_bound`,
`tr(⋆ G_t(x, x)) → metricSignatureDensity4 g o x` uniformly in `x` as `t → 0⁺`. -/
theorem tendstoUniformly_starTrace_metricSignatureDensity4_of_heatKernel_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (G : ℝ → M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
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
        (C * t * ‖β‖) ^ 2) :
    TendstoUniformly (fun (t : ℝ) (x : M) =>
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap)
      (metricSignatureDensity4 g o) (𝓝[>] 0) := by
  obtain ⟨C', hC'0, hb⟩ :=
    exists_abs_starTrace_sub_metricSignatureDensity4_le_of_heatKernel_bound g o W G C hC
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hC1 : 0 < C' + 1 := by linarith
  have hpos : 0 < ε / (C' + 1) := div_pos hε hC1
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hpos)] with t ht x
  rw [dist_comm, Real.dist_eq]
  have h := hb t ⟨ht.1, (ht.2.trans_le (min_le_left _ _)).le⟩ x
  have h2 : t < ε / (C' + 1) := ht.2.trans_le (min_le_right _ _)
  calc _ ≤ C' * t := h
    _ ≤ (C' + 1) * t := by nlinarith [ht.1]
    _ < (C' + 1) * (ε / (C' + 1)) := mul_lt_mul_of_pos_left h2 hC1
    _ = ε := by field_simp

end ParametrixDiagonalStarTrace

end IndexTheory
