import Continuation.SignaturePontryaginLimit.StarEvaluation
import Continuation.SignatureGeometricHeatKernel.Kernel

/-! The trace of the genuine heat kernel from the six geometric columns and radial coefficients. -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis
section Expansion
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x

/-- The star trace of the `j`-th radial coefficient at its centre, in a basis. -/
private def starCoefficientTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) (j : ℕ) : ℝ :=
  ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
    (radialHeatCoefficientSection g p j
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
    ![b (pairLeft i), b (pairRight i)]

private theorem starCoefficientTrace_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    starCoefficientTrace g o p b 0 = 0 := by
  have h := (trace_twoForm_eq_sum b
    (metricHodgeStarTwoFormEndomorphism g o p).toLinearMap).symm.trans
    (metricHodgeStarTwoFormEndomorphism_trace_eq_zero g o p)
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_zero, radialHeatLeadingSection_center]
  exact h

private theorem starCoefficientTrace_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    starCoefficientTrace g o p b 1 = 0 := by
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_one]
  exact radialHeatFirstSection_hodgeStar_trace_center g o p b hON hpos

private theorem starCoefficientTrace_two
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) * starCoefficientTrace g o p b 2 =
      metricSignatureDensity4 g o p := by
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_two]
  exact radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hON hpos

private theorem abs_star_column_sub_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (i : Fin 6) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : (twoFormMetricData g p).inner
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p) ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o p
          (twoFormHeatKernel g o t ht p p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
          ![b (pairLeft i), b (pairRight i)] -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) * ∑ j ∈ Finset.range (N + 1), t ^ j *
          metricHodgeStarTwoFormEndomorphism g o p
            (radialHeatCoefficientSection g p j
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
            ![b (pairLeft i), b (pairRight i)]| ≤ δ :=
  abs_metricHodgeStarTwoFormEndomorphism_apply_sub_scaled_sum_le g o p b hON _ _ _ _ _
    (pairLeft_ne_pairRight i) hδ hR

/-- **Star-trace expansion with an explicit constant.** In a positive
orthonormal tangent basis at `p`, if the six basis columns of the diagonal heat
kernel agree at time `t ∈ (0, 1]` with the Gaussian-normalized sum of the radial
coefficients through order `N ≥ 2` up to `A i * t` in the tensor fibre metric,
then the diagonal star trace is within an explicit multiple of `t` of the
signature density. The constant is the sum of the column constants plus the
normalized star traces of the coefficients of order three and higher. -/
theorem abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p)
    (N : ℕ) (hN : 2 ≤ N) (A : Fin 6 → ℝ) (hA0 : ∀ i, 0 ≤ A i)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hcol : ∀ i : Fin 6, (twoFormMetricData g p).inner
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p) ≤ (A i * t) ^ 2) :
    |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap -
      metricSignatureDensity4 g o p| ≤
      (∑ i, A i + (1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1),
        |∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
          (radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
          ![b (pairLeft i), b (pairRight i)]|) * t :=
  abs_sum_sub_le_of_columns N hN _ _ A ht ht1 (gaussian_rpow_eq ht)
    (trace_twoForm_eq_sum b ((metricHodgeStarTwoFormEndomorphism g o p).comp
      (twoFormHeatKernel g o t ht p p)).toLinearMap)
    (fun i => abs_star_column_sub_le g o p b hON N t ht i (mul_nonneg (hA0 i) ht.le) (hcol i))
    (starCoefficientTrace_zero g o p b) (starCoefficientTrace_one g o p b hON hpos)
    (starCoefficientTrace_two g o p b hON hpos)

/-- **Star-trace expansion from columns on the fibre ball of radius `√2`.** If at
the point `p` the column expansion of the diagonal heat kernel through order
`N ≥ 2` holds with remainder `A * t`, and the radial coefficients are bounded by
`A` at the centre, for every input covector of tensor fibre norm squared at most
two, then the diagonal star trace is within an explicit multiple of `t` of the
signature density. The constant depends only on `A` and `N`. -/
theorem abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_of_column_bound
    [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) (N : ℕ) (hN : 2 ≤ N)
    (A : ℝ) (hA0 : 0 ≤ A)
    (hcol : ∀ a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g p).inner a a ≤ 2 →
      (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j a p)
          (radialHeatCoefficientSection g p j a p) ≤ A ^ 2) ∧
      ∀ (t : ℝ) (ht : 0 < t), t < 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          ≤ (A * t) ^ 2)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap -
      metricSignatureDensity4 g o p| ≤
      (6 * A + (1 / (4 * Real.pi) ^ 2) * (N * (6 * A))) * t := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o p (by norm_num)
  have h := fun i : Fin 6 =>
    hcol (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
      (twoFormMetricData_inner_elementaryCovector_pair g p b hON i).le
  exact le_uniform_constant_mul N A _ ht.le (by positivity)
    (abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le g o p b hON hpos N hN
      (fun _ => A) (fun _ => hA0) t ht ht1.le (fun i => (h i).2 t ht ht1))
    (fun j hj i => abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le g o p b hON _
      (pairLeft_ne_pairRight i) hA0 ((h i).1 j hj))

end Expansion

end IndexTheory
