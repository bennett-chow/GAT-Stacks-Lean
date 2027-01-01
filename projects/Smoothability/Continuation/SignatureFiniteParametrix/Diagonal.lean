import Continuation.SignatureFiniteParametrix.FiniteParametrix
import Continuation.SignatureIntrinsicDensity.All

/-! The exact diagonal inserted trace of the actual order-two Gaussian polynomial. -/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Riemannian.Variation
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

/-- The actual order-two finite Gaussian polynomial has the intrinsic signature
curvature density as its diagonal Hodge-inserted trace, for every positive time.
The identity concerns the finite polynomial; no true-kernel remainder is asserted. -/
theorem radialHeatCoefficientSection_gaussian_two_hodgeStar_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (U : Set (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    IsNormalDomain 𝓘(ℝ, Euclidean4) M p U → ∀ t > 0,
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (bundleGaussianPolynomial 4 (normalPhase p U)
        (fun j => radialHeatCoefficientSection g p j
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) 2 t p)
      ![b (pairLeft i), b (pairRight i)]) = metricSignatureDensity4 g o p := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU t ht
  let α := fun i : Fin 6 => elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let S := fun j => ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
    (radialHeatCoefficientSection g p j (α i) p) ![b (pairLeft i), b (pairRight i)]
  have h0 : S 0 = 0 := by
    have h := metricHodgeStar_radialTwoForm_trace_eq_zero g o p p
      (mem_radialTransportSectionDomain_self g p) b hON hpos
    simp only [radialTransportAlternatingSection_center, radialTransportSection_center] at h
    simpa only [S, α, radialHeatCoefficientSection_zero, radialHeatLeadingSection_center] using h
  have h1 : S 1 = 0 := by
    simpa only [S, α, radialHeatCoefficientSection_one] using
      radialHeatFirstSection_hodgeStar_trace_center g o p b hON hpos
  have h2 : (1 / (4 * Real.pi) ^ 2) * S 2 = metricSignatureDensity4 g o p := by
    simpa only [S, α, radialHeatCoefficientSection_two] using
      radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hON hpos
  have hsum : (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (bundleGaussianPolynomial 4 (normalPhase p U)
        (fun j => radialHeatCoefficientSection g p j (α i)) 2 t p)
      ![b (pairLeft i), b (pairRight i)]) =
      (4 * Real.pi * t) ^ (-2 : ℝ) * (S 0 + t * S 1 + t ^ 2 * S 2) := by
    simp only [bundleGaussianPolynomial, normalPhase_self hU, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    norm_num only [show -(4 : ℝ) / 2 = -2 by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      one_smul, map_smul, map_add, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, S]
  change (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
    (bundleGaussianPolynomial 4 (normalPhase p U)
      (fun j => radialHeatCoefficientSection g p j (α i)) 2 t p)
    ![b (pairLeft i), b (pairRight i)]) = _
  rw [hsum, h0, h1, mul_zero, zero_add, zero_add, ← mul_assoc]
  have ht0 : t ≠ 0 := ht.ne'
  have hscale : (4 * Real.pi * t) ^ (-2 : ℝ) * t ^ 2 = 1 / (4 * Real.pi) ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    field_simp
  rw [hscale]
  exact h2

end IndexTheory
