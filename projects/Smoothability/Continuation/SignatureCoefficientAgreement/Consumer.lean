import Continuation.SignatureCoefficientAgreement.All
import Continuation.SignatureIntrinsicDensity.All
/-! Consumers of coefficient germ agreement, local smoothness and original normalization. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open MeasureTheory
open scoped Manifold ContDiff Topology
open IndexTheory
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- Germ agreement gives the actual recursive coefficient at the center at every order.
example
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : E)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : E)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) Φ Ψ J T a k p =
        radialHeatCoefficientSection g p k a p := by
  exact (bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
    g p T Φ Ψ J hΦ hΨ hJ hT a k).self_of_nhds

-- Modifying supplied data outside their center germs still gives a smooth coefficient germ.
example
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : E)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : E)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q => (⟨q, bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) Φ Ψ J T a k q⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p k
  apply ((hs a).contMDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
  filter_upwards [bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
    g p T Φ Ψ J hΦ hΨ hJ hT a k] with q hq
  exact congrArg (fun z : TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ =>
    (⟨q, z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) hq

-- Locality identifies the full original source, including its curvature potential.
example
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : E)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : E)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    rawBundleConnLap g ((LeviCivita g).alternating 2)
      (bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) Φ Ψ J T a k) p - metricTwoFormCurvaturePotential g p
        (bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) Φ Ψ J T a k p) =
      rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatCoefficientSection g p k a) p -
      metricTwoFormCurvaturePotential g p (radialHeatCoefficientSection g p k a p) := by
  have heq := bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
    g p T Φ Ψ J hΦ hΨ hJ hT a k
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p k
  have hΔ := rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
    inferInstance (((hs a).contMDiffAt (hU.mem_nhds hpU)).of_le (by simp))
    (heq.mono fun q hq => hq.symm)
  rw [hΔ.symm, heq.self_of_nhds]
-- One neighborhood gives agreement simultaneously through any prescribed finite order.
example
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : E)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : E)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    ∀ᶠ q in 𝓝 p, ∀ j ≤ k,
      bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) Φ Ψ J T a j q =
        radialHeatCoefficientSection g p j a q := by
  induction k with
  | zero =>
    filter_upwards [bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
      g p T Φ Ψ J hΦ hΨ hJ hT a 0] with q hq
    intro j hj
    simpa only [Nat.le_zero.mp hj] using hq
  | succ k ih =>
    filter_upwards [ih, bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
      g p T Φ Ψ J hΦ hΨ hJ hT a (k + 1)] with q hq hh
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact hh
    · exact hq j (Nat.le_of_lt_succ hj)
end General

section Four
open CurvatureCoordinates4 MetricCurvature4 ContinuousAlternatingMap
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The supplied-coordinate order-two coefficient yields the same original intrinsic density.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (T : ∀ q, (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace 𝓘(ℝ, Euclidean4) q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : Euclidean4 → M) (Ψ : M → Euclidean4) (J : Euclidean4 → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : Euclidean4)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : Euclidean4)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) * (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) Φ Ψ J T
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) 2 p)
      ![b (pairLeft i), b (pairRight i)]) = metricSignatureDensity4 g o p := by
  have heq (a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) :=
    (bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
      g p T Φ Ψ J hΦ hΨ hJ hT a 2).self_of_nhds
  calc
    _ = (1 / (4 * Real.pi) ^ 2) *
        (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
          (radialHeatSecondSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
          ![b (pairLeft i), b (pairRight i)]) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ =>
        metricHodgeStarTwoFormEndomorphism g o p z ![b (pairLeft i), b (pairRight i)])
        (heq (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
    _ = _ := radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hb hbo
end Four
