import Continuation.SignatureCoefficientAgreement.Coordinates
import Continuation.SignatureCoefficientAgreement.Locality
import Continuation.SignatureRadialRecursion.All
import Continuation.SignatureFirstCoefficient.IntegralNaturality


/-! # Agreement of supplied radial frames with the actual heat coefficients -/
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
namespace IndexTheory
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

private theorem inverse_transport (g : SmoothRiemannianMetric I M) (p q : M)
    (T : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hT : ∀ a, T a = radialTransportAlternatingSection g p a q)
    (hq : q ∈ radialTransportSectionDomain g p)
    (b : TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) :
    T.symm b =
      b.compContinuousLinearMap (radialTransportLinearMapAt g p q).toContinuousLinearMap := by
  ext v
  have h := radialTransportAlternatingSection_apply_radial g p q (T.symm b) hq v
  rw [← hT, T.apply_symm_apply] at h
  exact h.symm

/-- Changing a radial frame and inverse chart outside their germs at the center
leaves every actual two-form heat coefficient unchanged near that center. -/
theorem bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (hΦ : Φ =ᶠ[𝓝 (0 : E)] expMap g p)
    (hΨ : Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hJ : J =ᶠ[𝓝 (0 : E)] normalJacobian g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    ∀ᶠ q in 𝓝 p,
      bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) Φ Ψ J T a k q =
      radialHeatCoefficientSection g p k a q := by
  let A := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ Ψ J T a
  have hdom := (radialTransportSectionDomain_isOpen g p).mem_nhds
    (mem_radialTransportSectionDomain_self g p)
  have hexp : Tendsto (expMap g p) (𝓝 (0 : E)) (𝓝 p) := by
    have h := (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (show ‖(0 : E)‖ < expMapC2Radius g p by
        simpa only [norm_zero] using expMapC2Radius_pos g p)).continuousAt.tendsto
    have hz : expMap g p (0 : E) = p := expMap_zero g p
    change Tendsto (expMap g p) (𝓝 (0 : E)) (𝓝 (expMap g p (0 : E))) at h
    rw [hz] at h
    exact h
  have hchart : Tendsto (normalChartAt g p) (𝓝 p) (𝓝 (0 : E)) := by
    have h := (normalChartAt_contMDiffOn g p).continuousOn.continuousAt
      ((normalChartAt g p).open_source.mem_nhds (normalChartAt_source g p))
    simpa only [normalChartAt_centre] using h.tendsto
  have hψzero := hchart.congr' hΨ.symm
  have hforward := hexp.congr' hΦ.symm
  have hw : ∀ᶠ q in 𝓝 p, J (Ψ q) = normalJacobian g p (normalChartAt g p q) := by
    filter_upwards [hJ.comp_tendsto hψzero, hΨ] with q hj hq
    simpa only [Function.comp_apply, hq] using hj
  change ∀ᶠ q in 𝓝 p, A k q = radialHeatCoefficientSection g p k a q
  induction k with
  | zero =>
    filter_upwards [hw, hT] with q hq ht
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q a =
      (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹ •
        radialTransportAlternatingSection g p a q
    rw [hq, ht]
  | succ k ih =>
    obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p k
    have hΔ : ∀ᶠ q in 𝓝 p,
        rawBundleConnLap g ((LeviCivita g).alternating 2) (A k) q =
        rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g p k a) q := by
      filter_upwards [ih.eventually_nhds, hU.mem_nhds hpU] with q heq hq
      exact (rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
        inferInstance (((hs a q hq).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
        (heq.mono fun y hy => hy.symm)).symm
    let f := fun v : E => Real.sqrt (J v) • (T (Φ v)).symm
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (A k) (Φ v) -
        metricTwoFormCurvaturePotential g (Φ v) (A k (Φ v)))
    let b := fun v : E => Real.sqrt (normalJacobian g p v) •
      (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatCoefficientSection g p k a) (expMap g p v) -
        metricTwoFormCurvaturePotential g (expMap g p v)
          (radialHeatCoefficientSection g p k a (expMap g p v))).compContinuousLinearMap
            (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap
    have hfb : f =ᶠ[𝓝 (0 : E)] b := by
      have hnear : ∀ᶠ q in 𝓝 p,
          (T q).symm (rawBundleConnLap g ((LeviCivita g).alternating 2) (A k) q -
            metricTwoFormCurvaturePotential g q (A k q)) =
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatCoefficientSection g p k a) q - metricTwoFormCurvaturePotential g q
              (radialHeatCoefficientSection g p k a q)).compContinuousLinearMap
                (radialTransportLinearMapAt g p q).toContinuousLinearMap := by
        filter_upwards [hΔ, ih, hT, hdom] with q hq hi ht hd
        rw [hq, hi]
        exact inverse_transport g p q (T q) ht hd _
      filter_upwards [hforward.eventually hnear, hΦ, hJ] with v hv hφ hj
      dsimp only [f, b]
      rw [hv, hφ, hj]
    have hr := (radialIntegral_eventuallyEq k hfb).comp_tendsto hψzero
    filter_upwards [hr, hΨ, hT, hw] with q hq hψ ht hwq
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q (radialIntegral k f (Ψ q)) =
      (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹ •
        radialTransportAlternatingSection g p (radialIntegral k b (normalChartAt g p q)) q
    simp only [Function.comp_apply] at hq
    rw [hq, hwq, hψ, ht]

end IndexTheory
