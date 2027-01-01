import Continuation.SignatureCoefficientAgreement.Agreement
import Continuation.DiracGaussianResidual.Linearity

/-! Homogeneity of the original radial coefficient germ in the initial two-form. -/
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

/-- The radial coefficient germ depends homogeneously on the initial covector.
Only the genuine smooth germ of the connection Laplacian enters the recursion. -/
theorem radialHeatCoefficientSection_eventually_smul
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) (c : ℝ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ᶠ y in 𝓝 p, radialHeatCoefficientSection g p n (c • a) y =
      c • radialHeatCoefficientSection g p n a y := by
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
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun y => by
      simp only [radialHeatCoefficientSection_zero, radialHeatLeadingSection,
        radialTransportAlternatingSection_smul, smul_comm c]
  | succ k ih =>
    let Q := fun a => radialHeatCoefficientSection g p k a
    let L := fun (σ : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) x =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p k
    have hL : ∀ᶠ x in 𝓝 p, L (Q (c • a)) x = c • L (Q a) x := by
      filter_upwards [ih.eventually_nhds, hU.mem_nhds hpU] with x he hx
      have hσ := ((hs a x hx).contMDiffAt (hU.mem_nhds hx)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
      have hσ' := ((hs (c • a) x hx).contMDiffAt (hU.mem_nhds hx)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
      have hΔ := rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
        inferInstance (τ := c • Q a) hσ' he
      dsimp only [L]
      rw [hΔ, rawBundleConnLap_const_smul_at g _ inferInstance hσ c,
        show Q (c • a) x = c • Q a x from he.self_of_nhds, map_smul, smul_sub]
    let F : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → E →
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) := fun a v =>
      Real.sqrt (normalJacobian g p v) •
        (L (Q a) (expMap g p v)).compContinuousLinearMap
          (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap
    have hF : F (c • a) =ᶠ[𝓝 (0 : E)] (fun v => c • F a v) := by
      filter_upwards [hexp.eventually hL] with v hv
      dsimp only [F]
      rw [hv]
      ext w
      simp only [ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
      ring
    have hi := (radialIntegral_eventuallyEq k hF).comp_tendsto hchart
    filter_upwards [hi] with y hy
    let v := normalChartAt g p y
    have hI : radialIntegral k (F (c • a)) v = c • radialIntegral k (F a) v := by
      change radialIntegral k (F (c • a)) v = radialIntegral k (fun w => c • F a w) v at hy
      refine hy.trans ?_
      unfold radialIntegral
      simp only [smul_comm _ c, intervalIntegral.integral_smul]
    change (Real.sqrt (normalJacobian g p v))⁻¹ •
      radialTransportAlternatingSection g p (radialIntegral k (F (c • a)) v) y =
        c • ((Real.sqrt (normalJacobian g p v))⁻¹ •
          radialTransportAlternatingSection g p (radialIntegral k (F a) v) y)
    rw [hI, radialTransportAlternatingSection_smul, smul_comm]

end IndexTheory
