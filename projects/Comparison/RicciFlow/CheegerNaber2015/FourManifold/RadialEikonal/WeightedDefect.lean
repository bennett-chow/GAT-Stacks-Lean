import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Product
import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.ControlledTest

/-! A fourth-moment distributional estimate for true distances on the source manifolds. -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped ENNReal Manifold ContDiff RealInnerProductSpace InnerProductSpace Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Operator Geometry.Connection
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Testing the radial Laplacian comparison with χP and integrating by parts puts both
derivatives on the original smooth test. The error is controlled by the same centered
tent defect, with constant equal to the uniform bound on P. -/
theorem abs_radial_fourth_moment_le_tent_defect (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g o R
    let χ := quadraticBallCutoff g o R
    let c := 2 * (Module.finrank ℝ E : ℝ) + 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R
    let D := tensorCovGradL2Compl g 0 0
    let J := tensorH1ScalarLpNoncompact g
    ∀ z : TensorH1Compl g 0 0, z ∈ scalarH10 g U → (J z : M → ℝ) =ᵐ[μ] χ →
      ∀ P : compactlySupportedSmoothFunctions I M, tsupport (P.val : M → ℝ) ⊆ U →
      ∀ K : ℝ, (∀ x, |P.val x| ≤ K) →
      |(∫ x, ((c+4) * χ x - 4 * R^2) * P.val x ∂μ) +
        (∫ x, χ x ^ 2 * laplacian (LeviCivita g) g P.val x ∂μ)/2| ≤
        K * (c * (∫ x, χ x ∂μ) - ‖D z‖ ^ 2) := by
  intro μ U χ c D J z hz hrep P hS K hB
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨hp,ho,hc,L,hL⟩ := quadraticBallCutoff_properties g hg o hR
  obtain ⟨C,hC,hPc⟩ := exists_intrinsic_lipschitz_compact_mul g P.val.contMDiff P.property hL
  obtain ⟨w,hw⟩ := exists_tensorH1_of_compact_lipschitz g hC hPc
  have hout (x : M) (hx : x ∉ U) : P.val x * χ x = 0 := mul_eq_zero_of_right (P.val x) (ho x hx)
  have hwU := mem_scalarH10_of_compact_lipschitz g hC hPc hout w hw
  have h := abs_radial_laplacian_test_le_tent_defect g hg o hq hR hRic z w hz hrep hwU K
    (by filter_upwards [hw] with x hx
        rw [hx,abs_mul,abs_of_nonneg (hp x)]
        exact mul_le_mul_of_nonneg_right (hB x) (hp x))
  have hvol : (∫ x in U, J w x ∂μ) = ∫ x, P.val x * χ x ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae hw)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout)
  have he := tensorH1_compact_lipschitz_product_energy g hL hc P z w hrep hw
  have henergy : (∫ x, P.val x * normGradSqFun g χ x ∂μ) =
      ∫ x, P.val x * (4 * (R^2-χ x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_normGradSq_quadraticBallCutoff g hg o hR] with x hx
    by_cases hy : x ∈ U
    · rw [show normGradSqFun g χ x = _ from hx, indicator_of_mem hy]
      simp only [χ,quadraticBallCutoff,cappedSquaredDistance,
        min_eq_right (ENNReal.toReal_lt_of_lt_ofReal hy).le]
      ring
    · have hzero := image_eq_zero_of_notMem_tsupport
        (f := (P.val : M → ℝ)) (fun hmem => hy (hS hmem))
      rw [hzero,zero_mul,zero_mul]
  change |c * (∫ x in U, J w x ∂μ) - ⟪D z, D w⟫_ℝ| ≤ _ at h
  change ⟪D z,D w⟫_ℝ = _ at he
  rw [hvol,he,henergy] at h
  have hχ := intrinsic_lip_cont g hL
  have hi : Integrable (fun x => P.val x * χ x) μ :=
    (P.val.contMDiff.continuous.mul hχ).integrable_of_hasCompactSupport P.property.mul_right
  have hi' : Integrable (fun x => P.val x * (4 * (R^2-χ x))) μ :=
    (P.val.contMDiff.continuous.mul (continuous_const.mul (continuous_const.sub hχ))
      ).integrable_of_hasCompactSupport P.property.mul_right
  have heq : (∫ x, ((c+4)*χ x-4*R^2)*P.val x ∂μ) =
      c * (∫ x, P.val x * χ x ∂μ) - ∫ x, P.val x * (4*(R^2-χ x)) ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hi.const_mul c) hi']
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring)
  rw [heq]
  convert h using 2
  ring

end DifferentialGeometry
