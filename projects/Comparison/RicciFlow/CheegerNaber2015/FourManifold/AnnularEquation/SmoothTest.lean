import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.ControlledTest
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy

/-! # Smooth compact tests of the radial equation on the original manifolds -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped ENNReal Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Operator Geometry.Connection
  Tensor0SBundle Integral.Measure Integral.L2
  Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The estimate is in distribution form. It differentiates the compact smooth test twice,
so its passage through a harmonic chart will require no derivatives of the distance function. -/
theorem abs_radial_smooth_test_le_tent_defect (g : SmoothRiemannianMetric I M)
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
      ∀ K : ℝ, (∀ x, |P.val x| ≤ K * χ x) →
      |c * (∫ x, P.val x ∂μ) + ∫ x, χ x * laplacian (LeviCivita g) g P.val x ∂μ| ≤
        K * (c * (∫ x, χ x ∂μ) - ‖D z‖ ^ 2) := by
  intro μ U χ c D J z hz hrep P hS K hbound
  let T : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g P⟩
  let w := smoothToTensorH1Compl g 0 0 T
  have he : TensorRSField.scalar0 T.toCcTensor.toSection = P.val :=
    SmoothCcTensor.scalar0_ofScalar g P
  have hJ : (J w : M → ℝ) =ᵐ[μ] P.val := by
    dsimp only [J,w]
    rw [tensorH1ScalarLpNoncompact_smooth, ← he]
    exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
  have hw : w ∈ scalarH10 g U := smooth_mem_scalarH10 g (he ▸ hS)
  have h := abs_radial_laplacian_test_le_tent_defect g hg o hq hR hRic z w hz hrep hw K
    (hJ.mono fun x hx => hx ▸ hbound x)
  have hv : (∫ x in U, J w x ∂μ) = ∫ x, P.val x ∂μ := by
    rw [integral_congr_ae (ae_restrict_of_ae hJ)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hS h)) |>.eq_of_nhds
  let ΔP := laplacian (LeviCivita g) g P.val
  have hpair : ⟪D z, D w⟫_ℝ = -(∫ x, χ x * ΔP x ∂μ) := by
    rw [real_inner_comm]
    change ⟪tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g P⟩), tensorCovGradL2Compl g 0 0 z⟫_ℝ = _
    rw [tensorH1_compact_scalar_energy, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g P), hrep] with x hx hx'
    change J z x * (memLp_laplacian_compact_smooth g P).toLp ΔP x = _
    rw [hx,hx']
  change |c * (∫ x in U, J w x ∂μ) - ⟪D z, D w⟫_ℝ| ≤ _ at h
  simpa only [hv, hpair, sub_neg_eq_add] using h

end DifferentialGeometry
