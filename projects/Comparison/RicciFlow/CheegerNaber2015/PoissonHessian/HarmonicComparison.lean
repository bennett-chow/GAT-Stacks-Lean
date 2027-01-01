/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10HarmonicOrder
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BoundedSmoothBallHarmonicReplacement

/-! # Comparing a variational harmonic representative with compact smooth Poisson barriers -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.PoissonHessian
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
  Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every compactly supported smooth supersolution has nonnegative energy pairing
with a nonnegative smooth test supported in its supersolution domain. -/
theorem compact_supersolution_test (g : SmoothRiemannianMetric I M) {U : Set M}
    (v : compactlySupportedSmoothFunctions I M)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g v.val x ≤ 0)
    (T : SmoothCcTensorH1 g 0 0)
    (hs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
    (hpos : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
    0 ≤ ⟪tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g v⟩),
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ := by
  rw [tensorH1_compact_scalar_energy,L2.inner_def,← integral_neg]
  apply integral_nonneg_of_ae
  have hrep : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] TensorRSField.scalar0 T.toCcTensor.toSection := by
    rw [tensorH1ScalarLpNoncompact_smooth]
    exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
  filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g v), hrep] with x hx hT
  change 0 ≤ -(tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) x *
    (memLp_laplacian_compact_smooth g v).toLp (laplacian (LeviCivita g) g v.val) x)
  rw [hx,hT]
  by_cases hxs : x ∈ tsupport (TensorRSField.scalar0 T.toCcTensor.toSection)
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos x) (hΔ x (hs hxs)))
  · simp only [image_eq_zero_of_notMem_tsupport hxs,zero_mul,neg_zero,le_refl]

variable [ConnectedSpace M]

/-- Interior pointwise comparison for the variational harmonic replacement of a smooth datum.
Only the exterior order is required on the rough boundary of the intrinsic domain. -/
theorem harmonic_le_smooth_supersolution (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {C : ℝ} (hC : 0 ≤ C)
    (hcoer : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    (f v : compactlySupportedSmoothFunctions I M)
    (horder : ∀ x ∉ U, f.val x ≤ v.val x)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g v.val x ≤ 0)
    {z a : TensorH1Compl g 0 0} {b : M → ℝ}
    (hf : (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f.val)
    (hb : b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g a)
    (hbc : ContinuousOn b U) (ht : a - z ∈ scalarH10 g U)
    (hh : ∀ w ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 a, tensorCovGradL2Compl g 0 0 w⟫_ℝ = 0) :
    ∀ x ∈ U, b x ≤ v.val x := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let V := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g v⟩
  have hv : (tensorH1ScalarLpNoncompact g V : M → ℝ) =ᵐ[μ] v.val := by
    change (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 _) : M → ℝ) =ᵐ[μ] _
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g v) 2)
  obtain ⟨_,_,hLf⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g
    (f.val.contMDiff.of_le (by simp)) f.property
  obtain ⟨_,_,hLv⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g
    (v.val.contMDiff.of_le (by simp)) v.property
  have ha := scalarH10_ae_le_of_ordered_harmonic_boundary_data g U hC hcoer hLf hLv
    f.property v.property horder z a V hf hv ht (fun T hTs => hh _ (smooth_mem_scalarH10 g hTs))
    (compact_supersolution_test g v hΔ)
  have hm : (fun x => min (b x) (v.val x)) =ᵐ[μ.restrict U] b := by
    apply ae_restrict_of_ae
    filter_upwards [hb,hv,ha] with x hbx hvx hx
    exact min_eq_left ((le_of_eq hbx).trans (hx.trans_eq hvx))
  have he := μ.eqOn_open_of_ae_eq hm hU (hbc.inf v.val.contMDiff.continuous.continuousOn) hbc
  exact fun _ hx => min_eq_left_iff.mp (he hx)

end DifferentialGeometry.PoissonHessian
