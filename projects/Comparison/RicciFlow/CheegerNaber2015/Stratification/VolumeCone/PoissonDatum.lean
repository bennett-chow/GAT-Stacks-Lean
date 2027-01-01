/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.BoundedBallPoisson
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicReplacementLaplacianEnergy

/-! Bounded compact smooth Poisson data and their exact weak forcing on an original ball. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2 Analysis Analysis.Parabolic.TensorSpectral Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact smooth data with prescribed constant Laplacian on the entire original ball,
and a height bound that scales quadratically in its radius. -/
theorem exists_compact_poisson_datum_on_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) (hfar : 6 * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (16 * R ^ 2))) :
    ∃ P : compactlySupportedSmoothFunctions I M,
      (∀ x, 0 ≤ P.val x ∧
        P.val x ≤ c * (1 + 16 / annularCutoffForcing (Module.finrank ℝ E)) * R ^ 2) ∧
      ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g P.val x = c := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨G, hG, hGb⟩ := exists_bounded_smooth_poisson_on_ricci_ball g hg hn o p hR hfar hRic
  let V := riemannianBallOf g o (2 * R)
  let K := riemannianClosedBallOf g o R
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKV : K ⊆ V := fun x hx => (show riemannianEDistOf g o x ≤ ENNReal.ofReal R from hx).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * R)).mpr (by linarith))
  obtain ⟨χ, hχ, hχc, hone, hsupp, hb⟩ := Analysis.exists_mfd_bump (I := I)
    (hg.closedEBall_isCompact o R) hV hKV
  let F := fun x => χ x * (c * G x)
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxV := hsupp (tsupport_mul_subset_left hx)
    exact hχ.contMDiffAt.mul (contMDiffAt_const.mul (hG.contMDiffAt (hV.mem_nhds hxV)))
  have hC : 0 ≤ c * (1 + 16 / annularCutoffForcing (Module.finrank ℝ E)) * R ^ 2 := by
    positivity [(annular_cutoff_forcing_gap_properties (Module.finrank ℝ E)).1]
  refine ⟨⟨⟨F, hF⟩, hχc.mul_right⟩, ?_, ?_⟩
  · intro x
    change 0 ≤ F x ∧ F x ≤ _
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨hGlo, hGup, _⟩ := hGb x (hsupp hx)
      have hcg := mul_nonneg hc ((sq_nonneg R).trans hGlo)
      refine ⟨mul_nonneg (hb (mem_range_self x)).1 hcg, ?_⟩
      exact (mul_le_of_le_one_left hcg (hb (mem_range_self x)).2).trans
        ((mul_le_mul_of_nonneg_left hGup hc).trans_eq (mul_assoc _ _ _).symm)
    · simpa only [F, image_eq_zero_of_notMem_tsupport hx, zero_mul] using ⟨le_rfl, hC⟩
  · intro x hx
    have hxK : x ∈ K := (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
    have hGx := hG.contMDiffAt (hV.mem_nhds (hKV hxK))
    have hloc : F =ᶠ[𝓝 x] (fun y => c * G y) := by
      filter_upwards [hone.filter_mono (nhds_le_nhdsSet hxK)] with y hy
      change χ y = 1 at hy
      simp only [F, hy, one_mul]
    change laplacian (LeviCivita g) g F x = c
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (contMDiffAt_const.mul hGx) hloc]
    have hnear := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hGx.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    exact (laplacian_smul_at (LeviCivita g) g c hnear
      ((gradientFun_contMDiffAt g hGx).mdifferentiableAt (by simp))).trans
      (by rw [(hGb x (hKV hxK)).2.2, mul_one])

omit [ConnectedSpace M] in
/-- Constant smooth forcing on the ball acts by the actual set integral on all H¹₀ tests. -/
theorem compact_datum_dirichlet_pairing (g : SmoothRiemannianMetric I M)
    (P : compactlySupportedSmoothFunctions I M) {U : Set M} {c : ℝ}
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g P.val x = c)
    (w : TensorH1Compl g 0 0) (hw : w ∈ scalarH10 g U) (hm : MeasurableSet U) :
    ⟪tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g P⟩),
      tensorCovGradL2Compl g 0 0 w⟫_ℝ =
      -c * ∫ x in U, tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  let ΔP := laplacian (LeviCivita g) g P.val
  obtain ⟨_, _, _, hout, _⟩ := scalarH10_exists_weak_gradient_zero_off g hm w hw
  rw [tensorH1_compact_scalar_energy, L2.inner_def]
  have hrep := MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g P)
  have H : (∫ x, J w x * (memLp_laplacian_compact_smooth g P).toLp ΔP x ∂μ) =
      ∫ x, U.indicator (fun y => c * J w y) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrep, hout] with x hx hz
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, hx, hΔ x h, mul_comm]
    · rw [indicator_of_notMem h, show J w x = 0 from (hz h).1, zero_mul]
  change -(∫ x, J w x * (memLp_laplacian_compact_smooth g P).toLp ΔP x ∂μ) = _
  rw [H, integral_indicator hm, integral_const_mul, neg_mul]

end DifferentialGeometry
