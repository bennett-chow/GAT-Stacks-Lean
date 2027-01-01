/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularQuadraticH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumCompactEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularLipschitzWeakMaximum
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! Actual compact-test comparison of Lipschitz barriers with affine annular solutions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same actual annular Poisson solution satisfies a pointwise quadratic
height gap, proved from compact tests without a continuous boundary trace. -/
theorem annular_variational_datum_le_quadratic_gap_at
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : compactlySupportedSmoothFunctions I M)
    (hi : (d.val : M → ℝ) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1)
    (ho : tsupport (d.val : M → ℝ) ⊆ riemannianBallOf g o 2)
    (δ : ℝ) (u : annularTensorH1Space g o) (k : M → ℝ)
    (hk : ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (hku : (fun x => k x - d.val x) =ᵐ[riemannianVolumeMeasure I M g]
      tensorH1ScalarLpNoncompact g u)
    (he : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ∫ x, ({y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}.indicator
          (fun y => laplacian (Geometry.Connection.LeviCivita g) g d.val y - δ) x -
            laplacian (Geometry.Connection.LeviCivita g) g d.val x) *
          tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g)
    (x : M) (hx : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2)
    {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ (riemannianEDistOf g o x).toReal - 1)
    (hcδ : c * (8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2) ≤ δ) :
    k x ≤ 1 - c * s ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨q, L, v, hqc, hqL, hqr, hqi, hqx, hv, hve⟩ :=
    exists_annular_quadratic_h1_energy g hg o x hRic hx hc hc1 hs hs1 hsr
  let J := tensorH1ScalarLpNoncompact g
  let dH := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩
  obtain ⟨Ld, _, hLd⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (d.val.contMDiff.of_le (by simp)) d.property
  have hf : ∀ y z, edist (d.val y - q y) (d.val z - q z) ≤
      ((Ld + L : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g y z := by
    intro y z
    calc
      _ ≤ edist (d.val y - q y) (d.val z - q y) +
          edist (d.val z - q y) (d.val z - q z) := edist_triangle _ _ _
      _ = edist (d.val y) (d.val z) + edist (q y) (q z) := by
        rw [edist_sub_right, edist_sub_left]
      _ ≤ (Ld : ℝ≥0∞) * riemannianEDistOf g y z +
          (L : ℝ≥0∞) * riemannianEDistOf g y z := add_le_add (hLd y z) (hqL y z)
      _ = _ := by rw [ENNReal.coe_add, add_mul]
  have hdJ : (J dH : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] d.val := by
    dsimp only [J, dH]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g d) 2)
  have hfJ : (J (dH + v) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun y => d.val y - q y) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (J dH) (J v), hdJ, hv] with y hy hz ht
    change J v y = -q y at ht
    simp only [hy, Pi.add_apply, hz, ht, sub_eq_add_neg]
  have hae := annular_lipschitz_datum_ae_nonpos_of_compact_tests
    g hg hn o hRic hf (d.property.sub hqc) (by
      intro y hy
      rw [(hi.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds, hqi y hy]
      norm_num) (by
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (ho hh)), zero_sub]
      exact neg_nonpos.mpr (hqr y).1) (dH + v) hfJ u (by
      intro T hTs hT0
      have heq : dH + v + (u : TensorH1Compl g 0 0) = dH + u + v := by abel
      rw [heq, map_add, inner_add_left,
        annular_datum_compact_test_energy g o d δ u he T hTs]
      have hb := hve T hTs hT0
      have hmass : 0 ≤ ∫ y, TensorRSField.scalar0 T.toCcTensor.toSection y
          ∂riemannianVolumeMeasure I M g := integral_nonneg hT0
      have hh := mul_le_mul_of_nonneg_right hcδ hmass
      linarith)
  rw [map_add] at hae
  have hkq : ∀ᵐ y ∂riemannianVolumeMeasure I M g, k y ≤ q y := by
    filter_upwards [hae, hfJ, hku, Lp.coeFn_add (J (dH + v)) (J u)] with y hy hf' hk' hsum
    change (J (dH + v) + J u) y ≤ 0 at hy
    rw [hsum] at hy
    dsimp only [Pi.add_apply] at hy
    rw [hf'] at hy
    change k y - d.val y = J u y at hk'
    linarith
  let A := {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun y => (riemannianEDistOf g o y).toReal) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o y)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hA : IsOpen A := isOpen_Ioo.preimage hd
  have hqcont := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hqL
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hmin : (fun y => min (k y) (q y)) =ᵐ[μ.restrict A] k :=
    (ae_restrict_of_ae hkq).mono fun y hy => min_eq_left hy
  have heq := μ.eqOn_open_of_ae_eq hmin hA (hk.continuousOn.inf hqcont.continuousOn)
    hk.continuousOn
  have hb : k x ≤ q x := min_eq_left_iff.mp (heq hx)
  exact hb.trans_eq hqx
end DifferentialGeometry
