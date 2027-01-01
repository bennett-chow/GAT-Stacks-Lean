/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularLipschitzWeakMaximum
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! Actual compact-test comparison of Lipschitz barriers with affine annular solutions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact tests compare a genuine compact Lipschitz barrier with an affine
annular H1 solution, from its actual datum inequalities on the zero regions. -/
theorem annular_lipschitz_le_datum_of_compact_tests
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {b : M → ℝ} {L : ℝ≥0}
    (hb : ∀ x y, edist (b x) (b y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hbc : HasCompactSupport b) (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] b)
    (d : compactlySupportedSmoothFunctions I M) (u : annularTensorH1Space g o)
    (hi : ∀ x ∈ riemannianClosedBallOf g o 1, b x ≤ d.val x)
    (ho : ∀ x ∉ riemannianBallOf g o 2, b x ≤ d.val x)
    (hweak : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆
        {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      ⟪tensorCovGradL2Compl g 0 0 v,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      b x ≤ d.val x + tensorH1ScalarLpNoncompact g u x := by
  let J := tensorH1ScalarLpNoncompact g
  let dH := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩
  obtain ⟨Ld, _, hLd⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (d.val.contMDiff.of_le (by simp)) d.property
  have hfd : ∀ x y, edist (b x - d.val x) (b y - d.val y) ≤
      ((L + Ld : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    calc
      _ ≤ edist (b x - d.val x) (b y - d.val x) +
          edist (b y - d.val x) (b y - d.val y) := edist_triangle _ _ _
      _ = edist (b x) (b y) + edist (d.val x) (d.val y) := by
        rw [edist_sub_right, edist_sub_left]
      _ ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y +
          (Ld : ℝ≥0∞) * riemannianEDistOf g x y := add_le_add (hb x y) (hLd x y)
      _ = _ := by rw [ENNReal.coe_add, add_mul]
  have hdJ : (J dH : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] d.val := by
    dsimp only [J, dH]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g d) 2)
  have hfdJ : (J (v - dH) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => b x - d.val x) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J v) (J dH), hv, hdJ] with x hx hy hz
    change J v x = b x at hy
    simp only [hx, Pi.sub_apply, hy, hz]
  have hnegative := annular_lipschitz_datum_ae_nonpos_of_compact_tests
    g hg hn o hRic hfd (hbc.sub d.property)
    (fun x hx => sub_nonpos.mpr (hi x hx)) (fun x hx => sub_nonpos.mpr (ho x hx))
    (v - dH) hfdJ (-u) (by
      intro T hTs hT0
      have hh := hweak T hTs hT0
      have heq : v - dH + ((-u : annularTensorH1Space g o) : TensorH1Compl g 0 0) =
          v - (dH + u) := by simp only [Submodule.coe_neg]; abel
      rw [heq, map_sub, inner_sub_left]
      exact sub_nonpos.mpr hh)
  rw [map_add, Submodule.coe_neg, map_neg] at hnegative
  filter_upwards [hnegative, Lp.coeFn_add (J (v - dH)) (-J u),
    Lp.coeFn_neg (J u), hfdJ] with x hx hsum hneg hf
  change (J (v - dH) + -J u) x ≤ 0 at hx
  rw [hsum] at hx
  dsimp only [Pi.add_apply] at hx
  rw [hneg, hf] at hx
  dsimp only [Pi.neg_apply] at hx
  linarith
end DifferentialGeometry
