/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularVariationalLowerBarrier
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularClippedH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumCompactEnergy
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! Actual compact-test comparison of Lipschitz barriers with affine annular solutions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exponential lower comparison holds pointwise on the open annulus
for the given smooth representative of the actual affine variational solution. -/
theorem annular_clipped_exponential_le_smooth_variational_datum
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : compactlySupportedSmoothFunctions I M)
    (hi : (d.val : M → ℝ) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1)
    (ho : tsupport (d.val : M → ℝ) ⊆ riemannianBallOf g o 2)
    (δ : ℝ)
    (hδ : δ ≤ (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
      Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2) /
        (Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) -
          Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2)))
    (u : annularTensorH1Space g o)
    (he : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ∫ x, ({y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}.indicator
          (fun y => laplacian (Geometry.Connection.LeviCivita g) g d.val y - δ) x -
            laplacian (Geometry.Connection.LeviCivita g) g d.val x) *
          tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g)
    (k : M → ℝ)
    (hk : ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (hku : (fun x => k x - d.val x) =ᵐ[riemannianVolumeMeasure I M g]
      tensorH1ScalarLpNoncompact g u) :
    ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      annularClippedExponential g o x ≤ k x := by
  have hb := annular_clipped_exponential_le_variational_datum
    g hg hn o hRic d hi ho δ hδ u he
  have hae : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      annularClippedExponential g o x ≤ k x := by
    filter_upwards [hb, hku] with x hx hy
    change k x - d.val x = tensorH1ScalarLpNoncompact g u x at hy
    linarith
  let A := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hA : IsOpen A := isOpen_Ioo.preimage hd
  obtain ⟨_, ⟨L, hL⟩, _⟩ := annular_clipped_exponential_properties g hg o
  have hbc := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hL
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hmax : (fun x => max (annularClippedExponential g o x) (k x)) =ᵐ[μ.restrict A] k :=
    (ae_restrict_of_ae hae).mono fun x hx => max_eq_right hx
  have heq := μ.eqOn_open_of_ae_eq hmax hA (hbc.continuousOn.sup hk.continuousOn)
    hk.continuousOn
  intro x hx
  exact max_eq_right_iff.mp (heq hx)
end DifferentialGeometry
