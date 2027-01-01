/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.AnnularVariationalRegularity
import CheegerColdingNaber.Analysis.Elliptic.AnnularWeakMaximum

/-! An actual nonnegative smooth interior annular Poisson solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Internally constructed nonnegative forcing solutions retain both their
full variational identity and pointwise interior nonnegativity. -/
theorem exists_nonnegative_annular_smooth_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {F : M → ℝ} (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hFn : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x)
    (hFs : ContMDiffOn I 𝓘(ℝ) ∞ F
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}) :
    ∃ (u : annularTensorH1Space g o) (v : M → ℝ),
      (∀ w : annularTensorH1Space g o,
        ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
          ⟪hF.toLp F, tensorH1ScalarLpNoncompact g w⟫_ℝ) ∧
      ContMDiffOn I 𝓘(ℝ) ∞ v {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} ∧
      v =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
        laplacian (Geometry.Connection.LeviCivita g) g v x = -F x) ∧
      ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → 0 ≤ v x := by
  obtain ⟨u, hu, _⟩ := exists_unique_annular_tensor_variational g hg hn o hRic (hF.toLp F)
  obtain ⟨v, hv, hvae, hvlap⟩ := annular_variational_exists_smooth_representative
    g o hF hFs u hu
  have hFnonneg : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ hF.toLp F x := by
    filter_upwards [hFn, MemLp.coeFn_toLp hF] with x hx heq
    simpa only [heq] using hx
  have hun := annular_variational_nonneg g hg hn o hRic (hF.toLp F) hFnonneg u hu
  have hvn : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ v x := by
    filter_upwards [hvae, hun] with x hx hn
    simpa only [hx] using hn
  let D := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hD : IsOpen D := isOpen_Ioo.preimage hd
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hmax : (fun x => max (v x) 0) =ᵐ[μ.restrict D] v :=
    (ae_restrict_of_ae hvn).mono fun x hx => max_eq_left hx
  have heq := μ.eqOn_open_of_ae_eq hmax hD (hv.continuousOn.sup continuousOn_const)
    hv.continuousOn
  refine ⟨u, v, hu, hv, hvae, hvlap, ?_⟩
  intro x hx
  exact max_eq_left_iff.mp (heq hx)
end DifferentialGeometry
