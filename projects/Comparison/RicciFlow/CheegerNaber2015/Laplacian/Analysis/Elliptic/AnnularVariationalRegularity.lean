/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactSmoothPoisson
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularVariationalWeakForm

/-! Smooth interior representatives of the actual global annular variational solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual annular variational solution has one smooth interior
representative solving the geometric Poisson equation. No boundary continuity
or identification with the canonical annular H01 space is asserted. -/
theorem annular_variational_exists_smooth_representative
    (g : SmoothRiemannianMetric I M) (o : M)
    {F : M → ℝ} (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hFs : ContMDiffOn I 𝓘(ℝ) ∞ F
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (u : annularTensorH1Space g o)
    (hu : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ⟪hF.toLp F, tensorH1ScalarLpNoncompact g w⟫_ℝ) :
    ∃ v : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ v {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} ∧
      v =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
        laplacian (Geometry.Connection.LeviCivita g) g v x = -F x := by
  let D := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hD : IsOpen D := isOpen_Ioo.preimage hd
  obtain ⟨G, hG, hGn, _⟩ := tensorH1_exists_weak_gradient_noncompact g u
  have hw := annular_variational_weak_form g o (hF.toLp F) u hG hu
  have hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g := by
    intro f hs
    have hout : Function.support (f.val : M → ℝ) ⊆ riemannianBallOf g o 2 := by
      intro x hx
      have hxD := hs (subset_tsupport (f.val : M → ℝ) hx)
      exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr hxD.2
    have hzero : EqOn (f.val : M → ℝ) (fun _ => 0) (riemannianBallOf g o 1) := by
      intro x hx
      by_contra hnz
      have hxD := hs (subset_tsupport (f.val : M → ℝ) hnz)
      have hx1 := ENNReal.toReal_lt_of_lt_ofReal hx
      exact (not_lt_of_ge hxD.1.le) hx1
    rw [hw f hout hzero]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hF] with x hx
    rw [hx]
  obtain ⟨v, hv, hvae, hvlap⟩ := hG.exists_smooth_poisson_representative
    (Lp.memLp _) hGn hF hD hFs hweak
  exact ⟨v, hv, hvae, hvlap⟩
end DifferentialGeometry
