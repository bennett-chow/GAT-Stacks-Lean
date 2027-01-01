/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletWeakPoisson
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactSmoothPoisson

/-! Interior smooth representatives of genuine zero-boundary Dirichlet solutions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Analysis.Sobolev.IntrinsicLp
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth interior regularity for the actual zero-boundary variational
solution. Boundary data are encoded by the H1 closure, not pointwise traces. -/
theorem exists_smooth_dirichlet_poisson
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {Ω : Set M} (hΩ : IsOpen Ω)
    {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    {F : M → ℝ} (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hFs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F Ω) :
    ∃ (u : scalarH10 g Ω) (w : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w Ω ∧
      w =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g w x = -F x) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ CP * ‖hF.toLp F‖ ^ 2 ∧
      ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 ≤ CP ^ 2 * ‖hF.toLp F‖ ^ 2 := by
  obtain ⟨u, G, hG, hGmem, he, hl, hw⟩ := exists_dirichlet_weak_poisson g Ω hCP hP (hF.toLp F)
  have hweak (f : compactlySupportedSmoothFunctions I M)
      (hs : tsupport (f.val : M → ℝ) ⊆ Ω) :
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g := by
    refine (hw f hs).trans ?_
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨w, hws, hwu, hwpde⟩ := hG.exists_smooth_poisson_representative
    (Lp.memLp _) hGmem hF hΩ hFs hweak
  exact ⟨u, w, hws, hwu, hwpde, he, hl⟩

end RicciFlow.Analysis.Elliptic
