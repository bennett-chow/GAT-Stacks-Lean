/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanEquality
import RicciFlow.Geometry.Metric.RicciSoliton.GaussianConsumer
import RicciFlow.Geometry.Flow.RicciFlow.Soliton.CanonicalConsumer

/-! # The actual Gaussian slice forced by the zero-density equality case -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped ContDiff Manifold
namespace RicciFlow.Pseudolocality.Rigidity
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A positive conjugate density with identically zero actual v on an open
positive backward-time region of a bounded complete terminal flow forces an
actual global Gaussian identification of the normalized interior slice.
The same canonical potential is exactly the Euclidean Gaussian potential. -/
theorem gaussian_slice_of_zero_perelman_density {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    (hzero : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0)
    {τ ρ R : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hτρ : τ < ρ)
    (hcarrier : Icc (T - ρ) T ⊆ D.carrier) (hregular : Ioo (T - ρ) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - ρ) T, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T)) :
    let f : C^∞⟮I, M; ℝ⟯ :=
      ⟨perelmanPotential (Module.finrank ℝ E) τ (u τ),
        potential_slice Dr (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u
          (Module.finrank ℝ E) hu hτ hτpos (hpos τ ⟨hτ, hτpos⟩)⟩
    ∃ Ψ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ =
        scaleMetric τ⁻¹ (inv_pos.mpr hτpos) (S.base.metric (T - τ)) ∧
      f = gaussianPotential.comp Ψ.toContMDiffMap := by
  have hslice : T - τ ∈ Icc (T - ρ) T := ⟨by linarith, by linarith⟩
  have hT : T ∈ Icc (T - ρ) T := ⟨by linarith, le_rfl⟩
  have hreg : T - τ ∈ D.regular := hregular ⟨by linarith, by linarith⟩
  have hcompleteSlice := complete_of_curvature_bound S hS hcarrier hregular hcurv
    hslice hT hcomplete
  obtain ⟨hsol, hnormal⟩ :=
    soliton_and_hamiltonNormalized_of_slicePerelmanV_zero S hS T u hu hpos hzero hτ hτpos hreg
  have hn := normalizedGradientRicciSoliton_scaleMetric_of_hamiltonNormalized
    hcompleteSlice hsol hnormal (inv_pos.mpr hτpos)
  have hscalar := metricScalarAt_eq_zero_of_gradientRicciSoliton_slice S hS hτpos hτρ
    hcarrier hregular hcurv hcomplete _ hsol
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  apply gaussian_diffeomorph_of_normalized_shrinker_scalar_zero hn (x := x)
  rw [metricScalarAt_scaleMetric, hscalar x, mul_zero]

end RicciFlow.Pseudolocality.Rigidity
