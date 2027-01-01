/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BoundedLipschitzMeasureReplacement

/-! Bounded harmonic replacement of a compact Lipschitz datum in its original H¹₀ class. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
  Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth bounded harmonic replacement for a given H¹ lift of any bounded compact Lipschitz
datum. In particular no bound on the total variation of its Laplacian is required. -/
theorem exists_bounded_harmonic_lift_of_compact_lipschitz (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o y : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {A : ℝ} (hA : 0 ≤ A) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ a b, edist (f a) (f b) ≤ (L : ℝ≥0∞) * riemannianEDistOf g a b)
    (hc : HasCompactSupport f) (hbound : ∀ a, |f a| ≤ A) (u₀ : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f) :
    let U := riemannianBallOf g o R
    ∃ (u : TensorH1Compl g 0 0) (b : M → ℝ), u - u₀ ∈ scalarH10 g U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U ∧
      b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ U, laplacian (LeviCivita g) g b x = 0) ∧ (∀ x ∈ U, |b x| ≤ A) ∧
      ∀ v ∈ scalarH10 g U, ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0 := by
  intro U
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK := hg.closedEBall_isCompact o R
  have hUK : U ⊆ riemannianClosedBallOf g o R := fun _ hx =>
    (show riemannianEDistOf g o _ < ENNReal.ofReal R from hx).le
  obtain ⟨u, hu, _⟩ := exists_unique_ball_harmonic_replacement g hg hn o y hR hq hy hRic u₀
  obtain ⟨b, hb, hrep, hbharm⟩ := scalarH10_orthogonal_exists_smooth_harmonic g hU u hu.2
  obtain ⟨C, hC, hcoerc⟩ := exists_ball_scalarH10_coercivity g hg hn o y hR hq hy hRic
  have hbu := scalarH10_ae_abs_le_of_harmonic_compact_datum_bound g hU hK hUK
    hC.le hA hcoerc hf hc hbound u₀ u hrep₀ hu.1 hu.2
  refine ⟨u, b, hu.1, hb, hrep, hbharm, ?_, hu.2⟩
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hae : ∀ᵐ x ∂μ.restrict U, |b x| ≤ A := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [hrep, hbu] with x hx hy hxU
    exact hx.symm ▸ hy hxU
  have hh := μ.eqOn_open_of_ae_eq (hae.mono fun _ hx => min_eq_left hx) hU
    (hb.continuousOn.abs.inf continuousOn_const) hb.continuousOn.abs
  exact fun x hx => min_eq_left_iff.mp (hh hx)

end DifferentialGeometry
