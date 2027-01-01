/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicMapSingularScale

/-!
# The degree-zero wedge in the singular scale

The empty wedge has constant norm one, whose distributional Laplacian is zero.
Including its measure inequality therefore leaves the singular scale in
Definition 1.30 unchanged. This identifies the paper's scale with the
all-prefix presentation used in the recovered transformation proof.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The distributional Laplacian of a constant vanishes. -/
theorem isLaplacianMeasureOn_const (g : SmoothRiemannianMetric I M) (c : ℝ)
    {U : Set M} (hU : IsOpen U) : IsLaplacianMeasureOn g (fun _ => c) U 0 := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  refine ⟨hU, continuousOn_const.locallyIntegrableOn hU.measurableSet, fun φ hφ _ => ?_⟩
  have hh := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    (contMDiff_const (c := c)) φ.contMDiff hφ
  change (∫ x, g.inner x (gradFun g (fun _ : M => c) x) (gradFun g (φ : M → ℝ) x)
    ∂riemannianVolumeMeasure I M g) = -∫ x, c * ΔG g φ x ∂riemannianVolumeMeasure I M g at hh
  simp only [gradFun_const, map_zero, _root_.zero_apply, integral_zero, zero_eq_neg] at hh
  simpa only [VectorMeasure.integral_zero_vectorMeasure] using hh

end DifferentialGeometry

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Any ambient family representing all prefixes computes the paper's
positive-prefix singular scale, even if its degree-zero extension is nonzero
outside the observation ball. -/
theorem harmonicMapSingularScale_eq_of_all_prefix_tests (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (x : M) (δ R : ℝ)
    (hc : IsCompact (closure (riemannianBallOf g x R)))
    (h : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R)))
    (σ : Fin (k + 1) → SignedMeasure M)
    (ht : ∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ riemannianBallOf g x R →
      (∫ y, prefixDifferentialWedgeNorm g u j y * ΔG g φ y ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ y, φ y ∂<•σ j) :
    harmonicMapSingularScale g u x δ R hc h =
      variationSingularScale (riemannianBallOf g x) (fun j => (σ j).variation)
        (fun j => (riemannianVolumeMeasure I M g).withDensity
          (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j y))) δ R := by
  rw [harmonicMapSingularScale_eq_of_test g u x δ R hc h (fun j => σ j.succ)
    (fun j => ht j.succ)]
  let B := riemannianBallOf g x
  have hopen (r : ℝ) : IsOpen (B r) := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hz := isLaplacianMeasureOn_const g 1 (hopen R)
  have hσ0 : IsLaplacianMeasureOn g (fun _ => 1) (B R) (σ 0) := by
    refine ⟨hopen R, hz.locallyIntegrableOn, ?_⟩
    simpa only [prefixDifferentialWedgeNorm_zero] using ht 0
  have hzvar (r : ℝ) (hr : r < R) : (σ 0).variation (B r) = 0 := by
    have hBR : B r ⊆ B R :=
      fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal r from hy).trans_le
        (ENNReal.ofReal_le_ofReal hr.le)
    have he := congrArg (fun s : SignedMeasure M => s.variation (B r)) (hσ0.restrict_eq hz)
    simpa [VectorMeasure.variation_restrict (hopen R).measurableSet,
      Measure.restrict_apply (hopen r).measurableSet, inter_eq_left.mpr hBR] using he
  unfold variationSingularScale
  congr 1
  ext s
  constructor
  · rintro ⟨hs, hh⟩
    refine ⟨hs, fun r hsr hr j => Fin.cases ?_ (fun i => hh r hsr hr i) j⟩
    rw [hzvar r hr, mul_zero]
    exact bot_le
  · rintro ⟨hs, hh⟩
    exact ⟨hs, fun r hsr hr j => hh r hsr hr j.succ⟩

end DifferentialGeometry
