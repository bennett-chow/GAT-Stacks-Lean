/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientLimit

/-! An actual vanishing uniform excess for varying original harmonic balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual original gradient energies have a nonnegative common excess
tending to zero. Compactness controls every finite prefix; no pointwise bound
is supplied and the original sequence of manifolds is retained. -/
theorem exists_nonneg_original_radius_gradient_excess
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * R i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i) / R i ^ 2))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i)
      (riemannianBallOf (g i) (o i) (2 * R i)))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (2 * R i) →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) (2 * R i)) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) (2 * R i),
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) (2 * R i))) →
    ∃ e : ℕ → ℝ, (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i x, x ∈ riemannianBallOf (g i) (o i) (R i) →
        normGradSqFun (g i) (u i) x ≤ 1 + e i ∧
          Real.sqrt (normGradSqFun (g i) (u i) x) ≤ 1 + e i := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hlimit := eventually_original_radius_gradient_le_one_add
    M g hg o hn R hR δ hδ hδzero hRic u hu hharm hGi hG
  let S (i : ℕ) : Set ℝ := normGradSqFun (g i) (u i) '' riemannianBallOf (g i) (o i) (R i)
  have hS (i : ℕ) : (S i).Nonempty := by
    refine ⟨normGradSqFun (g i) (u i) (o i), o i, ?_, rfl⟩
    change riemannianEDistOf (g i) (o i) (o i) < ENNReal.ofReal (R i)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (hR i)
  have hB (i : ℕ) : BddAbove (S i) := by
    let K := riemannianClosedBallOf (g i) (o i) (R i)
    have hKU : K ⊆ riemannianBallOf (g i) (o i) (2 * R i) := by
      intro x hx
      exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hR i).le |>.mpr
        (by linarith [hR i]))
    have hU := isOpen_lt (continuous_riemannianEDist (g i) (o i))
      (continuous_const (y := ENNReal.ofReal (2 * R i)))
    have hcont : ContinuousOn (normGradSqFun (g i) (u i)) K :=
      (contMDiffOn_inner_gradFun (g i) hU (hu i) (hu i)).continuousOn.mono hKU
    have hcompact := ((hg i).closedEBall_isCompact (o i) (R i)).image_of_continuousOn hcont
    apply hcompact.bddAbove.mono
    exact image_mono (fun x hx =>
      (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (R i) from hx).le)
  let e (i : ℕ) := max 0 (sSup (S i) - 1)
  have he (i : ℕ) : 0 ≤ e i := le_max_left _ _
  refine ⟨e, he, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlimit (ε / 2) (by positivity)] with i hi
    have hs : sSup (S i) ≤ 1 + ε / 2 := by
      apply csSup_le (hS i)
      rintro z ⟨x, hx, rfl⟩
      exact (hi x hx).1
    have hei : e i ≤ ε / 2 := max_le (by positivity) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he i)]
    exact hei.trans_lt (half_lt_self hε)
  · intro i x hx
    have hs : normGradSqFun (g i) (u i) x ≤ sSup (S i) := le_csSup (hB i) ⟨x, hx, rfl⟩
    have hh : normGradSqFun (g i) (u i) x ≤ 1 + e i := by
      have hm : sSup (S i) - 1 ≤ e i := le_max_right _ _
      linarith
    refine ⟨hh, (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩⟩
    nlinarith only [hh, he i, sq_nonneg (e i)]
end DifferentialGeometry
