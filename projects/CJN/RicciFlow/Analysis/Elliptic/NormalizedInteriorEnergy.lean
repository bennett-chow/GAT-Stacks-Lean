/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.Analysis.Elliptic.LocalRicciInteriorEnergy
import RicciFlow.Geometry.Comparison.BallVolumeRatioBounds

/-! Interior Caccioppoli estimates normalized by the inner ball's own volume.
The relative volume factor comes from Bishop–Gromov.  Local smoothness gives
gradient integrability on buffered balls; outer Laplacian integrability remains
an explicit hypothesis. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  DifferentialGeometry.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- Local smoothness gives actual gradient-energy integrability on every strictly
smaller positive ball.  Completeness supplies the compact buffer. -/
theorem integrableOn_normGradSq_innerBall_of_contMDiffOn
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R)) :
    IntegrableOn (normGradSqFun g u) (riemannianBallOf g o r) (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hR : 0 < R := hr.trans hrR
  have hΩ : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hclosed : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o R := by
    intro x hx
    exact (show riemannianEDistOf g o x ≤ ENNReal.ofReal r from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  exact ((contMDiffOn_inner_gradFun g hΩ hu hu).continuousOn.mono hclosed)
    |>.integrableOn_compact (hg.closedEBall_isCompact o r)
    |>.mono_set (fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal r from hx).le)

/-- The local Caccioppoli estimate with the inner ball's own conditional volume.
Bishop–Gromov supplies the normalization factor. -/
theorem normGradSq_halfBall_average_le_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R ε : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (hDi : IntegrableOn (fun x => |laplacian (LeviCivita g) g u x|)
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hε : ∀ x ∈ riemannianBallOf g o R, |u x| ≤ ε) :
    (∫ x, normGradSqFun g u x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R / 2)]) ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E) *
      (2 * ε * (∫ x, |laplacian (LeviCivita g) g u x|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε ^ 2 / R ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g o (R / 2)
  let D := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o (by linarith)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hm0 : 0 < μ.real Ω := ENNReal.toReal_pos hm.1 hm.2
  have hnorm : (∫ x, normGradSqFun g u x ∂μ[|B]) =
      (μ.real Ω / μ.real B) * ∫ x in B, normGradSqFun g u x ∂μ[|Ω] := by
    simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, Measure.restrict_restrict_of_subset hsub]
    dsimp only [Measure.real] at hm0 ⊢
    field_simp
  have hratio : μ.real Ω / μ.real B ≤ D := by
    have hh := ball_volume_ratio_le_of_curvature_scale g hg hδ hRic o
      (show 0 < R / 2 by positivity) (show R / 2 ≤ R by linarith) hscale
    have hr : R / (R / 2) = 2 := by field_simp
    simpa only [hr] using hh
  have hi0 : 0 ≤ ∫ x in B, normGradSqFun g u x ∂μ[|Ω] :=
    integral_nonneg (normGradSqFun_nonneg g u)
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hb := normGradSq_halfBall_integral_cond_le_of_contMDiffOn
    g hg hn o hδ hR hscale hRic hu hDi hε
  change (∫ x, normGradSqFun g u x ∂μ[|B]) ≤ _
  rw [hnorm]
  exact (mul_le_mul_of_nonneg_right hratio hi0).trans (mul_le_mul_of_nonneg_left hb hD0)

/-- The inner ball's actual average energy tends to zero under local scalar
convergence and bounded outer-ball Laplacian averages. -/
theorem tendsto_normGradSq_halfBall_average_zero_of_contMDiffOn
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (u : ∀ i, N i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) R))
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |u i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, IntegrableOn (fun x => |laplacian (LeviCivita (g i)) (g i) (u i) x|)
      (riemannianBallOf (g i) (o i) R) (riemannianVolumeMeasure I (N i) (g i))) →
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (u i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x, normGradSqFun (g i) (u i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (R / 2)]) l (𝓝 0) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hDi hD
  let V := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
  have hV0 : 0 ≤ V := by dsimp only [V]; positivity
  have hlim : Tendsto (fun i => V * (2 * ε i * D +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε i ^ 2 / R ^ 2)) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using
      (((hεlim.const_mul 2).mul_const D).add
        ((hεlim.pow 2).const_mul (16 * ricciCutoffBound (Module.finrank ℝ E))
          |>.div_const (R ^ 2))).const_mul V
  apply squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg (g i) (u i))) _ hlim
  intro i
  have ho : o i ∈ riemannianBallOf (g i) (o i) R := by
    change riemannianEDistOf (g i) (o i) (o i) < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hε0 : 0 ≤ ε i := (abs_nonneg (u i (o i))).trans (hε i (o i) ho)
  have hb := normGradSq_halfBall_average_le_of_contMDiffOn (g i) (hg i) hn (o i)
    hδ hR hscale (hRic i) (hu i) (hDi i) (hε i)
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hD i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0)) le_rfl) hV0)

end RicciFlow.Analysis.Elliptic
