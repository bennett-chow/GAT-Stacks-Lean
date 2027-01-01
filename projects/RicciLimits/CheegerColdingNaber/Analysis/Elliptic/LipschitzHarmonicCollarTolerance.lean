/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LipschitzCollarRepairTolerance

/-! Uniform energy comparison with an actual smooth harmonic function. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Analysis Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Under actual local Ricci control, intrinsic Lipschitz competitors
close only on the selected outer collar with
bounded normalized energy cannot lower the energy of a gradient-bounded harmonic
function by more than the requested error. The tolerance precedes the geometry. -/
theorem exists_pos_lipschitz_harmonic_collar_comparison_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 < a)
    {L B η : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f h : M → ℝ)
    (Kf : ℝ≥0)
    (_ : ∀ x y, edist (f x) (f y) ≤ (Kf : ℝ≥0∞) * riemannianEDistOf g x y)
    (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o 1))
    (_ : ∀ x ∈ riemannianBallOf g o 1,
      laplacian (Geometry.Connection.LeviCivita g) g h x = 0)
    (_ : (∫ x in riemannianBallOf g o 1, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤ B)
    (_ : ∀ x ∈ riemannianBallOf g o 1, normGradSqFun g h x ≤ L)
    (_ : ∀ x ∈ riemannianBallOf g o 1 \ riemannianBallOf g o (1 - a),
      |f x - h x| ≤ δ),
      (∫ x in riemannianBallOf g o 1, normGradSqFun g h x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤
      (∫ x in riemannianBallOf g o 1, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) + η := by
  obtain ⟨δ, w, hδ, _, _, hwa, hrepair⟩ :=
    exists_pos_ricci_lipschitz_collar_repair_tolerance (I := I) hn ha hL hB hη
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hRic f h Kf hf hh hharm hEB hhL hclose
  have hclose' : ∀ x ∈ riemannianBallOf g o 1 \ riemannianBallOf g o (1 - w),
      |f x - h x| ≤ δ := by
    intro x hx
    apply hclose x
    refine ⟨hx.1, fun hxin => hx.2 ?_⟩
    exact riemannianBallOf_mono g o (by linarith : 1 - a ≤ 1 - w) hxin
  obtain ⟨φ, hφ, hφc, hφU, _, _, hφE⟩ :=
    hrepair M g hg o hRic f h Kf hf hh hEB hhL hclose'
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o 1
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hvol.2
  have hEh : IntegrableOn (normGradSqFun g h) U μ := by
    apply (integrable_const L).mono_nonneg
      ((contMDiffOn_inner_gradFun g hU hh hh).continuousOn.aestronglyMeasurable hU.measurableSet)
      (Filter.Eventually.of_forall (normGradSqFun_nonneg g h))
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
    exact hhL x hx
  obtain ⟨C, hφ⟩ := hφ
  have hmin := integral_normGradSq_le_add_of_harmonic_lipschitz
    g hU hh hharm hEh hφ hφc hφU
  exact (div_le_div_of_nonneg_right hmin (measureReal_nonneg (μ := μ) (s := U))).trans hφE
end DifferentialGeometry
