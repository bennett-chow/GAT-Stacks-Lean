/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.NormalizedLipschitzCollarRepair

/-! A common boundary-repair energy tolerance chosen before the manifold. -/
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

/-- Dimension, gradient and competitor-energy bounds determine one positive
collar mismatch tolerance before every complete manifold and every pair of
functions. The conclusion constructs an actual compact boundary correction and
bounds its normalized energy by the competitor's energy plus the target error. -/
theorem exists_pos_ricci_lipschitz_collar_repair_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 < a)
    {L B η : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ δ w : ℝ, 0 < δ ∧ 0 < w ∧ w < 1 ∧ w ≤ a ∧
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
    (_ : (∫ x in riemannianBallOf g o 1, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤ B)
    (_ : ∀ x ∈ riemannianBallOf g o 1, normGradSqFun g h x ≤ L)
    (_ : ∀ x ∈ riemannianBallOf g o 1 \ riemannianBallOf g o (1 - w),
      |f x - h x| ≤ δ),
    ∃ φ : M → ℝ, (∃ C : ℝ≥0, ∀ x y,
      edist (φ x) (φ y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ riemannianBallOf g o 1 ∧
      EqOn (h + φ) f (riemannianBallOf g o (1 - w)) ∧
      IntegrableOn (normGradSqFun g (h + φ)) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o 1, normGradSqFun g (h + φ) x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤
      (∫ x in riemannianBallOf g o 1, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) + η := by
  let n := Module.finrank ℝ E
  let D := (((n - 1 : ℕ) : ℝ) + 1) * Real.exp ((n - 1 : ℕ) : ℝ)
  let Q := L * D + ricciCutoffGapBound n
  have hC : 0 < ricciCutoffGapBound n := ricci_cutoff_gap_bound_pos (by omega)
  have hQ : 0 ≤ Q := by dsimp only [Q, D]; positivity
  let w := min (min (1 / 2) a) (η / (B + 2 * Q + 1))
  have hw : 0 < w := lt_min (lt_min (by norm_num) ha) (div_pos hη (by positivity))
  have hw1 : w < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hwa : w ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hwcost : (B + 2 * Q + 1) * w ≤ η := by
    have hle : w ≤ η / (B + 2 * Q + 1) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < B + 2 * Q + 1)).mp hle
    nlinarith only [hh]
  have hcost (F : ℝ) (hF : F ≤ B) : (1 + w) * (F + Q * w) ≤ F + η := by
    have hFw := mul_le_mul_of_nonneg_right hF hw.le
    have hQw := mul_le_mul_of_nonneg_left hw1.le (mul_nonneg hQ hw.le)
    nlinarith only [hFw, hQw, hwcost, hw]
  refine ⟨w ^ 2, w, sq_pos_of_pos hw, hw, hw1, hwa, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic f h Kf hf hh hEB hhL hclose
  obtain ⟨φ, hφ, hφc, hφU, hφK, hφi, hφE⟩ :=
    exists_ricci_unit_ball_lipschitz_collar_repair_normalized g hg hn o hRic hf hh
      hw hw1 hL hhL hclose
  exact ⟨φ, hφ, hφc, hφU, hφK, hφi, hφE.trans (hcost _ hEB)⟩
end DifferentialGeometry
