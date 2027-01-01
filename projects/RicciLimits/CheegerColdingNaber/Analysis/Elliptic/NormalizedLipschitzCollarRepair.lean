/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LipschitzRicciCollarRepair
import CheegerColdingNaber.Analysis.Elliptic.HarmonicLipschitzMinimum

/-! Normalized boundary repair on actual Ricci-bounded balls.
Application: Cheeger1999, Corollary10.17, the boundary modification on pp491–492.
This proves the Lipschitz boundary step on smooth manifolds; the preceding transplantation
of limit-space Lipschitz competitors remains a separate obligation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Analysis Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If the mismatch is at most the square of the transition width, an actual
compact boundary correction has normalized energy within a vanishing explicit
error of the proposed interior competitor. -/
theorem exists_ricci_unit_ball_lipschitz_collar_repair_normalized
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f h : M → ℝ}
    {Kf : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (Kf : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o 1))
    {w L : ℝ} (hw : 0 < w) (hw1 : w < 1) (hL : 0 ≤ L)
    (hhL : ∀ x ∈ riemannianBallOf g o 1, normGradSqFun g h x ≤ L)
    (hclose : ∀ x ∈ riemannianBallOf g o 1 \ riemannianBallOf g o (1 - w),
      |f x - h x| ≤ w ^ 2) :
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
      (1 + w) * ((∫ x in riemannianBallOf g o 1, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) +
        (L * ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
          Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) +
            ricciCutoffGapBound (Module.finrank ℝ E)) * w) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨φ, hφ, hφc, hφU, hφeq, hEi, hbound⟩ :=
    exists_ricci_unit_ball_lipschitz_collar_repair g hg hn o hRic hf hh
      hw (sq_nonneg w) hw hw1 hL hhL hclose
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)
  have hm : 0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) :=
    ENNReal.toReal_pos hvol.1 hvol.2
  refine ⟨φ, hφ, hφc, hφU, hφeq, hEi, ?_⟩
  apply (div_le_iff₀ hm).mpr
  apply hbound.trans_eq
  field_simp
  ring
end DifferentialGeometry
