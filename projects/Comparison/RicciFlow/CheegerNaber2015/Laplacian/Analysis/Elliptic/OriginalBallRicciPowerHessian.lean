/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallPowerHessian
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallRicciCutoff
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HigherOrderBallVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Original-ball positive-power weighted Hessian estimates from local Ricci control alone. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- Local Ricci control constructs the cutoff internally. The tolerance precedes
all manifolds and harmonic functions; no pointwise gradient bound is assumed. -/
theorem exists_pos_original_ball_ricci_power_weighted_hessian_lt
    (hn : 2 ≤ Module.finrank ℝ E) {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M)
    (u : M → ℝ)
    (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (_ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)),
    let H := fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)
    IntegrableOn H (riemannianBallOf g o (3 / 2)) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o (3 / 2), H x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hD := (Analysis.original_ball_ricci_cutoff_bound_pos
    (NeZero.pos (Module.finrank ℝ E))).le
  obtain ⟨δ, hδ, hδ1, hgood⟩ := exists_pos_original_ball_power_weighted_hessian_lt
    (I := I) hβ0 hβ1 hcoef hD hθ
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o u hu hharm hRic
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    have hm : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg g x v)).trans
      (hRic x hx v)
  obtain ⟨χ, hχ, hχc, hχs, hχr, hχone, _, hχl⟩ :=
    exists_original_ball_smooth_ricci_cutoff g hg hn o hRic'
  let η : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  have hχU : tsupport (η : M → ℝ) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact (hχs hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  exact hgood M g hg o u hu hharm hRic η hχc hχU
    (fun x => (hχr x).1) (fun x => (hχr x).2) (fun x _ => by
      have hh := hχl x
      rw [laplacian_levi_eq g hχ x] at hh
      exact hh)
    (fun x hx => hχone (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx.le))
end DifferentialGeometry
