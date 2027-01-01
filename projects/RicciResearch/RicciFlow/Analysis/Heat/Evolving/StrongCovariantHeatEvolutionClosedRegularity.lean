/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatEvolutionDerivative
import RicciFlow.Analysis.Sobolev.CovariantHeatOperatorClosedRegularity
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative

/-! Sobolev operator regularity through both time endpoints of the actual
connection heat evolution. All endpoint derivatives are relative to the interval. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
  (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
      (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))

/-- The actual generator gives the operator-norm derivative relative to the
closed interval, including the one-sided derivatives at both endpoints. -/
theorem strongCovariantHeatEvolutionHs_hasDerivWithinAt (n : ℕ)
    (q : SmoothRiemannianMetric I M) {r : ℝ} (hr : r ∈ Icc 0 b) :
    HasDerivWithinAt
      (fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))))
      ((covariantHeatHs q (g r) rank n (V r)).comp
        (strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q r)) (Icc 0 b) r := by
  apply RicciFlow.Analysis.Calculus.hasDerivWithinAt_Icc_of_continuous_derivative hb
    ((strongCovariantHeatEvolutionHs_continuousOn g rank V hb hg hV n q).clm_comp
      continuousOn_const)
    ((covariantHeatHs_continuousOn q g rank V (uniqueDiffOn_Icc hb) hg hV n).clm_comp
      (strongCovariantHeatEvolutionHs_continuousOn g rank V hb hg hV (n + 2) q))
    (fun _ hz => strongCovariantHeatEvolutionHs_hasDerivAt g rank V hb hg hV n q hz) r hr

/-- The actual evolution from H^m to H^n is C^k through both endpoints
whenever m>=n+2k+1, with all derivatives understood relative to the slab. -/
theorem strongCovariantHeatEvolutionHs_contDiffOn_Icc (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Icc 0 b) := by
  induction k generalizing n with
  | zero =>
    exact contDiffOn_zero.mpr
      ((strongCovariantHeatEvolutionHs_continuousOn g rank V hb hg hV n q).clm_comp
        continuousOn_const)
  | succ k ih =>
    let J1 := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast (show n + 1 ≤ m by omega) : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ))
    let J3 := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast (show n + 2 + 1 ≤ m by omega) :
        ((n + 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ))
    let J13 := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
        ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))
    let A := fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp J1
    let D := fun a => (covariantHeatHs q (g a) rank n (V a)).comp
      ((strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q a).comp J3)
    have hD : ContDiffOn ℝ k D (Icc 0 b) :=
      ((covariantHeatHs_contDiffOn_Icc q g rank V hb hg hV n).of_le (by simp)).clm_comp
        (ih (n + 2) (by omega))
    have hd (r : ℝ) (hr : r ∈ Icc 0 b) : HasDerivWithinAt A (D r) (Icc 0 b) r := by
      let C := (ContinuousLinearMap.compL ℝ (TensorHs q 0 rank (m : ℝ))
        (TensorHs q 0 rank ((n + 2 + 1 : ℕ) : ℝ)) (TensorHs q 0 rank (n : ℝ))).flip J3
      have h := C.hasFDerivAt.comp_hasDerivWithinAt r
        (strongCovariantHeatEvolutionHs_hasDerivWithinAt g rank V hb hg hV n q hr)
      change HasDerivWithinAt
        (fun a => C ((strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp J13))
        (D r) (Icc 0 b) r at h
      have he : (fun a => C ((strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp J13)) =
          A := by
        funext a
        apply ContinuousLinearMap.ext
        intro u
        change strongCovariantHeatEvolutionHs g rank V hb hg hV n q a (J13 (J3 u)) =
          strongCovariantHeatEvolutionHs g rank V hb hg hV n q a (J1 u)
        dsimp only [J1, J13, J3]
        rw [← tensorHsInclusion_trans_apply]
      rw [he] at h
      exact h
    have hdc : ContDiffOn ℝ k (derivWithin A (Icc 0 b)) (Icc 0 b) :=
      hD.congr (fun r hr => (hd r hr).derivWithin (uniqueDiffOn_Icc hb r hr))
    change ContDiffOn ℝ ((k : ℕ∞ω) + 1) A (Icc 0 b)
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hb)]
    refine ⟨fun r hr => (hd r hr).differentiableWithinAt, ?_, hdc⟩
    intro hk
    norm_num at hk

end RicciFlow.Analysis.Heat
