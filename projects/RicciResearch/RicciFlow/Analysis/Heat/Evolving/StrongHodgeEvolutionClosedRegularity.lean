/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeEvolutionDerivative
import RicciFlow.Analysis.Sobolev.HodgeOperatorClosedRegularity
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
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

/-- The actual generator gives the operator-norm derivative relative to the
closed interval, including the one-sided derivatives at both endpoints. -/
theorem strongHodgeEvolutionHs_hasDerivWithinAt (n : ℕ)
    (q : SmoothRiemannianMetric I M) {r : ℝ} (hr : r ∈ Icc 0 b) :
    HasDerivWithinAt
      (fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))))
      ((hodgeOneFormHs q (g r) n).comp
        (strongHodgeEvolutionHs g hb hg hflow (n + 2) q r)) (Icc 0 b) r := by
  apply RicciFlow.Analysis.Calculus.hasDerivWithinAt_Icc_of_continuous_derivative hb
    ((strongHodgeEvolutionHs_continuousOn g hb hg hflow n q).clm_comp
      continuousOn_const)
    ((hodgeOneFormHs_continuousOn_of_flow q g (uniqueDiffOn_Icc hb) hg hflow n).clm_comp
      (strongHodgeEvolutionHs_continuousOn g hb hg hflow (n + 2) q))
    (fun _ hz => strongHodgeEvolutionHs_hasDerivAt g hb hg hflow n q hz) r hr

/-- The actual evolution from H^m to H^n is C^k through both endpoints
whenever m>=n+2k+1, with all derivatives understood relative to the slab. -/
theorem strongHodgeEvolutionHs_contDiffOn_Icc (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Icc 0 b) := by
  induction k generalizing n with
  | zero =>
    exact contDiffOn_zero.mpr
      ((strongHodgeEvolutionHs_continuousOn g hb hg hflow n q).clm_comp
        continuousOn_const)
  | succ k ih =>
    let J1 := tensorHsInclusion (g := q) (r := 0) (s := 1)
      (by exact_mod_cast (show n + 1 ≤ m by omega) : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ))
    let J3 := tensorHsInclusion (g := q) (r := 0) (s := 1)
      (by exact_mod_cast (show n + 2 + 1 ≤ m by omega) :
        ((n + 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ))
    let J13 := tensorHsInclusion (g := q) (r := 0) (s := 1)
      (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
        ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))
    let A := fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp J1
    let D := fun a => (hodgeOneFormHs q (g a) n).comp
      ((strongHodgeEvolutionHs g hb hg hflow (n + 2) q a).comp J3)
    have hD : ContDiffOn ℝ k D (Icc 0 b) :=
      ((hodgeOneFormHs_contDiffOn_Icc_of_flow q g hb hg hflow n).of_le (by simp)).clm_comp
        (ih (n + 2) (by omega))
    have hd (r : ℝ) (hr : r ∈ Icc 0 b) : HasDerivWithinAt A (D r) (Icc 0 b) r := by
      let C := (ContinuousLinearMap.compL ℝ (TensorHs q 0 1 (m : ℝ))
        (TensorHs q 0 1 ((n + 2 + 1 : ℕ) : ℝ)) (TensorHs q 0 1 (n : ℝ))).flip J3
      have h := C.hasFDerivAt.comp_hasDerivWithinAt r
        (strongHodgeEvolutionHs_hasDerivWithinAt g hb hg hflow n q hr)
      change HasDerivWithinAt
        (fun a => C ((strongHodgeEvolutionHs g hb hg hflow n q a).comp J13))
        (D r) (Icc 0 b) r at h
      have he : (fun a => C ((strongHodgeEvolutionHs g hb hg hflow n q a).comp J13)) =
          A := by
        funext a
        apply ContinuousLinearMap.ext
        intro u
        change strongHodgeEvolutionHs g hb hg hflow n q a (J13 (J3 u)) =
          strongHodgeEvolutionHs g hb hg hflow n q a (J1 u)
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
