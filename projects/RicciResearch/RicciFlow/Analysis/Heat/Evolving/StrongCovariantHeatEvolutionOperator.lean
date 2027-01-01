/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatOperator
import RicciFlow.Analysis.Heat.Evolving.SmoothStrongCovariantHeatPair
import RicciFlow.Analysis.Parabolic.TimeH1EvaluationRegularity

/-! Canonical Sobolev evolution operators for a moving metric and an
independent bundle potential. Time dependence is in operator norm. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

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

/-- The unique bounded strong solution producer, on the entire time slab. -/
def strongCovariantHeatSolutionOperator (n : ℕ) (q : SmoothRiemannianMetric I M) :
    TensorHs q 0 rank ((n + 1 : ℕ) : ℝ) →L[ℝ]
      (timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
        timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b) :=
  (exists_unique_strong_covariant_heat_solution_operator g rank V hb hg hV n q).choose

/-- The selected operator solves the actual PDE and has the prescribed trace. -/
theorem strongCovariantHeatSolutionOperator_isSolution (n : ℕ) (q : SmoothRiemannianMetric I M)
    (u : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    IsStrongCovariantHeatSolution q g rank V n b u
      (strongCovariantHeatSolutionOperator g rank V hb hg hV n q u) :=
  (exists_unique_strong_covariant_heat_solution_operator g rank V hb hg hV n q).choose_spec.1 u

/-- Point evaluation of the actual solution operator. Values outside the
specified time slab are set to zero and have no evolution interpretation. -/
def strongCovariantHeatEvolutionHs (n : ℕ) (q : SmoothRiemannianMetric I M) (r : ℝ) :
    TensorHs q 0 rank ((n + 1 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 rank (n : ℝ) :=
  if hr : r ∈ Icc 0 b then
    (timeH1Evaluation hr).comp
      ((ContinuousLinearMap.fst ℝ (timeH1 (TensorHs q 0 rank (n : ℝ)) b)
        (timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b)).comp
        (strongCovariantHeatSolutionOperator g rank V hb hg hV n q))
  else 0

/-- Inside the slab, evaluation is the canonical continuous representative. -/
theorem strongCovariantHeatEvolutionHs_apply (n : ℕ) (q : SmoothRiemannianMetric I M)
    {r : ℝ} (hr : r ∈ Icc 0 b) (u : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    strongCovariantHeatEvolutionHs g rank V hb hg hV n q r u =
      (strongCovariantHeatSolutionOperator g rank V hb hg hV n q u).1.toFun r := by
  rw [strongCovariantHeatEvolutionHs, dite_eq_left hr]
  rfl

/-- The actual evolution is continuous in operator norm through both endpoints. -/
theorem strongCovariantHeatEvolutionHs_continuousOn (n : ℕ) (q : SmoothRiemannianMetric I M) :
    ContinuousOn (strongCovariantHeatEvolutionHs g rank V hb hg hV n q) (Icc 0 b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (timeH1Evaluation_continuous (X := TensorHs q 0 rank (n : ℝ)) b).clm_comp
    (continuous_const (y :=
      (ContinuousLinearMap.fst ℝ (timeH1 (TensorHs q 0 rank (n : ℝ)) b)
        (timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b)).comp
        (strongCovariantHeatSolutionOperator g rank V hb hg hV n q)))
  apply h.congr
  intro r
  simp only [Set.domRestrict_apply, strongCovariantHeatEvolutionHs, dite_eq_left r.property]

/-- The time-zero operator is precisely the natural Sobolev inclusion. -/
theorem strongCovariantHeatEvolutionHs_initial (n : ℕ) (q : SmoothRiemannianMetric I M) :
    strongCovariantHeatEvolutionHs g rank V hb hg hV n q 0 =
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
        (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [strongCovariantHeatEvolutionHs_apply g rank V hb hg hV n q ⟨le_rfl, hb.le⟩,
    timeH1.toFun_zero]
  exact (strongCovariantHeatSolutionOperator_isSolution g rank V hb hg hV n q u).initial_trace

/-- Every smooth Sobolev solution agrees with the canonical operator.
This identifies actual classical solutions with the bounded evolution,
without choosing a new representative or changing the initial datum. -/
theorem strongCovariantHeatEvolutionHs_eq_of_smooth
    (q : SmoothRiemannianMetric I M) (F : ℝ → SmoothCcTensor q 0 rank)
    (hs : ∀ n : ℕ, ContDiffOn ℝ ∞
      (fun r => ccTensorToHs q rank (n : ℝ) (F r)) (Icc 0 b))
    (hd : ∀ (n : ℕ) r, r ∈ Icc 0 b →
      HasDerivWithinAt (fun a => ccTensorToHs q rank (n : ℝ) (F a))
        (covariantHeatHs q (g r) rank n (V r)
          (ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F r))) (Icc 0 b) r)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 b) :
    strongCovariantHeatEvolutionHs g rank V hb hg hV n q r
      (ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) (F 0)) =
        ccTensorToHs q rank (n : ℝ) (F r) := by
  obtain ⟨p, hp, he, _⟩ :=
    exists_strong_pair_of_smooth_sobolev_covariant_heat g rank V hb q F hs hd n
  have hpS := (exists_unique_strong_covariant_heat_solution g rank V hb hg hV n q _).unique hp
    (strongCovariantHeatSolutionOperator_isSolution g rank V hb hg hV n q _)
  rw [strongCovariantHeatEvolutionHs_apply g rank V hb hg hV n q hr, ← hpS]
  exact he r hr

end RicciFlow.Analysis.Heat
