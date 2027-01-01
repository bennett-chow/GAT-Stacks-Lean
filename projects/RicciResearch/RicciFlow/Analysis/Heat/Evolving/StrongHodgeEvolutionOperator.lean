/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeOperator
import RicciFlow.Analysis.Heat.Evolving.ClassicalStrongHodgePair
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeInclusion
import RicciFlow.Analysis.Parabolic.TimeH1EvaluationRegularity

/-! Canonical Sobolev evolution operators from the constructed strong
Hodge initial-value problem. Time dependence is in operator norm. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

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

/-- The unique bounded strong solution producer, on the entire time slab. -/
def strongHodgeSolutionOperator (n : ℕ) (q : SmoothRiemannianMetric I M) :
    TensorHs q 0 1 ((n + 1 : ℕ) : ℝ) →L[ℝ]
      (timeH1 (TensorHs q 0 1 (n : ℝ)) b ×
        timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b) :=
  (exists_unique_strong_hodge_solution_operator g hb hg hflow n q).choose

/-- The selected operator solves the actual PDE and has the prescribed trace. -/
theorem strongHodgeSolutionOperator_isSolution (n : ℕ) (q : SmoothRiemannianMetric I M)
    (u : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)) :
    IsStrongHodgeSolution q g n b u (strongHodgeSolutionOperator g hb hg hflow n q u) :=
  (exists_unique_strong_hodge_solution_operator g hb hg hflow n q).choose_spec.1 u

/-- Point evaluation of the actual solution operator. Values outside the
specified time slab are set to zero and have no evolution interpretation. -/
def strongHodgeEvolutionHs (n : ℕ) (q : SmoothRiemannianMetric I M) (r : ℝ) :
    TensorHs q 0 1 ((n + 1 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 1 (n : ℝ) :=
  if hr : r ∈ Icc 0 b then
    (timeH1Evaluation hr).comp
      ((ContinuousLinearMap.fst ℝ (timeH1 (TensorHs q 0 1 (n : ℝ)) b)
        (timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b)).comp
        (strongHodgeSolutionOperator g hb hg hflow n q))
  else 0

/-- Inside the slab, evaluation is the canonical continuous representative. -/
theorem strongHodgeEvolutionHs_apply (n : ℕ) (q : SmoothRiemannianMetric I M)
    {r : ℝ} (hr : r ∈ Icc 0 b) (u : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)) :
    strongHodgeEvolutionHs g hb hg hflow n q r u =
      (strongHodgeSolutionOperator g hb hg hflow n q u).1.toFun r := by
  rw [strongHodgeEvolutionHs, dite_eq_left hr]
  rfl

/-- The actual evolution is continuous in operator norm through both endpoints. -/
theorem strongHodgeEvolutionHs_continuousOn (n : ℕ) (q : SmoothRiemannianMetric I M) :
    ContinuousOn (strongHodgeEvolutionHs g hb hg hflow n q) (Icc 0 b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (timeH1Evaluation_continuous (X := TensorHs q 0 1 (n : ℝ)) b).clm_comp
    (continuous_const (y :=
      (ContinuousLinearMap.fst ℝ (timeH1 (TensorHs q 0 1 (n : ℝ)) b)
        (timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b)).comp
        (strongHodgeSolutionOperator g hb hg hflow n q)))
  apply h.congr
  intro r
  simp only [Set.domRestrict_apply, strongHodgeEvolutionHs, dite_eq_left r.property]

/-- The time-zero operator is precisely the natural Sobolev inclusion. -/
theorem strongHodgeEvolutionHs_initial (n : ℕ) (q : SmoothRiemannianMetric I M) :
    strongHodgeEvolutionHs g hb hg hflow n q 0 =
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
        (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [strongHodgeEvolutionHs_apply g hb hg hflow n q ⟨le_rfl, hb.le⟩,
    timeH1.toFun_zero]
  exact (strongHodgeSolutionOperator_isSolution g hb hg hflow n q u).initial_trace

/-- On smooth data, this operator gives exactly the originally constructed
classical Hodge evolution, at every time of the closed interval. -/
theorem strongHodgeEvolutionHs_ccTensorToHs (n : ℕ) (q : SmoothRiemannianMetric I M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) {r : ℝ} (hr : r ∈ Icc 0 b) :
    strongHodgeEvolutionHs g hb hg hflow n q r
      (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) (compactCovariantTensor q η)) =
        ccTensorToHs q 1 (n : ℝ)
          (compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r)) := by
  obtain ⟨p, hp, he, _⟩ := exists_strong_pair_of_oneFormHeatEvolution g hb hg hflow q n η
  have hpS := (exists_unique_strong_hodge_solution g hb hg hflow n q _).unique hp
    (strongHodgeSolutionOperator_isSolution g hb hg hflow n q _)
  rw [strongHodgeEvolutionHs_apply g hb hg hflow n q hr, ← hpS]
  exact he r hr

end RicciFlow.Analysis.Heat
