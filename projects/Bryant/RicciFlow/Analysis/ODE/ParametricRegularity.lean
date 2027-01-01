/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ParametricSpatialJets
import RicciFlow.Analysis.ODE.ParametricTimeAugmentation

/-! All mixed time and initial-data jets of actual parameter-dependent ODE solutions. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE.Flow

namespace ParametricODE

/-- Actual solutions are smooth jointly in time and initial data on the original open domain. -/
theorem contDiffOn_solution {P W X : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V) (p : P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × W => γ p q.2 q.1) (I ×ˢ A) := by
  have haug := contDiffOn_solutionFamily_of_stays isOpen_univ
    (isOpen_univ.prod (hJ.prod hV)) (timeAugmentedField_contDiffOn hvs p)
    (hI.prod hA) (subset_univ (Icc (0 : ℝ) 1))
    (timeAugmentedInitial_contDiffOn (I := I) has p)
    (timeAugmentedCurve_initial_isIntegralCurveOn hIconv hzero hinit hγ p)
    (timeAugmentedCurve_stays hIconv hzero hIJ hstay p)
  have he : ContDiffOn ℝ ∞ (fun q : ℝ × W => timeAugmentedCurve γ p q 1) (I ×ˢ A) :=
    haug.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq => ⟨hq, by simp⟩)
  simpa only [timeAugmentedCurve, one_mul] using he.snd.snd

universe u v

/-- Every actual mixed `(time, initial data)` jet is jointly continuous in an arbitrary parameter.
The same time and initial domains work for every order; no solution continuity is assumed. -/
theorem continuousOn_iteratedFDeriv_solution
    {P : Type v} {W X : Type u} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V) (m : ℕ) :
    ContinuousOn (fun q : P × (ℝ × W) =>
      iteratedFDeriv ℝ m (fun z => γ q.1 z.2 z.1) q.2) (univ ×ˢ (I ×ˢ A)) := by
  let H : P → (ℝ × W) → (ℝ × (ℝ × X)) := fun p q => timeAugmentedCurve γ p q 1
  have hHs : ∀ p, ContDiffOn ℝ ∞ (H p) (I ×ˢ A) := by
    intro p
    have haug := contDiffOn_solutionFamily_of_stays isOpen_univ
      (isOpen_univ.prod (hJ.prod hV)) (timeAugmentedField_contDiffOn hvs p)
      (hI.prod hA) (subset_univ (Icc (0 : ℝ) 1))
      (timeAugmentedInitial_contDiffOn (I := I) has p)
      (timeAugmentedCurve_initial_isIntegralCurveOn hIconv hzero hinit hγ p)
      (timeAugmentedCurve_stays hIconv hzero hIJ hstay p)
    exact haug.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq => ⟨hq, by simp⟩)
  have hHj (j : ℕ) : ContinuousOn
      (fun q : P × (ℝ × W) => iteratedFDeriv ℝ j (H q.1) q.2) (univ ×ˢ (I ×ˢ A)) :=
    continuousOn_iteratedFDeriv_solution_endpoint j (hI.prod hA) isOpen_univ
      (isOpen_univ.prod (hJ.prod hV)) (by norm_num : (0 : ℝ) ≤ 1) (subset_univ _)
      (timeAugmentedField_contDiffOn hvs)
      (continuousOn_iteratedFDeriv_timeAugmentedField hJ hV hvs hvj)
      (timeAugmentedInitial_contDiffOn (I := I) has)
      (continuousOn_iteratedFDeriv_timeAugmentedInitial hI hA has haj)
      (timeAugmentedCurve_initial_isIntegralCurveOn hIconv hzero hinit hγ)
      (timeAugmentedCurve_stays hIconv hzero hIJ hstay)
      (by simp : (1 : ℝ) ∈ Icc 0 1)
  have hproj : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × X) => z.2.2) := contDiff_snd.snd
  have h := continuousOn_iteratedFDeriv_comp (hI.prod hA) isOpen_univ hHs
    (fun _ => hproj.contDiffOn) (fun _ _ _ => mem_univ _) hHj
    (continuousOn_iteratedFDeriv_const isOpen_univ hproj.contDiffOn) m
  simpa only [H, Function.comp_def, timeAugmentedCurve, one_mul] using h

/-- Joint continuity of actual solutions follows from the same hypotheses,
including at time zero. -/
theorem continuousOn_solution
    {P : Type v} {W X : Type u} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V) :
    ContinuousOn (fun q : P × (ℝ × W) => γ q.1 q.2.2 q.2.1) (univ ×ˢ (I ×ˢ A)) := by
  have h := continuousOn_iteratedFDeriv_solution hA hI hIconv hzero hJ hV hIJ
    hvs hvj has haj hinit hγ hstay 0
  simpa only [iteratedFDeriv_zero_apply, Function.comp_def] using
    (continuous_eval_const (0 : Fin 0 → ℝ × W)).comp_continuousOn h

end ParametricODE
