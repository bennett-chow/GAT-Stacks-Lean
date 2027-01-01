/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness
import RicciFlow.Analysis.ODE.ParametricTangentContinuity
import Mathlib.Analysis.Convex.Basic

/-! Speed and time augmentation of actual ODE families. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE.Flow

namespace ParametricODE

variable {P W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The speed is an additional constant state coordinate. -/
def timeAugmentedField (v : P → ℝ → X → X) (p : P) (_s : ℝ)
    (z : ℝ × (ℝ × X)) : ℝ × (ℝ × X) :=
  (0, z.1, z.1 • v p z.2.1 z.2.2)

/-- Initial data for the augmented equation, with the desired endpoint time as a spatial input. -/
def timeAugmentedInitial (a : P → W → X) (p : P) (q : ℝ × W) : ℝ × (ℝ × X) :=
  (q.1, 0, a p q.2)

/-- An actual original solution induces an actual augmented curve on the fixed interval [0,1]. -/
def timeAugmentedCurve (γ : P → W → ℝ → X) (p : P) (q : ℝ × W) (s : ℝ) :
    ℝ × (ℝ × X) := (q.1, s * q.1, γ p q.2 (s * q.1))

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The augmented curve solves the augmented equation; no smooth parameter hypothesis is used. -/
theorem timeAugmentedCurve_initial_isIntegralCurveOn
    {A : Set W} {I : Set ℝ} (hI : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    {v : P → ℝ → X → X} {a : P → W → X} {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (p : P) (q : ℝ × W) (hq : q ∈ I ×ˢ A) :
    timeAugmentedCurve γ p q 0 = timeAugmentedInitial a p q ∧
      IsIntegralCurveOn (timeAugmentedCurve γ p q) (timeAugmentedField v p) (Icc 0 1) := by
  constructor
  · simp [timeAugmentedCurve, timeAugmentedInitial, hinit p q.2 hq.2]
  · intro s hs
    have hst : s * q.1 ∈ I := hI.smul_mem_of_zero_mem hzero hq.1 hs
    have hd := (hγ p q.2 hq.2 (s * q.1) hst).scomp s
      ((hasDerivAt_id s).mul_const q.1)
    change HasDerivWithinAt (fun r => (q.1, r * q.1, γ p q.2 (r * q.1)))
      (0, q.1, q.1 • v p (s * q.1) (γ p q.2 (s * q.1))) (Icc 0 1) s
    simpa only [one_mul, Function.comp_def, id_eq] using
      ((hasDerivAt_const s q.1).prodMk
        (((hasDerivAt_id s).mul_const q.1).prodMk hd)).hasDerivWithinAt (s := Icc 0 1)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The augmented curve stays in the actual time-state domain on the same fixed interval. -/
theorem timeAugmentedCurve_stays {A : Set W} {I J : Set ℝ} {V : Set X}
    (hI : Convex ℝ I) (hzero : (0 : ℝ) ∈ I) (hIJ : I ⊆ J)
    {γ : P → W → ℝ → X}
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    (p : P) (q : ℝ × W) (hq : q ∈ I ×ˢ A) (s : ℝ) (hs : s ∈ Icc 0 1) :
    timeAugmentedCurve γ p q s ∈ univ ×ˢ (J ×ˢ V) := by
  have hst : s * q.1 ∈ I := hI.smul_mem_of_zero_mem hzero hq.1 hs
  exact ⟨mem_univ _, hIJ hst, hstay p q.2 hq.2 _ hst⟩


omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Smoothness of the actual augmented field on its open time-state domain. -/
theorem timeAugmentedField_contDiffOn {J : Set ℝ} {V : Set X}
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V)) (p : P) :
    ContDiffOn ℝ ∞ (Function.uncurry (timeAugmentedField v p))
      (univ ×ˢ (univ ×ˢ (J ×ˢ V))) := by
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (ℝ × X)) => v p q.2.2.1 q.2.2.2)
      (univ ×ˢ (univ ×ˢ (J ×ˢ V))) :=
    (hv p).comp contDiff_snd.snd.contDiffOn (fun _ hq => hq.2.2)
  exact contDiffOn_const.prodMk
    (contDiff_snd.fst.contDiffOn.prodMk (contDiff_snd.fst.contDiffOn.smul hf))

/-- Smoothness of the augmented initial data on the original initial domain. -/
theorem timeAugmentedInitial_contDiffOn {I : Set ℝ} {A : Set W} {a : P → W → X}
    (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A) (p : P) :
    ContDiffOn ℝ ∞ (timeAugmentedInitial a p) (I ×ˢ A) :=
  contDiff_fst.contDiffOn.prodMk
    (contDiffOn_const.prodMk ((ha p).comp contDiff_snd.contDiffOn (fun _ hq => hq.2)))

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- All actual jets of the speed-augmented field remain jointly continuous. -/
theorem continuousOn_iteratedFDeriv_timeAugmentedField [TopologicalSpace P]
    {J : Set ℝ} {V : Set X} (hJ : IsOpen J) (hV : IsOpen V)
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V))) (j : ℕ) :
    ContinuousOn (fun q : P × (ℝ × (ℝ × (ℝ × X))) =>
      iteratedFDeriv ℝ j (Function.uncurry (timeAugmentedField v q.1)) q.2)
      (univ ×ˢ (univ ×ˢ (univ ×ˢ (J ×ˢ V)))) := by
  let S : Set (ℝ × (ℝ × (ℝ × X))) := univ ×ˢ (univ ×ˢ (J ×ˢ V))
  have hS : IsOpen S := isOpen_univ.prod (isOpen_univ.prod (hJ.prod hV))
  let b : P → (ℝ × (ℝ × (ℝ × X))) → X := fun p q => v p q.2.2.1 q.2.2.2
  have hbs : ∀ p, ContDiffOn ℝ ∞ (b p) S :=
    fun p => (hv p).comp contDiff_snd.snd.contDiffOn (fun _ hq => hq.2.2)
  have hbj := continuousOn_iteratedFDeriv_comp hS (hJ.prod hV)
    (fun _ => contDiff_snd.snd.contDiffOn) hv (fun _ _ hq => hq.2.2)
    (continuousOn_iteratedFDeriv_const hS contDiff_snd.snd.contDiffOn) hj
  have hspeed := continuousOn_iteratedFDeriv_const (P := P) hS
    (contDiff_snd.fst.contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (ℝ × X)) => q.2.1) S)
  have hpair := continuousOn_iteratedFDeriv_prodMk hS
    (fun _ => contDiff_snd.fst.contDiffOn) hbs hspeed hbj
  have hpair_s : ∀ p, ContDiffOn ℝ ∞
      (fun q : ℝ × (ℝ × (ℝ × X)) => (q.2.1, b p q)) S :=
    fun p => contDiff_snd.fst.contDiffOn.prodMk (hbs p)
  have hsmul : ContDiff ℝ ∞ (fun q : ℝ × X => q.1 • q.2) := contDiff_fst.smul contDiff_snd
  have hprod := continuousOn_iteratedFDeriv_comp hS isOpen_univ hpair_s
    (fun _ => hsmul.contDiffOn) (fun _ _ _ => mem_univ _)
    hpair (continuousOn_iteratedFDeriv_const isOpen_univ hsmul.contDiffOn)
  have hprod_s : ∀ p, ContDiffOn ℝ ∞
      (fun q : ℝ × (ℝ × (ℝ × X)) => q.2.1 • b p q) S :=
    fun p => contDiff_snd.fst.contDiffOn.smul (hbs p)
  exact continuousOn_iteratedFDeriv_prodMk hS (fun _ => contDiffOn_const)
    (fun p => contDiff_snd.fst.contDiffOn.prodMk (hprod_s p))
    (continuousOn_iteratedFDeriv_const hS contDiffOn_const)
    (continuousOn_iteratedFDeriv_prodMk hS (fun _ => contDiff_snd.fst.contDiffOn)
      hprod_s hspeed hprod) j

/-- The endpoint time is a genuine spatial input to the augmented initial family. -/
theorem continuousOn_iteratedFDeriv_timeAugmentedInitial [TopologicalSpace P]
    {I : Set ℝ} {A : Set W} (hI : IsOpen I) (hA : IsOpen A)
    {a : P → W → X} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (hj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A)) (j : ℕ) :
    ContinuousOn (fun q : P × (ℝ × W) =>
      iteratedFDeriv ℝ j (timeAugmentedInitial a q.1) q.2) (univ ×ˢ (I ×ˢ A)) := by
  have hcomp := continuousOn_iteratedFDeriv_comp (hI.prod hA) hA
    (fun _ => contDiff_snd.contDiffOn) ha (fun _ _ hq => hq.2)
    (continuousOn_iteratedFDeriv_const (hI.prod hA) contDiff_snd.contDiffOn) hj
  exact continuousOn_iteratedFDeriv_prodMk (hI.prod hA) (fun _ => contDiff_fst.contDiffOn)
    (fun p => contDiffOn_const.prodMk
      ((ha p).comp contDiff_snd.contDiffOn (fun _ hq => hq.2)))
    (continuousOn_iteratedFDeriv_const (hI.prod hA) contDiff_fst.contDiffOn)
    (continuousOn_iteratedFDeriv_prodMk (hI.prod hA) (fun _ => contDiffOn_const)
      (fun p => (ha p).comp contDiff_snd.contDiffOn (fun _ hq => hq.2))
      (continuousOn_iteratedFDeriv_const (hI.prod hA) contDiffOn_const) hcomp) j

end ParametricODE
