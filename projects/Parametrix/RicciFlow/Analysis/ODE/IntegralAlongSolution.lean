/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ParametricRegularity
import RicciFlow.Analysis.Integration.Primitive

/-!
# Finite forcing histories along actual ODE solutions

The histories are the displayed interval integrals along the supplied actual
solutions. Their regularity follows from the field, initial data, and forcing.
No regularity of the solution family or history is assumed. These are functions
of time and initial labels. Equality on fibers can define a descended function;
physical smoothness additionally requires actual smooth inverse charts.
-/

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff

namespace ParametricODE

/-- Integrating smooth forcing along actual ODE solutions gives a smooth history
in time and the initial label, on the original common open interval. The integral
anchor `τ` is independent of the solution initial-data time zero. -/
theorem contDiffOn_integral_along_solution_from {P W X F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIc : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (τ : ℝ) (hτ : τ ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (uncurry (v p)) (J ×ˢ V))
    {a : P → W → X} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    {f : P → ℝ × X → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V)) (p : P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × W => ∫ t in τ..q.1, f p (t, γ p q.2 t))
      (I ×ˢ A) := by
  have hs := contDiffOn_solution hA hI hIc hzero hJ hV hIJ hv ha hinit hγ hstay p
  have hgraph : ContDiffOn ℝ ∞ (fun q : ℝ × W => (q.1, γ p q.2 q.1)) (I ×ˢ A) :=
    contDiffOn_fst.prodMk hs
  have hforcing : ContDiffOn ℝ ∞ (fun q : ℝ × W => f p (q.1, γ p q.2 q.1))
      (I ×ˢ A) := (hf p).comp hgraph (fun q hq => ⟨hIJ hq.1, hstay p q.2 hq.2 q.1 hq.1⟩)
  exact intervalIntegral.contDiffOn_primitive hI hA hIc.ordConnected hτ hforcing

/-- Integrating smooth forcing along actual ODE solutions gives a smooth history
in time and the initial label, on the original common open interval. -/
theorem contDiffOn_integral_along_solution {P W X F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIc : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (uncurry (v p)) (J ×ˢ V))
    {a : P → W → X} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    {f : P → ℝ × X → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V)) (p : P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × W => ∫ t in (0 : ℝ)..q.1, f p (t, γ p q.2 t))
      (I ×ˢ A) :=
  contDiffOn_integral_along_solution_from hA hI hIc hzero 0 hzero hJ hV hIJ
    hv ha hinit hγ hstay hf p

universe u v w

/-- Every mixed endpoint/initial-label derivative of the actual forcing history is
jointly continuous in an arbitrary topological parameter, on one common domain.
The fixed integration anchor can precede the chart initial-data time zero. -/
theorem continuousOn_iteratedFDeriv_integral_along_solution_from
    {P : Type v} {W X : Type u} {F : Type w} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIc : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (τ : ℝ) (hτ : τ ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (uncurry (v q.1)) q.2) (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    {f : P → ℝ × X → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V))) (n : ℕ) :
    ContinuousOn (fun q : P × (ℝ × W) => iteratedFDeriv ℝ n
      (fun z : ℝ × W => ∫ t in τ..z.1, f q.1 (t, γ q.1 z.2 t)) q.2)
      (univ ×ˢ (I ×ˢ A)) := by
  have hs (p : P) := contDiffOn_solution hA hI hIc hzero hJ hV hIJ hv ha hinit hγ hstay p
  have hj := continuousOn_iteratedFDeriv_solution hA hI hIc hzero hJ hV hIJ
    hv hvj ha haj hinit hγ hstay
  let G : P → ℝ × W → ℝ × X := fun p q => (q.1, γ p q.2 q.1)
  have hGs (p : P) : ContDiffOn ℝ ∞ (G p) (I ×ˢ A) := contDiffOn_fst.prodMk (hs p)
  have hGj (j : ℕ) : ContinuousOn (fun q : P × (ℝ × W) =>
      iteratedFDeriv ℝ j (G q.1) q.2) (univ ×ˢ (I ×ˢ A)) :=
    _root_.continuousOn_iteratedFDeriv_prodMk (hI.prod hA) (fun _ => contDiffOn_fst) hs
      (_root_.continuousOn_iteratedFDeriv_const (hI.prod hA) contDiffOn_fst) hj j
  have hmap (p : P) : MapsTo (G p) (I ×ˢ A) (J ×ˢ V) :=
    fun q hq => ⟨hIJ hq.1, hstay p q.2 hq.2 q.1 hq.1⟩
  have hforcing (p : P) : ContDiffOn ℝ ∞ (f p ∘ G p) (I ×ˢ A) :=
    (hf p).comp (hGs p) (hmap p)
  have hforcingj (j : ℕ) : ContinuousOn (fun q : P × (ℝ × W) =>
      iteratedFDeriv ℝ j (f q.1 ∘ G q.1) q.2) (univ ×ˢ (I ×ˢ A)) :=
    _root_.continuousOn_iteratedFDeriv_comp (hI.prod hA) (hJ.prod hV)
      hGs hf hmap hGj hfj j
  exact intervalIntegral.continuousOn_iteratedFDeriv_primitive hI hA hIc.ordConnected
    hτ hforcing hforcingj n

/-- Every mixed endpoint/initial-label derivative of the actual forcing history is
jointly continuous in an arbitrary topological parameter, on one common domain. -/
theorem continuousOn_iteratedFDeriv_integral_along_solution
    {P : Type v} {W X : Type u} {F : Type w} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set W} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIc : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hv : ∀ p, ContDiffOn ℝ ∞ (uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (uncurry (v q.1)) q.2) (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    {f : P → ℝ × X → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V))) (n : ℕ) :
    ContinuousOn (fun q : P × (ℝ × W) => iteratedFDeriv ℝ n
      (fun z : ℝ × W => ∫ t in (0 : ℝ)..z.1, f q.1 (t, γ q.1 z.2 t)) q.2)
      (univ ×ˢ (I ×ˢ A)) :=
  continuousOn_iteratedFDeriv_integral_along_solution_from hA hI hIc hzero 0 hzero hJ hV hIJ
    hv hvj ha haj hinit hγ hstay hf hfj n

end ParametricODE
