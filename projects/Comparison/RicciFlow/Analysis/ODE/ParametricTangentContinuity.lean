/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity
import DifferentialGeometry.Analysis.ODE.Flow.ParamTangent

/-! Arbitrary-parameter joint jet continuity of the actual tangent ODE and initial data. -/
noncomputable section
open Set Function Topology
open scoped ContDiff

namespace ParametricODE

variable {P E F G : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Retains the historical parameter and instance order.
See the root-namespace theorem of the same name for the primary general API. -/
theorem continuousOn_iteratedFDeriv_fderiv {s : Set E} {f : P → E → F}
    (hj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s)) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ s) :=
  _root_.continuousOn_iteratedFDeriv_fderiv hj j

/-- Retains the historical parameter and instance order.
See the root-namespace theorem of the same name for the primary general API. -/
theorem continuousOn_iteratedFDeriv_prodMk {s : Set E} (hs : IsOpen s)
    {f : P → E → F} {g : P → E → G}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s) (hg : ∀ p, ContDiffOn ℝ ∞ (g p) s)
    (hfj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s))
    (hgj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1) q.2)
      (univ ×ˢ s)) (j : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ j (fun x => (f q.1 x, g q.1 x)) q.2) (univ ×ˢ s) :=
  _root_.continuousOn_iteratedFDeriv_prodMk hs hf hg hfj hgj j

/-- Retains the historical parameter and instance order.
See the root-namespace theorem of the same name for the primary general API. -/
theorem continuousOn_iteratedFDeriv_comp {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {f : P → E → F} {g : P → F → G}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s) (hg : ∀ p, ContDiffOn ℝ ∞ (g p) t)
    (hmap : ∀ p, MapsTo (f p) s t)
    (hfj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s))
    (hgj : ∀ j, ContinuousOn (fun q : P × F => iteratedFDeriv ℝ j (g q.1) q.2)
      (univ ×ˢ t)) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1 ∘ f q.1) q.2)
      (univ ×ˢ s) :=
  _root_.continuousOn_iteratedFDeriv_comp hs ht hf hg hmap hfj hgj j

/-- Retains the historical parameter and instance order.
See the root-namespace theorem of the same name for the primary general API. -/
theorem continuousOn_iteratedFDeriv_const {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j f q.2) (univ ×ˢ s) :=
  _root_.continuousOn_iteratedFDeriv_const hs hf j

open DifferentialGeometry.Analysis.ODE.Flow

/-- The actual initial tangent graph has jointly continuous spatial jets of every order. -/
theorem continuousOn_iteratedFDeriv_paramTangentInitial {A : Set E} (hA : IsOpen A)
    {ξ : P → E → F} (hξ : ∀ p, ContDiffOn ℝ ∞ (ξ p) A)
    (hj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (ξ q.1) q.2)
      (univ ×ˢ A)) (j : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ j (paramTangentInitial (ξ q.1)) q.2) (univ ×ˢ A) :=
  continuousOn_iteratedFDeriv_prodMk hA hξ (fun p => (hξ p).fderiv_of_isOpen hA (by simp)) hj
    (continuousOn_iteratedFDeriv_fderiv hj) j

/-- The actual tangent vector field has jointly continuous time and state jets of every order. -/
theorem continuousOn_iteratedFDeriv_paramTangentVF
    (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {J : Set ℝ} (hJ : IsOpen J) {Ω : Set E} (hΩ : IsOpen Ω)
    {v : P → ℝ → E → E} (hv : ∀ p, ContDiffOn ℝ ∞ (uncurry (v p)) (J ×ˢ Ω))
    (hj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × E) => iteratedFDeriv ℝ j (uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ Ω))) (j : ℕ) :
    ContinuousOn (fun q : P × (ℝ × (E × (Q →L[ℝ] E))) =>
      iteratedFDeriv ℝ j (uncurry (paramTangentVF Q (v q.1))) q.2)
      (univ ×ˢ (J ×ˢ (Ω ×ˢ univ))) := by
  let S : Set (ℝ × (E × (Q →L[ℝ] E))) := J ×ˢ (Ω ×ˢ univ)
  have hS : IsOpen S := hJ.prod (hΩ.prod isOpen_univ)
  let π : ℝ × (E × (Q →L[ℝ] E)) → ℝ × E := fun q => (q.1, q.2.1)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hπmap : MapsTo π S (J ×ˢ Ω) := fun _ hq => ⟨hq.1, hq.2.1⟩
  let post : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hdf (p : P) : ContDiffOn ℝ ∞ (fderiv ℝ (uncurry (v p))) (J ×ˢ Ω) :=
    (hv p).fderiv_of_isOpen (hJ.prod hΩ) (by simp)
  have hpostj (k : ℕ) : ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ k (fun x => post (fderiv ℝ (uncurry (v q.1)) x)) q.2)
      (univ ×ˢ (J ×ˢ Ω)) :=
    continuousOn_iteratedFDeriv_comp (hJ.prod hΩ) isOpen_univ hdf
      (fun _ => post.contDiff.contDiffOn) (fun _ _ _ => mem_univ _)
      (continuousOn_iteratedFDeriv_fderiv (f := fun p => uncurry (v p)) hj)
      (continuousOn_iteratedFDeriv_const isOpen_univ post.contDiff.contDiffOn) k
  have hpartial (p : P) : ContDiffOn ℝ ∞
      (fun q : ℝ × E => fderiv ℝ (v p q.1) q.2) (J ×ˢ Ω) :=
    contDiffOn_partial_fderiv_of_succ_local (hJ.prod hΩ) ((hv p).of_le (by simp))
  have hpartialj (k : ℕ) : ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ k (fun x : ℝ × E => fderiv ℝ (v q.1 x.1) x.2) q.2)
      (univ ×ˢ (J ×ˢ Ω)) := by
    apply (hpostj k).congr
    intro q hq
    have heq : (fun x : ℝ × E => fderiv ℝ (v q.1 x.1) x.2) =ᶠ[𝓝 q.2]
        (fun x => post (fderiv ℝ (uncurry (v q.1)) x)) :=
      Filter.eventuallyEq_of_mem ((hJ.prod hΩ).mem_nhds hq.2)
        (partial_fderiv_eq_comp_inr_on_open (hJ.prod hΩ) ((hv q.1).of_le (by simp)))
    exact (heq.iteratedFDeriv ℝ k).eq_of_nhds
  have hfirst (p : P) : ContDiffOn ℝ ∞ (fun q => v p q.1 q.2.1) S :=
    (hv p).comp hπ.contDiffOn hπmap
  have hfirstj (k : ℕ) : ContinuousOn (fun q : P × (ℝ × (E × (Q →L[ℝ] E))) =>
      iteratedFDeriv ℝ k (fun x => v q.1 x.1 x.2.1) q.2) (univ ×ˢ S) :=
    continuousOn_iteratedFDeriv_comp hS (hJ.prod hΩ) (fun _ => hπ.contDiffOn) hv
      (fun _ => hπmap) (continuousOn_iteratedFDeriv_const hS hπ.contDiffOn) hj k
  have hA (p : P) : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × (Q →L[ℝ] E)) => fderiv ℝ (v p q.1) q.2.1) S :=
    (hpartial p).comp hπ.contDiffOn hπmap
  have hAj (k : ℕ) : ContinuousOn (fun q : P × (ℝ × (E × (Q →L[ℝ] E))) =>
      iteratedFDeriv ℝ k (fun x => fderiv ℝ (v q.1 x.1) x.2.1) q.2) (univ ×ˢ S) :=
    continuousOn_iteratedFDeriv_comp hS (hJ.prod hΩ) (fun _ => hπ.contDiffOn) hpartial
      (fun _ => hπmap) (continuousOn_iteratedFDeriv_const hS hπ.contDiffOn) hpartialj k
  have hZ : ContDiff ℝ ∞ (fun q : ℝ × (E × (Q →L[ℝ] E)) => q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hcomp : ContDiff ℝ ∞
      (fun q : (E →L[ℝ] E) × (Q →L[ℝ] E) => q.1.comp q.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Q) (F := E) (G := E)).contDiff
  have hsecond (p : P) : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × (Q →L[ℝ] E)) => (fderiv ℝ (v p q.1) q.2.1).comp q.2.2) S :=
    hcomp.contDiffOn.comp ((hA p).prodMk hZ.contDiffOn) (fun _ _ => mem_univ _)
  have hsecondj (k : ℕ) : ContinuousOn (fun q : P × (ℝ × (E × (Q →L[ℝ] E))) =>
      iteratedFDeriv ℝ k (fun x => (fderiv ℝ (v q.1 x.1) x.2.1).comp x.2.2) q.2)
      (univ ×ˢ S) :=
    continuousOn_iteratedFDeriv_comp hS isOpen_univ
      (fun p => (hA p).prodMk hZ.contDiffOn) (fun _ => hcomp.contDiffOn)
      (fun _ _ _ => mem_univ _)
      (continuousOn_iteratedFDeriv_prodMk hS hA (fun _ => hZ.contDiffOn) hAj
        (continuousOn_iteratedFDeriv_const hS hZ.contDiffOn))
      (continuousOn_iteratedFDeriv_const isOpen_univ hcomp.contDiffOn) k
  exact continuousOn_iteratedFDeriv_prodMk hS hfirst hsecond hfirstj hsecondj j

end ParametricODE
