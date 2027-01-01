/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Convergence calculus for ordinary spatial jets

At varying spatial points all derivatives of a sequence can be
tested in the operator norm. The composition rule follows from the finite
ordered-partition formula for the iterated Fréchet derivative.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace BryantLaw
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {L : Filter ι} {p : ι → E} {x : E}

/-- Convergence of actual Euclidean spatial derivatives of every order.
The scale and time variables may both be part of the index filter. -/
structure JetsConverge (L : Filter ι) (p : ι → E) (x : E) (f : ι → E → F) (u : E → F) : Prop where
  smooth : ∀ᶠ i in L, ContDiffAt ℝ ∞ (f i) (p i)
  limitSmooth : ContDiffAt ℝ ∞ u x
  jets : ∀ k : ℕ, Tendsto (fun i => iteratedFDeriv ℝ k (f i) (p i)) L
    (𝓝 (iteratedFDeriv ℝ k u x))

namespace JetsConverge
variable {f : ι → E → F} {u : E → F}
theorem value (h : JetsConverge L p x f u) : Tendsto (fun i => f i (p i)) L (𝓝 (u x)) := by
  have he := (h.jets 0).eval_const (fun _ : Fin 0 => (0 : E))
  simpa using he

theorem congr {g : ι → E → F} {v : E → F} (h : JetsConverge L p x f u)
    (hi : ∀ᶠ i in L, f i =ᶠ[𝓝 (p i)] g i) (h₀ : u =ᶠ[𝓝 x] v) : JetsConverge L p x g v := by
  refine ⟨(h.smooth.and hi).mono (fun _ h => h.1.congr_of_eventuallyEq h.2.symm),
    h.limitSmooth.congr_of_eventuallyEq h₀.symm, fun k => ?_⟩
  rw [← (h₀.iteratedFDeriv ℝ k).self_of_nhds]
  exact (h.jets k).congr' (hi.mono fun _ hi => (hi.iteratedFDeriv ℝ k).self_of_nhds)

theorem fderiv (h : JetsConverge L p x f u) :
    JetsConverge L p x (fun i => _root_.fderiv ℝ (f i)) (_root_.fderiv ℝ u) := by
  refine ⟨h.smooth.mono (fun _ hi => hi.fderiv_right (m := ∞) le_rfl),
    h.limitSmooth.fderiv_right (m := ∞) le_rfl,fun k => ?_⟩
  let e := continuousMultilinearCurryRightEquiv' ℝ k E F
  have hh := e.continuous.continuousAt.tendsto.comp (h.jets (k+1))
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply,Function.comp_def,e] using hh

theorem prod {g : ι → E → G} {v : E → G}
    (hf : JetsConverge L p x f u) (hg : JetsConverge L p x g v) :
    JetsConverge L p x (fun i z => (f i z,g i z)) (fun z => (u z,v z)) := by
  refine ⟨(hf.smooth.and hg.smooth).mono (fun _ h => h.1.prodMk h.2),
    hf.limitSmooth.prodMk hg.limitSmooth,fun k => ?_⟩
  let e := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G
  have hh := e.continuous.continuousAt.tendsto.comp ((hf.jets k).prodMk_nhds (hg.jets k))
  rw [iteratedFDeriv_prodMk hf.limitSmooth hg.limitSmooth (by simp)]
  apply hh.congr'
  filter_upwards [hf.smooth,hg.smooth] with i h₁ h₂
  exact (iteratedFDeriv_prodMk h₁ h₂ (by simp)).symm

/-- Postcomposition by a smooth map includes nonlinear inversion on its open
regular locus. The regularity of the postcomposition is required only at
the values met by the sequence and its limit. -/
theorem postcomp (hf : JetsConverge L p x f u) (P : F → G)
    (hs : ContDiffAt ℝ ∞ P (u x)) (hi : ∀ᶠ i in L, ContDiffAt ℝ ∞ P (f i (p i))) :
    JetsConverge L p x (fun i => P ∘ f i) (P ∘ u) := by
  refine ⟨(hf.smooth.and hi).mono (fun _ h => h.2.comp _ h.1),hs.comp _ hf.limitSmooth,fun k => ?_⟩
  rw [iteratedFDeriv_comp hs hf.limitSmooth (by simp)]
  have he (c : OrderedFinpartition k) :
      Tendsto (fun i => (ftaylorSeries ℝ P (f i (p i))).compAlongOrderedFinpartition
        (ftaylorSeries ℝ (f i) (p i)) c) L
        (𝓝 ((ftaylorSeries ℝ P (u x)).compAlongOrderedFinpartition (ftaylorSeries ℝ u x) c)) := by
    have hp := (hs.continuousAt_iteratedFDeriv (k := c.length) (by simp)).tendsto.comp hf.value
    have hd := (c.compAlongOrderedFinpartitionL ℝ E F G).continuous.continuousAt.tendsto.comp hp
    have hq := tendsto_pi_nhds.mpr fun j : Fin c.length => hf.jets (c.partSize j)
    exact hd.eval hq
  apply (tendsto_finsetSum (s := Finset.univ) (fun c _ => he c)).congr'
  filter_upwards [hf.smooth,hi] with i h₁ h₂
  exact (iteratedFDeriv_comp h₂ h₁ (by simp)).symm

theorem postcomp_smooth (hf : JetsConverge L p x f u) (P : F → G) (hP : ContDiff ℝ ∞ P) :
    JetsConverge L p x (fun i => P ∘ f i) (P ∘ u) :=
  hf.postcomp P hP.contDiffAt (.of_forall fun _ => hP.contDiffAt)

theorem constant (v : F) : JetsConverge L p x (fun _ _ => v) (fun _ => v) :=
  by
    refine ⟨.of_forall (fun _ => contDiffAt_const),contDiffAt_const,fun k => ?_⟩
    cases k with
    | zero => exact tendsto_const_nhds
    | succ k => simp only [iteratedFDeriv_succ_const]; exact tendsto_const_nhds

theorem clm (hf : JetsConverge L p x f u) (B : F →L[ℝ] G) :
    JetsConverge L p x (fun i z => B (f i z)) (fun z => B (u z)) :=
  hf.postcomp_smooth B B.contDiff

theorem clm_apply {T : ι → E → F →L[ℝ] G} {U : E → F →L[ℝ] G}
    (hT : JetsConverge L p x T U) (hf : JetsConverge L p x f u) :
    JetsConverge L p x (fun i z => T i z (f i z)) (fun z => U z (u z)) :=
  (hT.prod hf).postcomp_smooth (fun p => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)

theorem add {g : ι → E → F} {v : E → F}
    (hf : JetsConverge L p x f u) (hg : JetsConverge L p x g v) :
    JetsConverge L p x (fun i z => f i z + g i z) (fun z => u z + v z) :=
  (hf.prod hg).postcomp_smooth (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem sub {g : ι → E → F} {v : E → F}
    (hf : JetsConverge L p x f u) (hg : JetsConverge L p x g v) :
    JetsConverge L p x (fun i z => f i z - g i z) (fun z => u z - v z) :=
  (hf.prod hg).postcomp_smooth (fun p => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

theorem smul {a : ι → E → ℝ} {b : E → ℝ}
    (ha : JetsConverge L p x a b) (hf : JetsConverge L p x f u) :
    JetsConverge L p x (fun i z => a i z • f i z) (fun z => b z • u z) :=
  (ha.prod hf).postcomp_smooth (fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

theorem sum {κ : Type*} (S : Finset κ) {a : κ → ι → E → F} {b : κ → E → F}
    (ha : ∀ j ∈ S, JetsConverge L p x (a j) (b j)) :
    JetsConverge L p x (fun i z => ∑ j ∈ S, a j i z) (fun z => ∑ j ∈ S, b j z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (constant (L := L) (p := p) (x := x) (0 : F))
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    apply (ha j (Finset.mem_insert_self _ _)).add
    exact ih fun k hk => ha k (Finset.mem_insert_of_mem hk)

end JetsConverge
end BryantLaw
