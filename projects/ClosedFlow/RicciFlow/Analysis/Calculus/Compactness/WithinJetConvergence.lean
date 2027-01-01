/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCompositionContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Sequences

/-! # Uniform convergence of genuine within-jets

These operations retain the original differentiation set. In particular, smooth
postcomposition on a compact observation set does not require an extension across
a boundary face. The composition proof uses compactness and the finite Taylor
composition formula, not an assumed bound for the derivatives of the composite.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus.Compactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem uniform_of_moving_points {A B : Type*} [MetricSpace A] [MetricSpace B]
    {Q : Set A} (hQ : IsCompact Q) {f : ℕ → A → B} {g : A → B}
    (hg : ContinuousOn g Q)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → A, ∀ p ∈ Q,
      Tendsto x atTop (𝓝[Q] p) →
        Tendsto (fun n => f (φ n) (x n)) atTop (𝓝 (g p))) :
    TendstoUniformlyOn f g atTop Q := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose m hm x hx hbad using hn
  obtain ⟨p, hp, ψ, hψ, hxp⟩ := hQ.isSeqCompact hx
  have hmTop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hxQ : Tendsto (x ∘ ψ) atTop (𝓝[Q] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxp, Eventually.of_forall (fun i => hx (ψ i))⟩
  have hf := h (m ∘ ψ) (hmTop.comp hψ.tendsto_atTop) (x ∘ ψ) p hp hxQ
  have hg' := (hg p hp).tendsto.comp hxQ
  have hd := hf.dist hg'
  have he : ∀ᶠ i in atTop, dist (f (m (ψ i)) (x (ψ i))) (g (x (ψ i))) < ε :=
    (tendsto_order.1 hd).2 ε (by simpa using hε)
  obtain ⟨i, hi⟩ := he.exists
  exact (not_lt_of_ge (hbad (ψ i))) (by simpa only [dist_comm] using hi)

/-- Equality on the original differentiation domain preserves every full within-jet. -/
theorem tendstoUniformlyOn_within_jets_congr
    {s Q : Set E} (hQs : Q ⊆ s) {f f' : ℕ → E → F} {g g' : E → F}
    (hf : ∀ n, EqOn (f n) (f' n) s) (hg : EqOn g g' s)
    (h : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q) (k : ℕ) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f' n) s)
      (iteratedFDerivWithin ℝ k g' s) atTop Q := by
  exact ((h k).congr (Eventually.of_forall fun n x hx =>
    iteratedFDerivWithin_congr (hf n) (hQs hx) k)).congr_right
      (fun x hx => iteratedFDerivWithin_congr hg (hQs hx) k)

/-- Fixed continuous linear maps preserve uniform convergence of every within-jet. -/
theorem tendstoUniformlyOn_within_jets_clm
    {s Q : Set E} (hs : UniqueDiffOn ℝ s) (hQs : Q ⊆ s)
    {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) (hg : ContDiffOn ℝ ∞ g s)
    (h : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q) (L : F →L[ℝ] G) (k : ℕ) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (L ∘ f n) s)
      (iteratedFDerivWithin ℝ k (L ∘ g) s) atTop Q := by
  have hh := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin k => E) F G L).lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn (h k)
  refine (hh.congr (Eventually.of_forall fun n x hx => ?_)).congr_right (fun x hx => ?_)
  · exact (L.iteratedFDerivWithin_comp_left (hf n x (hQs hx)) hs (hQs hx) (by simp)).symm
  · exact (L.iteratedFDerivWithin_comp_left (hg x (hQs hx)) hs (hQs hx) (by simp)).symm

/-- Differentiating within the same set shifts the full jet order by one. -/
theorem tendstoUniformlyOn_within_jets_fderiv
    {s Q : Set E} (hs : UniqueDiffOn ℝ s) (hQs : Q ⊆ s)
    {f : ℕ → E → F} {g : E → F}
    (h : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q) (k : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (fderivWithin ℝ (f n) s) s)
      (iteratedFDerivWithin ℝ k (fderivWithin ℝ g s) s) atTop Q := by
  have hh := (continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn (h (k + 1))
  refine (hh.congr (Eventually.of_forall fun n x hx => ?_)).congr_right (fun x hx => ?_)
  · dsimp only [Function.comp_apply]
    rw [iteratedFDerivWithin_succ_eq_comp_right hs (hQs hx)]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).apply_symm_apply _
  · dsimp only [Function.comp_apply]
    rw [iteratedFDerivWithin_succ_eq_comp_right hs (hQs hx)]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).apply_symm_apply _

/-- Pairing maps preserves convergence of their actual full within-jets. -/
theorem tendstoUniformlyOn_within_jets_prod
    {s Q : Set E} (hs : UniqueDiffOn ℝ s) (hQs : Q ⊆ s)
    {f : ℕ → E → F} {g : E → F} {u : ℕ → E → G} {v : E → G}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) (hg : ContDiffOn ℝ ∞ g s)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) s) (hv : ContDiffOn ℝ ∞ v s)
    (h : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q)
    (h' : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (u n) s)
      (iteratedFDerivWithin ℝ k v s) atTop Q) (k : ℕ) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (fun x => (f n x, u n x)) s)
      (iteratedFDerivWithin ℝ k (fun x => (g x, v x)) s) atTop Q := by
  have hh := ((h k).prodMk (h' k)).seq_tendstoUniformlyOn
    (fun n : ℕ => (n, n)) (tendsto_id.prodMk tendsto_id)
  have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn hh
  refine (hc.congr (Eventually.of_forall fun n x hx => ?_)).congr_right (fun x hx => ?_)
  · exact (iteratedFDerivWithin_prodMk (hf n x (hQs hx)) (hu n x (hQs hx))
      hs (hQs hx) (by simp)).symm
  · exact (iteratedFDerivWithin_prodMk (hg x (hQs hx)) (hv x (hQs hx))
      hs (hQs hx) (by simp)).symm

/-- Finitely many component jets give the jets of the actual finite vector-valued map. -/
theorem tendstoUniformlyOn_within_jets_pi {ι : Type*} [Fintype ι]
    {s Q : Set E} (hs : UniqueDiffOn ℝ s) (hQ : IsCompact Q) (hQs : Q ⊆ s)
    {f : ℕ → E → ι → F} {g : E → ι → F}
    (hf : ∀ n i, ContDiffOn ℝ ∞ (fun x => f n x i) s)
    (hg : ∀ i, ContDiffOn ℝ ∞ (fun x => g x i) s)
    (h : ∀ i k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (fun x => f n x i) s)
      (iteratedFDerivWithin ℝ k (fun x => g x i) s) atTop Q) (k : ℕ) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q := by
  have hfn (n : ℕ) : ContDiffOn ℝ ∞ (f n) s := contDiffOn_pi.mpr (hf n)
  have hgn : ContDiffOn ℝ ∞ g s := contDiffOn_pi.mpr hg
  have heq (v : E → ι → F) (hv : ContDiffOn ℝ ∞ v s) {x : E} (hx : x ∈ s) :
      iteratedFDerivWithin ℝ k v s x = ContinuousMultilinearMap.pi
        (fun i => iteratedFDerivWithin ℝ k (fun y => v y i) s x) := by
    ext m i
    have hi := (ContinuousLinearMap.proj i).iteratedFDerivWithin_comp_left
      (hv x hx) hs hx (i := k) (by simp)
    exact (congrArg (fun A => A m) hi).symm
  apply uniform_of_moving_points hQ
    ((hgn.continuousOn_iteratedFDerivWithin (by simp) hs).mono hQs)
  intro φ hφ x p hp hx
  have hi (i : ι) := ((h i k).seq_tendstoUniformlyOn φ hφ).tendsto_comp
    (((hg i).continuousOn_iteratedFDerivWithin (by simp) hs).mono hQs p hp) hx
  have hc := (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin k => E)
    (E' := fun _ : ι => F)).continuous.tendsto _ |>.comp (tendsto_pi_nhds.mpr hi)
  rw [heq g hgn (hQs hp)]
  apply hc.congr'
  filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
  exact (heq (f (φ n)) (hfn (φ n)) (hQs hn)).symm

/-- Smooth postcomposition preserves all full within-jets uniformly on compact
sets. Invertibility or other open-range conditions belong to the actual values,
not to caller-supplied derivative bounds for the composite. -/
theorem tendstoUniformlyOn_within_jets_comp
    {s Q : Set E} (hs : UniqueDiffOn ℝ s) (hQ : IsCompact Q) (hQs : Q ⊆ s)
    {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) (hg : ContDiffOn ℝ ∞ g s)
    (h : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop Q)
    {V : Set F} (hV : IsOpen V) {A : F → G} (hA : ContDiffOn ℝ ∞ A V)
    (hfm : ∀ n, MapsTo (f n) s V) (hgm : MapsTo g s V) (k : ℕ) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (A ∘ f n) s)
      (iteratedFDerivWithin ℝ k (A ∘ g) s) atTop Q := by
  have hAg := hA.comp hg hgm
  apply uniform_of_moving_points hQ
    ((hAg.continuousOn_iteratedFDerivWithin (by simp) hs).mono hQs)
  intro φ hφ x p hp hx
  have hin (j : ℕ) := ((h j).seq_tendstoUniformlyOn φ hφ).tendsto_comp
    ((hg.continuousOn_iteratedFDerivWithin (by simp) hs).mono hQs p hp) hx
  have hv : Tendsto (fun n => f (φ n) (x n)) atTop (𝓝 (g p)) := by
    exact (continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _ |>.comp (hin 0)
  have hvV : Tendsto (fun n => f (φ n) (x n)) atTop (𝓝[V] (g p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, (hx.eventually self_mem_nhdsWithin).mono
      (fun n hn => hfm (φ n) (hQs hn))⟩
  have hout (j : ℕ) :=
    (hA.continuousOn_iteratedFDerivWithin (m := j) (by simp) hV.uniqueDiffOn
      (g p) (hgm (hQs hp))).tendsto.comp hvV
  let P := ∀ j : ℕ, E [×j]→L[ℝ] F
  let Q' := ∀ j : ℕ, F [×j]→L[ℝ] G
  have ht : Continuous (fun z : P × Q' => FormalMultilinearSeries.taylorComp z.2 z.1 k) :=
    FormalMultilinearSeries.continuous_taylorComp
      (fun z : P × Q' => z.1) (fun z => z.2)
      (fun j => (continuous_apply j).comp continuous_fst)
      (fun j => (continuous_apply j).comp continuous_snd) k
  have hc := ht.tendsto _ |>.comp
    ((tendsto_pi_nhds.mpr hin).prodMk_nhds (tendsto_pi_nhds.mpr hout))
  rw [iteratedFDerivWithin_comp (hA _ (hgm (hQs hp))) (hg p (hQs hp))
    hV.uniqueDiffOn hs (hQs hp) hgm (by simp)]
  apply hc.congr'
  filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
  exact (iteratedFDerivWithin_comp (hA _ (hfm (φ n) (hQs hn)))
    (hf (φ n) _ (hQs hn)) hV.uniqueDiffOn hs (hQs hn) (hfm (φ n)) (by simp)).symm

end RicciFlow.Analysis.Calculus.Compactness
