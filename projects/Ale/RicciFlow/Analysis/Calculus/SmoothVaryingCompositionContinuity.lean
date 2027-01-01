/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCompositionContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Joint parameter continuity of all spatial composition and derivative jets. -/
noncomputable section
open Set Topology
open scoped ContDiff

variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P]

/-- Continuity of the next actual spatial jet gives continuity of the current
jet of the derivative, at arbitrary parameter-dependent evaluation points. -/
theorem ContinuousOn.iteratedFDeriv_fderiv {f : P → E → F} {x : P → E} {D : Set P} (n : ℕ)
    (h : ContinuousOn (fun p => iteratedFDeriv ℝ (n + 1) (f p) (x p)) D) :
    ContinuousOn (fun p => iteratedFDeriv ℝ n (fderiv ℝ (f p)) (x p)) D := by
  apply ((continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp_continuousOn h).congr
  intro p _
  change iteratedFDeriv ℝ n (fderiv ℝ (f p)) (x p) =
    (continuousMultilinearCurryRightEquiv' ℝ n E F) (iteratedFDeriv ℝ (n + 1) (f p) (x p))
  symm
  rw [iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E F).apply_symm_apply _

/-- Every spatial derivative of a composition with both functions varying is continuous. -/
theorem continuous_iteratedFDerivWithin_comp_joint {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) {f : P → E → F} {g : P → F → G}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s)
    (hg : ∀ p, ContDiffOn ℝ ∞ (g p) t)
    (hft : ∀ p, MapsTo (f p) s t)
    (hfj : ∀ j, Continuous (fun q : P × s => iteratedFDerivWithin ℝ j (f q.1) s q.2))
    (hgj : ∀ j, Continuous (fun q : P × t => iteratedFDerivWithin ℝ j (g q.1) t q.2))
    (n : ℕ) :
    Continuous (fun q : P × s => iteratedFDerivWithin ℝ n (g q.1 ∘ f q.1) s q.2) := by
  have hv : Continuous (fun q : P × s => f q.1 q.2) := by
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hfj 0)
  let φ : P × s → P × t := fun q => (q.1, ⟨f q.1 q.2, hft q.1 q.2.property⟩)
  have hφ : Continuous φ := continuous_fst.prodMk (hv.subtype_mk _)
  have hout (j : ℕ) : Continuous (fun q : P × s =>
      ftaylorSeriesWithin ℝ (g q.1) t (f q.1 q.2) j) := (hgj j).comp hφ
  refine (FormalMultilinearSeries.continuous_taylorComp
    (fun q : P × s => ftaylorSeriesWithin ℝ (f q.1) s q.2)
    (fun q : P × s => ftaylorSeriesWithin ℝ (g q.1) t (f q.1 q.2)) hfj hout n).congr ?_
  intro q
  exact (iteratedFDerivWithin_comp (hg q.1 _ (hft q.1 q.2.property))
    (hf q.1 _ q.2.property) ht.uniqueDiffOn hs.uniqueDiffOn q.2.property
    (hft q.1) (by simp)).symm

/-- Continuous spatial jets of all orders give continuous jets of the actual derivative. -/
theorem continuous_iteratedFDeriv_fderiv {s : Set E} (f : P → E → F)
    (hj : ∀ j, Continuous (fun q : P × s => iteratedFDeriv ℝ j (f q.1) q.2)) (n : ℕ) :
    Continuous (fun q : P × s => iteratedFDeriv ℝ n (fderiv ℝ (f q.1)) q.2) := by
  exact continuousOn_univ.mp (ContinuousOn.iteratedFDeriv_fderiv
    (f := fun q : P × s => f q.1) (x := fun q => (q.2 : E)) n
    ((hj (n + 1)).continuousOn))


/-- Ordinary spatial jets of a scalar product vary continuously on an arbitrary joint domain. -/
theorem continuousOn_iteratedFDeriv_mul {D : Set (P × E)} {f g : P → E → ℝ}
    (hf : ∀ q ∈ D, ContDiffAt ℝ ∞ (f q.1) q.2)
    (hg : ∀ q ∈ D, ContDiffAt ℝ ∞ (g q.1) q.2)
    (hfj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2) D)
    (hgj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1) q.2) D)
    (n : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun x => f q.1 x * g q.1 x) q.2) D := by
  have hpair (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (fun x => (f q.val.1 x, g q.val.1 x)) q.val.2 j) := by
    have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) ℝ ℝ).continuous.comp
      ((continuousOn_iff_continuous_domRestrict.mp (hfj j)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp (hgj j)))
    apply hc.congr
    intro q
    exact (iteratedFDeriv_prodMk (hf q.val q.property) (hg q.val q.property) (by simp)).symm
  have hv : Continuous (fun q : D => (f q.val.1 q.val.2, g q.val.1 q.val.2)) := by
    simpa only [ftaylorSeries, iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hpair 0)
  have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  have hout (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (fun z : ℝ × ℝ => z.1 * z.2)
        (f q.val.1 q.val.2, g q.val.1 q.val.2) j) :=
    (hm.continuous_iteratedFDeriv (by simp)).comp hv
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FormalMultilinearSeries.continuous_taylorComp _ _ hpair hout n).congr
  intro q
  exact (iteratedFDeriv_comp hm.contDiffAt
    ((hf q.val q.property).prodMk (hg q.val q.property)) (by simp)).symm

/-- Ordinary spatial jets of finite sums vary continuously on an arbitrary joint domain. -/
theorem continuousOn_iteratedFDeriv_finsetSum {ι : Type*} {D : Set (P × E)}
    (u : Finset ι) {f : ι → P → E → F}
    (hf : ∀ i ∈ u, ∀ q ∈ D, ContDiffAt ℝ ∞ (f i q.1) q.2)
    (hjet : ∀ i ∈ u, ∀ j,
      ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f i q.1) q.2) D) (n : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun x => ∑ i ∈ u, f i q.1 x) q.2) D := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_finsetSum u (fun i hi =>
    continuousOn_iff_continuous_domRestrict.mp (hjet i hi n))).congr
  intro q
  exact (iteratedFDeriv_fun_sum_apply
    (fun i hi => (hf i hi q.val q.property).of_le (by simp))).symm

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem continuous_restrict {s : Set E} {A : P → E → F}
    (h : ContinuousOn (fun q : P × E => A q.1 q.2) (univ ×ˢ s)) :
    Continuous (fun q : P × s => A q.1 q.2) :=
  h.comp_continuous (continuous_id.prodMap continuous_subtype_val)
    (fun q => ⟨mem_univ _, q.2.property⟩)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem continuous_unrestrict {s : Set E} {A : P → E → F}
    (h : Continuous (fun q : P × s => A q.1 q.2)) :
    ContinuousOn (fun q : P × E => A q.1 q.2) (univ ×ˢ s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk (fun q => q.property.2)))

/-- Joint ordinary jets of the derivative follow from all jets of the original family. -/
theorem continuousOn_iteratedFDeriv_fderiv {s : Set E} {f : P → E → F}
    (hj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s)) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ s) :=
  ContinuousOn.iteratedFDeriv_fderiv j (hj (j + 1))

/-- Pairing preserves a joint jet through the supplied regularity order. Only
the displayed order of input-jet continuity is required, including order zero. -/
theorem continuousOn_iteratedFDeriv_prodMk_of_le (N : ℕ∞) {s : Set E} (hs : IsOpen s)
    {f : P → E → F} {g : P → E → G}
    (hf : ∀ p, ContDiffOn ℝ N (f p) s) (hg : ∀ p, ContDiffOn ℝ N (g p) s)
    (j : ℕ) (hj : (j : ℕ∞) ≤ N)
    (hfj : ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ s))
    (hgj : ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1) q.2) (univ ×ˢ s)) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ j (fun x => (f q.1 x, g q.1 x)) q.2) (univ ×ˢ s) := by
  apply ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous.comp_continuousOn
    (hfj.prodMk hgj)).congr
  intro q hq
  exact (iteratedFDeriv_prodMk ((hf q.1).contDiffAt (hs.mem_nhds hq.2))
    ((hg q.1).contDiffAt (hs.mem_nhds hq.2)) (by exact_mod_cast hj))

/-- Pairing smooth families preserves joint continuity of every ordinary jet. -/
theorem continuousOn_iteratedFDeriv_prodMk {s : Set E} (hs : IsOpen s)
    {f : P → E → F} {g : P → E → G}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s) (hg : ∀ p, ContDiffOn ℝ ∞ (g p) s)
    (hfj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s))
    (hgj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1) q.2)
      (univ ×ˢ s)) (j : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ j (fun x => (f q.1 x, g q.1 x)) q.2) (univ ×ˢ s) := by
  exact continuousOn_iteratedFDeriv_prodMk_of_le ⊤ hs hf hg j le_top (hfj j) (hgj j)

/-- Composition on fixed open domains preserves joint continuity of every ordinary jet. -/
theorem continuousOn_iteratedFDeriv_comp {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {f : P → E → F} {g : P → F → G}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s) (hg : ∀ p, ContDiffOn ℝ ∞ (g p) t)
    (hmap : ∀ p, MapsTo (f p) s t)
    (hfj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ s))
    (hgj : ∀ j, ContinuousOn (fun q : P × F => iteratedFDeriv ℝ j (g q.1) q.2)
      (univ ×ˢ t)) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (g q.1 ∘ f q.1) q.2)
      (univ ×ˢ s) := by
  have hfi (k : ℕ) : Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ k (f q.1) s q.2) := by
    apply (continuous_restrict (A := fun p x => iteratedFDeriv ℝ k (f p) x) (hfj k)).congr
    intro q
    exact (iteratedFDerivWithin_of_isOpen k hs q.2.property).symm
  have hgi (k : ℕ) : Continuous (fun q : P × t =>
      iteratedFDerivWithin ℝ k (g q.1) t q.2) := by
    apply (continuous_restrict (A := fun p x => iteratedFDeriv ℝ k (g p) x) (hgj k)).congr
    intro q
    exact (iteratedFDerivWithin_of_isOpen k ht q.2.property).symm
  apply continuous_unrestrict (A := fun p x => iteratedFDeriv ℝ j (g p ∘ f p) x)
  apply (continuous_iteratedFDerivWithin_comp_joint hs ht hf hg hmap hfi hgi j).congr
  intro q
  exact iteratedFDerivWithin_of_isOpen j hs q.2.property

/-- A fixed smooth map has jointly continuous ordinary jets with any parameter space. -/
theorem continuousOn_iteratedFDeriv_const {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j f q.2) (univ ×ˢ s) := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by simp) hs.uniqueDiffOn
  apply (h.comp (continuous_snd : Continuous (Prod.snd : P × E → E)).continuousOn
    (fun _ hq => hq.2)).congr
  intro q hq
  exact (iteratedFDerivWithin_of_isOpen (f := f) j hs hq.2).symm
