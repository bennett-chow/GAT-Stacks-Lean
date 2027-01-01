/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.IntervalIntegralRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Anchored primitives on open time intervals, with ordinary spatial variables. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace intervalIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An anchored integral is jointly smooth in its endpoint and spatial variable on
an open time interval. The input function need only be smooth on that same product. -/
theorem contDiffOn_primitive {n : ℕ∞} {I : Set ℝ} {U : Set E}
    (hI : IsOpen I) (hU : IsOpen U) (hIc : OrdConnected I) {a : ℝ} (ha : a ∈ I)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ n f (I ×ˢ U)) :
    ContDiffOn ℝ n (fun q : ℝ × E => ∫ t in a..q.1, f (t, q.2)) (I ×ˢ U) := by
  let T : (ℝ × E) × ℝ → ℝ × E := fun z => (z.2, z.1.2)
  have hT : ContDiff ℝ n T := by fun_prop
  let Ω := T ⁻¹' (I ×ˢ U)
  apply contDiffOn_intervalIntegral (hI.prod hU)
    ((hI.prod hU).preimage hT.continuous)
    (hf.comp hT.contDiffOn (fun _ hz => hz)) contDiffOn_const contDiffOn_fst
  intro x hx t ht
  exact ⟨hIc.uIcc_subset ha hx.1 ht, hx.2⟩

/-- All endpoint and spatial derivatives of the actual anchored integral vary
continuously in a merely topological external parameter. -/
theorem continuousOn_iteratedFDeriv_primitive {P : Type*} [TopologicalSpace P]
    [CompleteSpace F] {I : Set ℝ} {U : Set E}
    (hI : IsOpen I) (hU : IsOpen U) (hIc : OrdConnected I) {a : ℝ} (ha : a ∈ I)
    {f : P → ℝ × E → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (I ×ˢ U))
    (hj : ∀ j, ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (I ×ˢ U))) (n : ℕ) :
    ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ n (fun z : ℝ × E => ∫ t in a..z.1, f q.1 (t, z.2)) q.2)
      (univ ×ˢ (I ×ˢ U)) := by
  let T : (ℝ × E) × ℝ → ℝ × E := fun z => (z.2, z.1.2)
  have hT : ContDiff ℝ ∞ T := by fun_prop
  let Ω := T ⁻¹' (I ×ˢ U)
  have hΩ : IsOpen Ω := (hI.prod hU).preimage hT.continuous
  have hg (p : P) : ContDiffOn ℝ ∞ (f p ∘ T) Ω :=
    (hf p).comp hT.contDiffOn (fun _ hz => hz)
  have hgj (j : ℕ) : ContinuousOn (fun q : P × ((ℝ × E) × ℝ) =>
      iteratedFDeriv ℝ j (f q.1 ∘ T) q.2) (univ ×ˢ Ω) :=
    continuousOn_iteratedFDeriv_comp hΩ (hI.prod hU) (fun _ => hT.contDiffOn) hf
      (fun _ _ hz => hz) (continuousOn_iteratedFDeriv_const hΩ hT.contDiffOn) hj j
  exact continuousOn_iteratedFDeriv_intervalIntegral (hI.prod hU) hΩ hg hgj
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_fst)
    (continuousOn_iteratedFDeriv_const (hI.prod hU) contDiffOn_const)
    (continuousOn_iteratedFDeriv_const (hI.prod hU) contDiffOn_fst)
    (fun _ x hx t ht => ⟨hIc.uIcc_subset ha hx.1 ht, hx.2⟩) n

/-- The anchored primitive has the prescribed derivative at every point of an open
interval; the forcing need not be continuous outside that interval. -/
theorem hasDerivAt_primitive_of_continuousOn [CompleteSpace F] {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I)
    {f : ℝ → F} (hf : ContinuousOn f I) :
    HasDerivAt (fun s => ∫ u in a..s, f u) (f t) t := by
  apply integral_hasDerivAt_right
    ((hf.mono (hIc.uIcc_subset ha ht)).intervalIntegrable)
  · exact ContinuousOn.stronglyMeasurableAtFilter hI hf t ht
  · exact hf.continuousAt (hI.mem_nhds ht)

/-- Prescribed derivatives and one anchor determine every value on an interval.
The conclusion is equality on the controlled interval, not outside it. -/
theorem eqOn_primitive_of_hasDerivAt [CompleteSpace F] {I : Set ℝ}
    (hIc : OrdConnected I) {a : ℝ} (ha : a ∈ I) {f g : ℝ → F}
    (hf : ContinuousOn f I) (hg : ∀ t ∈ I, HasDerivAt g (f t) t) :
    EqOn g (fun t => g a + ∫ u in a..t, f u) I := by
  intro t ht
  change g t = g a + ∫ u in a..t, f u
  rw [integral_eq_sub_of_hasDerivAt (fun u hu => hg u (hIc.uIcc_subset ha ht hu))
    ((hf.mono (hIc.uIcc_subset ha ht)).intervalIntegrable)]
  abel

end intervalIntegral
