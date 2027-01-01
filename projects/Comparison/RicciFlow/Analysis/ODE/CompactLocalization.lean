/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity

/-! Smooth compact localization in an open finite-dimensional ODE domain. -/

noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace ParametricODE

variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace P]

/-- An actual smooth compact cutoff is one on a neighborhood of the prescribed compact set. -/
theorem exists_smooth_compact_cutoff [FiniteDimensional ℝ X]
    {K D : Set X} (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK hD hKD
  obtain ⟨χ, hχ, hzero, hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, X)) (n := ⊤)
      hK.isClosed hKL
  have hsupport : tsupport (fun x => χ x) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hxl
    exact hx (hzero x hxl)
  exact ⟨χ, χ.contMDiff.contDiff, hL.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hLD, hχ, hrange⟩

/-- Multiplying by a fixed supported cutoff extends a locally smooth field to a globally
smooth field. No arbitrary extension of the original field is assumed smooth. -/
theorem contDiff_cutoff_smul {D : Set X} (hD : IsOpen D) {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχD : tsupport χ ⊆ D) {f : X → Y}
    (hf : ContDiffOn ℝ ∞ f D) : ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hD.mem_nhds (hχD hx)))
  · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]

private theorem continuousOn_jets_smul {D : Set X} {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {f : P → X → Y}
    (hf : ∀ p x, x ∈ D → ContDiffAt ℝ ∞ (f p) x)
    (hj : ∀ j, ContinuousOn (fun q : P × X => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ D)) (n : ℕ) :
    ContinuousOn (fun q : P × X =>
      iteratedFDeriv ℝ n (fun x => χ x • f q.1 x) q.2) (univ ×ˢ D) := by
  let S : Set (P × X) := univ ×ˢ D
  have hpair (j : ℕ) : Continuous (fun q : S =>
      ftaylorSeries ℝ (fun x => (χ x, f q.val.1 x)) q.val.2 j) := by
    have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => X) ℝ Y).continuous.comp
      (((hχ.continuous_iteratedFDeriv (by simp)).comp
        (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp (hj j)))
    apply hc.congr
    intro q
    exact (iteratedFDeriv_prodMk hχ.contDiffAt
      (hf q.val.1 q.val.2 q.property.2) (by simp)).symm
  have hv : Continuous (fun q : S => (χ q.val.2, f q.val.1 q.val.2)) := by
    simpa only [ftaylorSeries, iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → X)).comp (hpair 0)
  have hm : ContDiff ℝ ∞ (fun z : ℝ × Y => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  have hout (j : ℕ) : Continuous (fun q : S =>
      ftaylorSeries ℝ (fun z : ℝ × Y => z.1 • z.2)
        (χ q.val.2, f q.val.1 q.val.2) j) :=
    (hm.continuous_iteratedFDeriv (by simp)).comp hv
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FormalMultilinearSeries.continuous_taylorComp _ _ hpair hout n).congr
  intro q
  exact (iteratedFDeriv_comp hm.contDiffAt
    (hχ.contDiffAt.prodMk (hf q.val.1 q.val.2 q.property.2)) (by simp)).symm

/-- Every actual jet of a compactly localized family is jointly continuous globally. -/
theorem continuous_iteratedFDeriv_cutoff_smul {D : Set X} (hD : IsOpen D)
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχD : tsupport χ ⊆ D) {f : P → X → Y}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) D)
    (hj : ∀ j, ContinuousOn (fun q : P × X => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ D)) (n : ℕ) :
    Continuous (fun q : P × X =>
      iteratedFDeriv ℝ n (fun x => χ x • f q.1 x) q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.2 ∈ tsupport χ
  · exact (continuousOn_jets_smul hχ
      (fun p x hx => (hf p).contDiffAt (hD.mem_nhds hx)) hj n).continuousAt
        ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hχD hq⟩)
  · have hzero : ∀ x ∉ tsupport χ, ∀ p,
        iteratedFDeriv ℝ n (fun y => χ y • f p y) x = 0 := by
      intro x hx p
      have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have heq : (fun y => χ y • f p y) =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
        filter_upwards [hz] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
        (heq.iteratedFDeriv ℝ n).eq_of_nhds
    apply (continuousAt_const (y := (0 : X[×n]→L[ℝ]Y))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with r hr
    exact hzero r.2 hr r.1

/-- A local smooth family admits one compactly supported smooth localization agreeing on
one fixed open neighborhood of the prescribed compact set, in every parameter. -/
theorem exists_localized_family [FiniteDimensional ℝ X]
    {D K : Set X} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {f : P → X → Y} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) D)
    (hj : ∀ j, ContinuousOn (fun q : P × X => iteratedFDeriv ℝ j (f q.1) q.2)
      (univ ×ˢ D)) :
    ∃ g : P → X → Y, ∃ O C : Set X,
      IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧ IsCompact C ∧ C ⊆ D ∧
      (∀ p, EqOn (g p) (f p) O) ∧
      (∀ p, ContDiff ℝ ∞ (g p)) ∧ (∀ p, tsupport (g p) ⊆ C) ∧
      (∀ j, Continuous (fun q : P × X => iteratedFDeriv ℝ j (g q.1) q.2)) := by
  obtain ⟨χ, hχ, hc, hs, hone, _⟩ := exists_smooth_compact_cutoff hK hD hKD
  obtain ⟨V, hV, hKV, hVone⟩ := eventually_nhdsSet_iff_exists.mp hone
  refine ⟨fun p x => χ x • f p x, V ∩ D, tsupport χ, hV.inter hD,
    subset_inter hKV hKD, inter_subset_right, hc, hs, ?_, ?_, ?_, ?_⟩
  · intro p x hx
    simp [hVone x hx.1]
  · exact fun p => contDiff_cutoff_smul hD hχ hs (hf p)
  · exact fun p => tsupport_smul_subset_left χ (f p)
  · exact fun j => continuous_iteratedFDeriv_cutoff_smul hD hχ hs hf hj j

end ParametricODE
