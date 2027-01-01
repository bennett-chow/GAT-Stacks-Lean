/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinProductJets
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Joint regularity with separate closed time and parameter domains -/

noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual parameter within-jets remain jointly smooth with a closed time
factor and an open spatial factor; parameter endpoints are retained. -/
theorem contDiffOn_parameter_within_jets
    {J : Set ℝ} {U : Set E} {K : Set P}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hK : UniqueDiffOn ℝ K)
    {u : ℝ → E × P → F}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ (U ×ˢ K))) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × P) => iteratedFDerivWithin ℝ k
        (fun y => u q.1 (q.2.1, y)) K q.2.2) (J ×ˢ (U ×ˢ K)) := by
  have ha : ContDiff ℝ ∞ (fun q : (ℝ × E) × P => (q.1.1, (q.1.2, q.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hf : ContDiffOn ℝ ∞ (fun q : (ℝ × E) × P => u q.1.1 (q.1.2, q.2))
      ((J ×ˢ U) ×ˢ K) :=
    hu.comp ha.contDiffOn (fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hh := contDiffOn_iteratedFDerivWithin_right_slice (hJ.prod hU.uniqueDiffOn) hK hf k
  have hb : ContDiff ℝ ∞ (fun q : ℝ × (E × P) => ((q.1, q.2.1), q.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  exact hh.comp hb.contDiffOn (fun q hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩)

/-- Actual spatial slice derivatives stay jointly smooth even when the separate
parameter set has a boundary. -/
theorem contDiffOn_spatial_fderiv_closed_parameter
    {J : Set ℝ} {U : Set E} {K : Set P}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hK : UniqueDiffOn ℝ K)
    {u : ℝ → E × P → F}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ (U ×ˢ K))) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × P) => fderiv ℝ (fun x => u q.1 (x, q.2.2)) q.2.1)
      (J ×ˢ (U ×ˢ K)) := by
  have ha : ContDiff ℝ ∞ (fun q : (ℝ × P) × E => (q.1.1, (q.2, q.1.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hf : ContDiffOn ℝ ∞ (fun q : (ℝ × P) × E => u q.1.1 (q.2, q.1.2))
      ((J ×ˢ K) ×ˢ U) :=
    hu.comp ha.contDiffOn (fun q hq => ⟨hq.1.1, hq.2, hq.1.2⟩)
  have hh := contDiffOn_fderivWithin_right_slice (hJ.prod hK) hU.uniqueDiffOn hf
  have hb : ContDiff ℝ ∞ (fun q : ℝ × (E × P) => ((q.1, q.2.2), q.2.1)) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp contDiff_snd)
  apply (hh.comp hb.contDiffOn (fun q hq => ⟨⟨hq.1, hq.2.2⟩, hq.2.1⟩)).congr
  intro q hq
  exact (fderivWithin_of_mem_nhds (hU.mem_nhds hq.2.1)).symm

/-- The actual time derivative within the original time set remains jointly
smooth with a separate closed parameter domain. -/
theorem contDiffOn_time_derivWithin_closed_parameter
    {J : Set ℝ} {U : Set E} {K : Set P}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hK : UniqueDiffOn ℝ K)
    {u : ℝ → E × P → F}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ (U ×ˢ K))) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × P) => derivWithin (fun s => u s q.2) J q.1)
      (J ×ˢ (U ×ˢ K)) := by
  have hf : ContDiffOn ℝ ∞ (fun q : (E × P) × ℝ => u q.2 q.1)
      ((U ×ˢ K) ×ˢ J) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨hq.2, hq.1⟩)
  have hh := contDiffOn_fderivWithin_right_slice (hU.uniqueDiffOn.prod hK) hJ hf
  have hs : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × P) => fderivWithin ℝ (fun s => u s q.2) J q.1)
      (J ×ˢ (U ×ˢ K)) :=
    hh.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun q hq => ⟨hq.2, hq.1⟩)
  exact hs.clm_apply (contDiffOn_const (c := (1 : ℝ)))
end RicciFlow.Analysis.Calculus
