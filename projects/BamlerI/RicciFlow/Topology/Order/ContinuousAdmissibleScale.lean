/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic.Linarith

/-! # Continuous choices of admissible scales

Pointwise feasible scales admit a jointly continuous choice when admissibility
is preserved by decreasing the positive scale, increasing the positive error,
and decreasing the real bound parameter. No continuity of the admissibility
predicate or of an initially chosen scale is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set

/-- Pointwise admissible scales have a continuous choice strictly between zero
and one. The order assumptions are required only on the natural positive-error,
positive-scale domain. The real bound parameter is unrestricted. -/
theorem exists_continuous_admissible_scale (P : ℝ → ℝ → ℝ → Prop)
    (hfeasible : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ,
      ∃ d : ℝ, d ∈ Ioc 0 1 ∧ P ε Y d)
    (hscale : ∀ {ε Y d d' : ℝ}, 0 < ε → d ∈ Ioc 0 1 →
      0 < d' → d' ≤ d → P ε Y d → P ε Y d')
    (herror : ∀ {ε ε' Y d : ℝ}, 0 < ε → ε ≤ ε' →
      d ∈ Ioc 0 1 → P ε Y d → P ε' Y d)
    (hbound : ∀ {ε Y Y' d : ℝ}, 0 < ε → Y' ≤ Y →
      d ∈ Ioc 0 1 → P ε Y d → P ε Y' d) :
    ∃ δ : C((Ioi (0 : ℝ)) × ℝ, ℝ),
      ∀ p, δ p ∈ Ioo 0 1 ∧ P p.1 p.2 (δ p) := by
  let F : (Ioi (0 : ℝ)) × ℝ → Set ℝ := fun p =>
    {d | d ∈ Ioo 0 1 ∧ ∃ ε₀ Y₀ : ℝ,
      0 < ε₀ ∧ ε₀ < (p.1 : ℝ) ∧ p.2 < Y₀ ∧ P ε₀ Y₀ d}
  have hnonempty (p : (Ioi (0 : ℝ)) × ℝ) : (F p).Nonempty := by
    obtain ⟨d, hd, hP⟩ := hfeasible ((p.1 : ℝ) / 2)
      (half_pos p.1.property) (p.2 + 1)
    refine ⟨d / 2, ⟨half_pos hd.1, ?_⟩,
      (p.1 : ℝ) / 2, p.2 + 1, half_pos p.1.property, ?_, ?_, ?_⟩
    · linarith [hd.2]
    · exact half_lt_self p.1.property
    · linarith
    · exact hscale (half_pos p.1.property) hd (half_pos hd.1)
        (by linarith [hd.1]) hP
  have hdown (p : (Ioi (0 : ℝ)) × ℝ) {d d' : ℝ}
      (hd : d ∈ F p) (hd' : 0 < d') (hle : d' ≤ d) : d' ∈ F p := by
    rcases hd with ⟨hd, ε₀, Y₀, hε₀, hε, hY, hP⟩
    exact ⟨⟨hd', hle.trans_lt hd.2⟩, ε₀, Y₀, hε₀, hε, hY,
      hscale hε₀ ⟨hd.1, hd.2.le⟩ hd' hle hP⟩
  have hconvex (p : (Ioi (0 : ℝ)) × ℝ) : Convex ℝ (F p) := by
    apply Set.OrdConnected.convex
    refine ⟨?_⟩
    intro d hd e he z hz
    exact hdown p he (hd.1.1.trans_le hz.1) hz.2
  have hopen : HasOpenLowerSections F := by
    apply hasOpenLowerSections_iff_isOpen.mpr
    intro d
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    rcases hp with ⟨hd, ε₀, Y₀, hε₀, hε, hY, hP⟩
    have hU : IsOpen {q : (Ioi (0 : ℝ)) × ℝ |
        ε₀ < (q.1 : ℝ) ∧ q.2 < Y₀} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_snd continuous_const)
    apply Filter.mem_of_superset (hU.mem_nhds ⟨hε, hY⟩)
    intro q hq
    exact ⟨hd, ε₀, Y₀, hε₀, hq.1, hq.2, hP⟩
  obtain ⟨δ, hδ, hmem⟩ := hopen.exists_continuous_selection hnonempty hconvex
  refine ⟨⟨δ, hδ⟩, ?_⟩
  intro p
  rcases hmem p with ⟨hd, ε₀, Y₀, hε₀, hε, hY, hP⟩
  exact ⟨hd, herror hε₀ hε.le ⟨hd.1, hd.2.le⟩
    (hbound hε₀ hY.le ⟨hd.1, hd.2.le⟩ hP)⟩
