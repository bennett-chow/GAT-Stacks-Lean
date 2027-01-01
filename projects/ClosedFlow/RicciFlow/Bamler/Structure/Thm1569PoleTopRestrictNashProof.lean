/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceSplit
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring

/-! # Restriction invariance of the pole Nash entropy (child of Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the definition of `𝒩_x(τ)` (l.607–613,
l.4531–4539): it only involves `ν_{x;t(x)-τ}` and the heat kernel `K(x;·)` on the regular slice
`ℛ_{t(x)-τ}`.

`thm1569PoleTopRestrictNash` proves `Thm1569PoleTopRestrictNashStatement`
(`Thm1569PoleNashConvergenceSplit.lean`) from the proved open-restriction invariance
`limitPointedNashRestrict` (`Thm1560WorldlineWiring.lean`): the window `(a, 0]` is relatively
open in `R.times = (-∞, 0]`, order-connected and left-accumulating at each of its times.
-/

set_option autoImplicit false
noncomputable section
open Set
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
universe u
namespace RicciFlow.Bamler.Structure

/-- **Restriction invariance of `𝒩_x(τ)` to the closed-top window `(a, 0]`** (the child
`Thm1569PoleTopRestrictNashStatement` of `thm1569PoleNashConvergence_of_children`, proved).
The restricted pair's flow is the restriction of `R.flow` to `((-∞, 0] ∩ (a, 0]) ∩ R.times`,
which is relatively open in `R.times = (-∞, 0]`; `limitPointedNashRestrict` applies. -/
theorem thm1569PoleTopRestrictNash : Thm1569PoleTopRestrictNashStatement.{u} := by
  intro n R hR a _ha x hx τ hτ hax
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioc).inter hI
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} := by
      ext t
      refine ⟨fun h => h.1.2.1, fun h => ?_⟩
      have h0 : (t : ℝ) ≤ 0 := mem_Iic.1 (hR.subset t.2)
      exact ⟨⟨h0, h, h0⟩, t.2⟩
    rw [he]
    exact isOpen_lt continuous_const continuous_subtype_val
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) ≤ 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have hx0 : (x.time : ℝ) ≤ 0 := hx.1.1
  have hs : (x.time : ℝ) - τ ∈ (Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times :=
    ⟨⟨mem_Iic.2 (by linarith), hax, show (x.time : ℝ) - τ ≤ 0 by linarith⟩,
      hmem _ (by linarith)⟩
  exact limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft n
    ⟨⟨x.time, hx⟩, x.point⟩ τ hs

end RicciFlow.Bamler.Structure
