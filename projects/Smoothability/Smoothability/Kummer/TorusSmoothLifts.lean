/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusQuotient
public import Smoothability.Kummer.TorusTranslations
public import Smoothability.Topology.OpenSubsetLocalDiffeomorph

/-! # Local smooth lifting and descent for the original regular torus quotient -/

public section
noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

@[expose] def freeTorusOpen : Opens Torus :=
  ⟨TauCeti.freeLocus ℤˣ Torus, TauCeti.isOpen_freeLocus ℤˣ Torus⟩

theorem isLocalDiffeomorph_freeTorusVal :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (Subtype.val : FreeTorus → Torus) :=
  isLocalDiffeomorph_subtypeVal freeTorusOpen

theorem mem_freeTorus_of_quotient_eq (x : Torus) (q : FreeTorusQuotient)
    (h : torusQuotientMk x = freeTorusQuotientInclusion q) :
    x ∈ TauCeti.freeLocus ℤˣ Torus := by
  apply (mem_freeTorus_iff x).mpr
  intro hx
  obtain ⟨i, hi⟩ := exists_torusFixedPoint x hx
  exact freeTorusQuotientInclusion_not_singular q
    ⟨i, (congrArg torusQuotientMk hi).trans h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A local smooth torus lift proves smoothness of the actual regular orbit map. -/
theorem contMDiffAt_freeQuotient_of_torusLift {f : M → FreeTorusQuotient}
    {g : M → Torus} {x : M} (hg : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, torusQuotientMk (g y) = freeTorusQuotientInclusion (f y)) :
    ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ f x := by
  let t : FreeTorus := ⟨g x, mem_freeTorus_of_quotient_eq (g x) (f x) he.self_of_nhds⟩
  let hval := isLocalDiffeomorph_freeTorusVal t
  have hl := hval.contMDiffAt_localInverse.comp x hg
  have hq := isLocalDiffeomorph_freeTorusQuotientMk.contMDiff.contMDiffAt.comp x hl
  apply hq.congr_of_eventuallyEq
  have hright := hval.localInverse_eventuallyEq_right.comp_tendsto hg.continuousAt
  filter_upwards [he, hright] with y hy hyr
  apply freeTorusQuotientInclusion_injective
  simp only [Function.comp_apply]
  rw [freeTorusQuotientInclusion_mk]
  exact hy.symm.trans (congrArg torusQuotientMk hyr.symm)

/-- A smooth map to the regular quotient locally lifts to the original vector
space through any prescribed lift above a half-period center. -/
theorem exists_smooth_quotient_vector_lift {f : M → FreeTorusQuotient} {x : M}
    (hf : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ f x) (i : TorusFixedIndex) (z : ℂ × ℂ)
    (hz : torusQuotientMk (torusFixedPoint i + torusProjection z) =
      freeTorusQuotientInclusion (f x)) :
    ∃ g : M → ℂ × ℂ, ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ g x ∧ g x = z ∧
      ∀ᶠ y in 𝓝 x, torusQuotientMk (torusFixedPoint i + torusProjection (g y)) =
        freeTorusQuotientInclusion (f y) := by
  let a := torusFixedPoint i
  let t : FreeTorus := ⟨a + torusProjection z,
    mem_freeTorus_of_quotient_eq _ _ hz⟩
  have hqt : Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus) t = f x := by
    apply freeTorusQuotientInclusion_injective
    exact hz
  let hq := isLocalDiffeomorph_freeTorusQuotientMk t
  let hπ := isLocalDiffeomorph_torusProjection z
  let v : M → FreeTorus := hq.localInverse ∘ f
  have hv : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ v x :=
    (hqt ▸ hq.contMDiffAt_localInverse).comp x hf
  have hvx : v x = t := by
    change hq.localInverse (f x) = t
    rw [← hqt]
    exact hq.localInverse_left_inv hq.localInverse_mem_target
  let w : M → Torus := fun y => -a + (v y).1
  have hw : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ w x :=
    (contMDiff_torus_addLeft (-a)).contMDiffAt.comp x
      (isLocalDiffeomorph_freeTorusVal.contMDiff.contMDiffAt.comp x hv)
  have hwx : w x = torusProjection z := by simp [w, hvx, t]
  let g : M → ℂ × ℂ := hπ.localInverse ∘ w
  have hg : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ g x :=
    (hwx ▸ hπ.contMDiffAt_localInverse).comp x hw
  refine ⟨g, hg, ?_, ?_⟩
  · change hπ.localInverse (w x) = z
    rw [hwx]
    exact hπ.localInverse_left_inv hπ.localInverse_mem_target
  · have hπr := hπ.localInverse_eventuallyEq_right.comp_tendsto
      (show Tendsto w (𝓝 x) (𝓝 (torusProjection z)) from hwx ▸ hw.continuousAt)
    have hqr := hq.localInverse_eventuallyEq_right.comp_tendsto
      (show Tendsto f (𝓝 x) (𝓝 (Quotient.mk _ t)) from hqt.symm ▸ hf.continuousAt)
    filter_upwards [hπr, hqr] with y hyπ hyq
    have hvec : torusProjection (g y) = w y := hyπ
    rw [hvec]
    have hwval : a + w y = (v y).1 := by simp [w]
    change torusQuotientMk (a + w y) = _
    rw [hwval]
    exact (freeTorusQuotientInclusion_mk (v y)).symm.trans
      (congrArg freeTorusQuotientInclusion hyq)

end Smoothability.Kummer
