/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bounded positive-gap parameters and right-hand limits

A positive gap represented in a fixed closed interval gives exactly the usual
right neighborhood filter after adding its fixed base point.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

/-- A bounded positive-gap parameter represents the full right-hand germ at
its fixed base point, not a sequence or a weaker selected approach. -/
theorem map_add_subtype_Icc_nhdsWithin_pos (s : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    map (fun h : Icc (0 : ℝ) h₀ => s + h.val)
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩) = 𝓝[>] s := by
  let l := 𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  have him : Subtype.val '' {h : Icc (0 : ℝ) h₀ | 0 < h.val} = Ioc (0 : ℝ) h₀ := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.property.2⟩
    · intro hr
      exact ⟨⟨r, ⟨hr.1.le, hr.2⟩⟩, hr.1, rfl⟩
  have hm : map (Subtype.val : Icc (0 : ℝ) h₀ → ℝ) l = 𝓝[>] (0 : ℝ) := by
    rw [Topology.IsEmbedding.subtypeVal.map_nhdsWithin_eq, him,
      nhdsWithin_Ioc_eq_nhdsGT hh₀]
  calc
    _ = map (fun r : ℝ => s + r) (map (Subtype.val : Icc (0 : ℝ) h₀ → ℝ) l) :=
      map_map.symm
    _ = 𝓝[>] s := by rw [hm, map_add_left_nhdsGT, add_zero]
