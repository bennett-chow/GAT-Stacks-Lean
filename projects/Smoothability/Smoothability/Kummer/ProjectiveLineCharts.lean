/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Charts

/-! # The two affine parametrizations of the actual complex projective line -/

public section
noncomputable section

open Set Topology TauCeti.ComplexProjectiveSpace

namespace Smoothability.Kummer

/-- The complex projective line with its unit-sphere orbit topology. -/
abbrev ProjectiveLine := TauCeti.ComplexProjectiveSpace 1

/-- The affine parametrization `[1:t]`. -/
@[expose] def projectiveLineLeft : C(ℂ, ProjectiveLine) :=
  ⟨fun t => affineParam 0 (fun _ => t), by fun_prop⟩

/-- The affine parametrization `[t:1]`. -/
@[expose] def projectiveLineRight : C(ℂ, ProjectiveLine) :=
  ⟨fun t => affineParam 1 (fun _ => t), by fun_prop⟩

@[simp]
theorem ratio_projectiveLineLeft (t : ℂ) : ratio 0 1 (projectiveLineLeft t) = t := by
  simp [projectiveLineLeft, Fin.insertNth, Fin.succAboveCases]

@[simp]
theorem ratio_projectiveLineRight (t : ℂ) : ratio 1 0 (projectiveLineRight t) = t := by
  simp [projectiveLineRight, Fin.insertNth, Fin.succAboveCases]

theorem projectiveLineLeft_injective : Function.Injective projectiveLineLeft := by
  intro t u h
  simpa only [ratio_projectiveLineLeft] using congrArg (ratio 0 1) h

theorem projectiveLineRight_injective : Function.Injective projectiveLineRight := by
  intro t u h
  simpa only [ratio_projectiveLineRight] using congrArg (ratio 1 0) h

theorem projectiveLineLeft_eq_right_iff (t u : ℂ) :
    projectiveLineLeft t = projectiveLineRight u ↔ t ≠ 0 ∧ u = t⁻¹ := by
  constructor
  · intro h
    have hn := congrArg (ratio 1 1) h
    have hi := congrArg (ratio 1 0) h
    have ht : t ≠ 0 := by
      intro ht
      simp [projectiveLineLeft, projectiveLineRight, ht,
        Fin.insertNth, Fin.succAboveCases] at hn
    exact ⟨ht, by simpa [projectiveLineLeft, projectiveLineRight,
      Fin.insertNth, Fin.succAboveCases] using hi.symm⟩
  · rintro ⟨ht, rfl⟩
    have hp : projectiveLineLeft t ∈ affineOpen 1 := by
      simpa [projectiveLineLeft, Fin.insertNth, Fin.succAboveCases] using ht
    have h := affineParam_ratio 1 hp
    refine h.symm.trans ?_
    change affineParam 1 _ = affineParam 1 _
    congr 1
    funext j
    fin_cases j
    simp [projectiveLineLeft, Fin.insertNth, Fin.succAboveCases]

theorem projectiveLine_range_cover :
    range projectiveLineLeft ∪ range projectiveLineRight = univ := by
  apply univ_subset_iff.mp
  intro p _
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p
  fin_cases k
  · left
    refine ⟨ratio 0 1 p, ?_⟩
    have h := affineParam_ratio 0 hk
    refine Eq.trans ?_ h
    change affineParam 0 _ = affineParam 0 _
    congr 1
    funext j
    fin_cases j
    rfl
  · right
    refine ⟨ratio 1 0 p, ?_⟩
    have h := affineParam_ratio 1 hk
    refine Eq.trans ?_ h
    change affineParam 1 _ = affineParam 1 _
    congr 1
    funext j
    fin_cases j
    rfl

end Smoothability.Kummer
