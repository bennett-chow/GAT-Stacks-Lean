/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ProjectiveLineCharts
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Original affine charts and the punctured complex projective line -/

public section
noncomputable section

open Set Topology TauCeti.ComplexProjectiveSpace

namespace Smoothability.Kummer

private theorem isOpenEmbedding_projectiveLineAffine (k : Fin 2) :
    IsOpenEmbedding (fun t : ℂ => affineParam k (fun _ : Fin 1 => t)) := by
  have h := ((affineChart k).symm.isOpenEmbedding (affineChart_target k)).comp
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenEmbedding
  convert h using 1
  ext t
  exact (affineChart_symm_apply k (fun _ => t)).symm

/-- The first original affine parametrization is an open embedding. -/
theorem isOpenEmbedding_projectiveLineLeft : IsOpenEmbedding projectiveLineLeft :=
  isOpenEmbedding_projectiveLineAffine 0

/-- The second original affine parametrization is an open embedding. -/
theorem isOpenEmbedding_projectiveLineRight : IsOpenEmbedding projectiveLineRight :=
  isOpenEmbedding_projectiveLineAffine 1

/-- The first affine chart is exactly the complement of the right-chart origin. -/
theorem range_projectiveLineLeft :
    range projectiveLineLeft = ({projectiveLineRight 0}ᶜ : Set ProjectiveLine) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩ h
    obtain ⟨ht, hi⟩ := (projectiveLineLeft_eq_right_iff t 0).mp h
    exact ht (inv_eq_zero.mp hi.symm)
  · intro hp
    have hc : p ∈ range projectiveLineLeft ∪ range projectiveLineRight := by
      rw [projectiveLine_range_cover]
      trivial
    rcases hc with h | ⟨t, rfl⟩
    · exact h
    · have ht : t ≠ 0 := fun h => hp (congrArg projectiveLineRight h)
      exact ⟨t⁻¹, (projectiveLineLeft_eq_right_iff _ _).mpr ⟨inv_ne_zero ht, (inv_inv t).symm⟩⟩

/-- The second affine chart is exactly the complement of the left-chart origin. -/
theorem range_projectiveLineRight :
    range projectiveLineRight = ({projectiveLineLeft 0}ᶜ : Set ProjectiveLine) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩ h
    exact (projectiveLineLeft_eq_right_iff 0 t).mp h.symm |>.1 rfl
  · intro hp
    have hc : p ∈ range projectiveLineLeft ∪ range projectiveLineRight := by
      rw [projectiveLine_range_cover]
      trivial
    rcases hc with ⟨t, rfl⟩ | h
    · have ht : t ≠ 0 := fun h => hp (congrArg projectiveLineLeft h)
      exact ⟨t⁻¹, ((projectiveLineLeft_eq_right_iff _ _).mpr ⟨ht, rfl⟩).symm⟩
    · exact h

/-- The original left chart identifies the punctured projective line with the complex plane. -/
@[expose] def projectiveLinePunctureHomeomorph :
    ℂ ≃ₜ ({projectiveLineRight 0}ᶜ : Set ProjectiveLine) :=
  isOpenEmbedding_projectiveLineLeft.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_projectiveLineLeft)

/-- This punctured-plane identification has the original affine parametrization as its map. -/
@[simp]
theorem projectiveLinePunctureHomeomorph_apply (t : ℂ) :
    (projectiveLinePunctureHomeomorph t : ProjectiveLine) = projectiveLineLeft t := rfl

instance projectiveLinePuncture_contractible :
    ContractibleSpace ({projectiveLineRight 0}ᶜ : Set ProjectiveLine) :=
  projectiveLinePunctureHomeomorph.symm.contractibleSpace

end Smoothability.Kummer
