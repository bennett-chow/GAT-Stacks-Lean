/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of smooth Bott–Chern representatives.
-/
import IncomingAffineGauge

/-! # Linear combinations of smooth ambient germs

Normalized coordinates give a local embedding for the zero function.
Two other functions may be given in different local embeddings. Lift
the coordinates of one into the other before adding their representatives.
-/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {w : Y → Fin (n + 1) → ℂ}

/-- Use the affine coordinates of a patch containing the point, indexed
by a finite ordinal even when the patch has dimension zero. -/
theorem ambient_zero (hw : RatioPatches w) (hn : ∀ y, ∃ i, w y i ≠ 0) (y : Y) :
    AmbientSmoothGerm w y (fun _ => 0) := by
  obtain ⟨b, hb⟩ := hn y
  let e := Fintype.equivFin {i : Fin (n + 1) // i ≠ b}
  let C := fun t j => affineRatios b (w t) (e.symm j)
  let D := fun (z : Fin (Fintype.card {i : Fin (n + 1) // i ≠ b}) → ℂ)
    (i : {i : Fin (n + 1) // i ≠ b}) => z (e i)
  have hd : ContDiff ℂ ω D := contDiff_pi.mpr fun i => contDiff_apply ℂ ℂ (e i)
  have he (t : Y) : D (C t) = affineRatios b (w t) := by
    funext i
    simp [D, C]
  refine ⟨_, C, fun _ => 0, ⟨?_, ?_⟩, Eventually.of_forall fun _ => contDiffAt_const,
    Eventually.of_forall fun _ => rfl⟩
  · intro j
    exact ⟨b, hb, fun z => z (e.symm j), contDiffAt_apply ℂ ℂ (e.symm j) _,
      Eventually.of_forall fun _ => rfl⟩
  intro f hf
  obtain ⟨H, hH, hr⟩ := projective_germ_in_patch hw hb hf
  refine ⟨H ∘ D, ContDiffAt.comp _ ?_ hd.contDiffAt, ?_⟩
  · rw [he]
    exact hH
  filter_upwards [hr] with t ht
  rw [Function.comp_apply, he, ht]

/-- Sum two germs by lifting the coordinates of the second embedding
holomorphically into the first. -/
theorem ambient_add {y : Y} {p q : Y → ℝ}
    (hp : AmbientSmoothGerm w y p) (hq : AmbientSmoothGerm w y q) :
    AmbientSmoothGerm w y (fun z => p z + q z) := by
  obtain ⟨m, C, P, hc, hs, he⟩ := hp
  obtain ⟨k, D, Q, hd, ht, hf⟩ := hq
  obtain ⟨F, hF, hr⟩ := ambient_lift_pi (y := y) C D fun i => hc.2 _ (hd.1 i)
  rw [hr.self_of_nhds] at ht
  refine ⟨m, C, fun z => P z + Q (F z), hc, ?_, ?_⟩
  · filter_upwards [hs, hF.eventually (by simp), hF.continuousAt.eventually ht] with z hz ha hQ
    exact hz.add (hQ.comp z ((ha.of_le le_top).restrict_scalars ℝ))
  filter_upwards [he, hf, hr] with t h₁ h₂ h₃
  rw [← h₃, h₁, h₂]

/-- Multiply the ambient representative by a real constant. -/
theorem ambient_smul (c : ℝ) {y : Y} {p : Y → ℝ} (hp : AmbientSmoothGerm w y p) :
    AmbientSmoothGerm w y (fun z => c * p z) := by
  obtain ⟨m, C, P, hc, hs, he⟩ := hp
  refine ⟨m, C, fun z => c * P z, hc, ?_, ?_⟩
  · filter_upwards [hs] with z hz
    exact contDiffAt_const.mul hz
  filter_upwards [he] with t ht
  rw [ht]

end MMPCheck.Projective

end
