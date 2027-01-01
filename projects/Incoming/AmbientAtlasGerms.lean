/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-! # Holomorphic germs on the projective image

The homogeneous representative may be discontinuous. Only its normalized
coordinates on a fixed patch are used. The overlap germ may be given on
any patch containing the second center.
-/

noncomputable section
open Filter Set Topology
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- Delete the denominator after normalization. -/
def affineRatios (b : β) (v : β → ℂ) (i : {i // i ≠ b}) : ℂ :=
  (v b)⁻¹ * v i

/-- The topology statement with the denominator still present. -/
def RatioPatches (w : Y → β → ℂ) : Prop :=
  ∀ b, IsOpen {y | w y b ≠ 0} ∧
    IsEmbedding (fun t : {y // w y b ≠ 0} => fun i => (w t.val b)⁻¹ * w t.val i)

/-- The analytic structure sheaf of a reduced projective subspace, on germs.
A representative is complex analytic near the center. No pointwise continuous
choice of homogeneous lifts is required. -/
def ProjectiveGerm (w : Y → β → ℂ) (y : Y) (f : Y → ℂ) : Prop :=
  ∃ b, w y b ≠ 0 ∧ ∃ H : ({i // i ≠ b} → ℂ) → ℂ,
    ContDiffAt ℂ ω H (affineRatios b (w y)) ∧
    ∀ᶠ t in 𝓝 y, f t = H (affineRatios b (w t))

private def insertDen (b : β) (z : {i // i ≠ b} → ℂ) (i : β) : ℂ :=
  if h : i = b then 1 else z ⟨i, h⟩

omit [Fintype β] in
private lemma insert_at {v : β → ℂ} {b : β} (hb : v b ≠ 0) (i : β) :
    insertDen b (affineRatios b v) i = (v b)⁻¹ * v i := by
  by_cases h : i = b
  · subst i
    simp [insertDen, hb]
  simp only [insertDen, dite_eq_right h, affineRatios]

private lemma insert_smooth (b i : β) :
    ContDiff ℂ ω (fun z => insertDen b z i) := by
  by_cases h : i = b
  · simp only [insertDen, dite_eq_left h]
    exact contDiff_const
  simp only [insertDen, dite_eq_right h]
  exact contDiff_apply ℂ ℂ _

variable {w : Y → β → ℂ} {y : Y}

omit [Fintype β] [DecidableEq β] in
/-- A property holding near a point can be tested in an ambient neighborhood
using the shortened chart. Only points in that patch are tested. -/
theorem ratio_neighborhood (hw : RatioPatches w) {b : β} (hb : w y b ≠ 0)
    {p : Y → Prop} (hp : ∀ᶠ t in 𝓝 y, p t) :
    ∃ U ∈ 𝓝 (affineRatios b (w y)),
      ∀ t, w t b ≠ 0 → affineRatios b (w t) ∈ U → p t := by
  classical
  let D := {t | w t b ≠ 0}
  let t₀ : D := ⟨y, hb⟩
  let Z := fun t : D => fun i => (w t.val b)⁻¹ * w t.val i
  have h : {t : D | p t.val} ∈ 𝓝 t₀ :=
    (continuous_subtype_val.tendsto t₀).eventually hp
  rw [((hw b).2.isInducing.nhds_eq_comap t₀)] at h
  obtain ⟨V, hv, hV⟩ := mem_comap.mp h
  have hc : Continuous (insertDen b) := by
    apply continuous_pi
    intro i
    by_cases hi : i = b
    · simp only [insertDen, dite_eq_left hi]
      exact continuous_const
    simp only [insertDen, dite_eq_right hi]
    exact continuous_apply _
  have he (t : D) : insertDen b (affineRatios b (w t.val)) = Z t :=
    funext (insert_at t.property)
  refine ⟨insertDen b ⁻¹' V, hc.continuousAt.preimage_mem_nhds ?_, ?_⟩
  · rw [show insertDen b (affineRatios b (w y)) = Z t₀ from he t₀]
    exact hv
  intro t ht hz
  apply @hV ⟨t, ht⟩
  change Z ⟨t, ht⟩ ∈ V
  rw [← he]
  exact hz

omit [Fintype β] [DecidableEq β] in
/-- At every point of the patch, the shortened coordinate map is continuous. -/
theorem ratio_continuousAt (hw : RatioPatches w) {b : β} (hb : w y b ≠ 0) :
    ContinuousAt (fun t => affineRatios b (w t)) y := by
  have h : ContinuousOn (fun t => affineRatios b (w t)) {t | w t b ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i => (continuous_apply i.val).comp (hw b).2.continuous
  exact h.continuousAt ((hw b).1.mem_nhds hb)

/-- Transfer an ambient holomorphic representative between two nonvanishing
denominators. -/
theorem projective_germ_in_patch (hw : RatioPatches w) {b : β} (hb : w y b ≠ 0)
    {f : Y → ℂ} (hf : ProjectiveGerm w y f) :
    ∃ H : ({i // i ≠ b} → ℂ) → ℂ, ContDiffAt ℂ ω H (affineRatios b (w y)) ∧
      ∀ᶠ t in 𝓝 y, f t = H (affineRatios b (w t)) := by
  obtain ⟨a, ha, G, hG, he⟩ := hf
  let R := fun z => affineRatios a (insertDen b z)
  have transform (t : Y) (ht : w t b ≠ 0) : R (affineRatios b (w t)) = affineRatios a (w t) := by
    funext i
    change (insertDen b (affineRatios b (w t)) a)⁻¹ *
      insertDen b (affineRatios b (w t)) i.val = (w t a)⁻¹ * w t i.val
    rw [insert_at ht, insert_at ht, mul_inv_rev, inv_inv]
    rw [mul_assoc, ← mul_assoc (w t b), mul_inv_cancel₀ ht, one_mul]
  have hR : ContDiffAt ℂ ω R (affineRatios b (w y)) := by
    have hn : insertDen b (affineRatios b (w y)) a ≠ 0 := by
      rw [insert_at hb]
      exact mul_ne_zero (inv_ne_zero hb) ha
    exact contDiffAt_pi.mpr fun i =>
      ((insert_smooth b a).contDiffAt.inv hn).mul (insert_smooth b i.val).contDiffAt
  refine ⟨G ∘ R, ContDiffAt.comp _ ?_ hR, ?_⟩
  · rw [transform y hb]
    exact hG
  filter_upwards [he, (hw b).1.eventually_mem hb] with t ht ht'
  rw [Function.comp_apply, transform t ht', ht]

/-- Assemble finitely many scalar germs into one holomorphic map. -/
theorem ambient_lift_pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Z : Y → E) (f : Y → ι → ℂ)
    (h : ∀ i, ∃ H : E → ℂ,
      ContDiffAt ℂ ω H (Z y) ∧ ∀ᶠ t in 𝓝 y, f t i = H (Z t)) :
    ∃ F : E → ι → ℂ, ContDiffAt ℂ ω F (Z y) ∧ ∀ᶠ t in 𝓝 y, f t = F (Z t) := by
  choose H hH he using h
  refine ⟨fun z i => H i z, contDiffAt_pi.mpr hH, ?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  exact funext ht

/-- Local embedding property of a chart into an arbitrary affine space.
All coordinates are holomorphic and every holomorphic germ lifts. -/
def AmbientEmbedding {ι : Type*} [Fintype ι] (w : Y → β → ℂ)
    (y : Y) (C : Y → ι → ℂ) : Prop :=
  (∀ i, ProjectiveGerm w y (fun t => C t i)) ∧
  ∀ f, ProjectiveGerm w y f → ∃ H : (ι → ℂ) → ℂ,
    ContDiffAt ℂ ω H (C y) ∧ ∀ᶠ t in 𝓝 y, f t = H (C t)

/-- The two holomorphic maps are inverse along the embedded space.
Neither map needs an invertible derivative in the ambient directions. -/
theorem embedding_lifts {ι : Type*} [Fintype ι] (hw : RatioPatches w)
    {b : β} (hb : w y b ≠ 0) {C : Y → ι → ℂ} (hc : AmbientEmbedding w y C) :
    let Z := fun t => affineRatios b (w t)
    ∃ (F : ({i // i ≠ b} → ℂ) → ι → ℂ) (G : (ι → ℂ) → {i // i ≠ b} → ℂ),
      ContDiffAt ℂ ω F (Z y) ∧ ContDiffAt ℂ ω G (C y) ∧
      ∀ᶠ t in 𝓝 y, C t = F (Z t) ∧ Z t = G (C t) := by
  intro Z
  obtain ⟨F, hF, he⟩ := ambient_lift_pi (y := y) Z C fun i =>
    projective_germ_in_patch hw hb (hc.1 i)
  have h (i : {i // i ≠ b}) : ProjectiveGerm w y (fun t => Z t i) :=
    ⟨b, hb, fun z => z i, contDiffAt_apply ℂ ℂ i _, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨G, hG, hd⟩ := ambient_lift_pi (y := y) C Z fun i => hc.2 _ (h i)
  exact ⟨F, G, hF, hG, he.and hd⟩

end MMPCheck.Projective
end
