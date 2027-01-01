/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted gluing. The two private normalization lemmas are from Peng Lu's
NativeDiscMarkingPointlines in the incoming #2176 handoff.
-/
import ClosedCharts
import LinearTests

/-! # Global projective embedding from closed normalized chart embeddings

The only ideals used in the application are the underlying ideals of the given
homogeneous primes. The gluing works without additional hypotheses on them.
-/

noncomputable section

open TopologicalSpace Topology MvPolynomial

namespace MMPCheck.Projective

variable {n : ℕ}
local notation "Vec" => (Fin (n + 1) → ℂ)
local notation "Lin" => Projectivization ℂ Vec

private lemma normalize_cont (b : Fin (n + 1)) :
    let U := {p : Lin | p.rep b ≠ 0}
    IsOpen U ∧ ContinuousOn (fun p : Lin => (p.rep b)⁻¹ • p.rep) U := by
  intro U
  let f := (Projectivization.mk' ℂ : {x : Vec // x ≠ 0} → Lin)
  have hq : Topology.IsQuotientMap f := DifferentialGeometry.ProjectiveSpace.isQuotientMap_mk' ℂ _
  have hb : f ⁻¹' U = {x | x.val b ≠ 0} := by
    ext x
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x.val x.property
    change (Projectivization.mk ℂ x.val x.property).rep b ≠ 0 ↔ x.val b ≠ 0
    rw [← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul]
    simp [c.ne_zero]
  have hf : Continuous (fun x : {x : Vec // x ≠ 0} => x.val b) :=
    (continuous_apply b).comp continuous_subtype_val
  have ho : IsOpen U := by
    rw [← hq.isOpen_preimage, hb]
    exact isOpen_ne_fun hf continuous_const
  refine ⟨ho, (hq.continuousOn_isOpen_iff ho).mpr ?_⟩
  rw [hb]
  have hn : ContinuousOn (fun x : {x : Vec // x ≠ 0} => (x.val b)⁻¹ • x.val)
      {x | x.val b ≠ 0} :=
    (hf.continuousOn.inv₀ fun _ hx => hx).smul continuous_subtype_val.continuousOn
  apply hn.congr
  intro x _
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x.val x.property
  change ((Projectivization.mk ℂ x.val x.property).rep b)⁻¹ •
    (Projectivization.mk ℂ x.val x.property).rep = _
  rw [← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]

private lemma normalized_embedding {Y : Type*} [TopologicalSpace Y] (e : Y → Lin)
    (he : Topology.IsEmbedding e) (b : Fin (n + 1)) (hb : ∀ x, (e x).rep b ≠ 0) :
    Topology.IsEmbedding (fun x => ((e x).rep b)⁻¹ • (e x).rep) := by
  let g := fun x => ((e x).rep b)⁻¹ • (e x).rep
  have hg : Continuous g :=
    (normalize_cont b).2.comp_continuous he.continuous hb
  have hz (x : Y) : g x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (hb x)) (e x).rep_nonzero
  let h := fun x => (⟨g x, hz x⟩ : {v : Vec // v ≠ 0})
  let f := (Projectivization.mk' ℂ : {x : Vec // x ≠ 0} → Lin)
  have hfe : f ∘ h = e := by
    funext x
    change Projectivization.mk ℂ (g x) (hz x) = e x
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (e x).rep_nonzero).mpr
      ⟨((e x).rep b)⁻¹, rfl⟩).trans (e x).mk_rep
  have hh : Topology.IsEmbedding h := by
    apply Topology.IsEmbedding.of_comp (hg.subtype_mk hz)
      (DifferentialGeometry.ProjectiveSpace.continuous_mk' ℂ Vec)
    exact hfe.symm ▸ he
  exact Topology.IsEmbedding.subtypeVal.comp hh

private def ambientOpen (b : Fin (n + 1)) : Opens Lin :=
  ⟨{p | p.rep b ≠ 0}, (normalize_cont b).1⟩

private def ambientCoordinate (b : Fin (n + 1)) (p : ambientOpen b) : Vec :=
  (p.val.rep b)⁻¹ • p.val.rep

private lemma ambient_cover (n : ℕ) :
    IsOpenCover (fun b : Fin (n + 1) => ambientOpen b) := by
  apply IsOpenCover.mk
  refine top_unique ?_
  intro p _
  apply Opens.mem_iSup.mpr
  by_contra h
  apply p.rep_nonzero
  funext b
  exact not_ne_iff.mp fun hb => h ⟨b, hb⟩

private lemma ambient_embedding (b : Fin (n + 1)) :
    IsEmbedding (ambientCoordinate b) :=
  normalized_embedding (fun p : ambientOpen b => p.val)
    IsEmbedding.subtypeVal b (fun p => p.property)

variable {Y : Type*} [TopologicalSpace Y]

private lemma transfer_closed (e : Y → Lin) (b : Fin (n + 1)) (D : Set Y)
    (hd : D = e ⁻¹' (ambientOpen b : Set Lin))
    (w : D → Vec) (hw : IsClosedEmbedding w)
    (he : ∀ y : D, ((e y.val).rep b)⁻¹ • (e y.val).rep = w y) :
    IsClosedEmbedding (ambientCoordinate b ∘ (ambientOpen b).1.restrictPreimage e) := by
  subst D
  have h : ambientCoordinate b ∘ (ambientOpen b).1.restrictPreimage e = w :=
    funext he
  rw [h]
  exact hw

/-- The degree-one test determines all normalized coordinates on all charts.
Consequently the embedded line is independent of the choice of denominator. -/
theorem glue_projective_lines (P : Y → Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (cover : ∀ y, ∃ b, X b ∉ P y)
    (charts : ∀ b : Fin (n + 1), IsOpen {y | X b ∉ P y} ∧
      ∃ w : {y // X b ∉ P y} → Vec, IsClosedEmbedding w ∧
        ∀ y, w y b = 1 ∧ ∀ i, X i - C (w y i) * X b ∈ P y.val) :
    ∃ e : Y → Lin, IsClosedEmbedding e ∧
      ∀ (y : Y) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
        (g ∈ P y ↔ eval (e y).rep g = 0) := by
  classical
  let D := fun b : Fin (n + 1) => {y | X b ∉ P y}
  choose w hw ht using fun b => (charts b).2
  choose d hd using cover
  let v := fun y : Y => w (d y) ⟨y, hd y⟩
  have hv (y : Y) : v y ≠ 0 := by
    have hone : v y (d y) = 1 := (ht (d y) ⟨y, hd y⟩).1
    intro h
    rw [h, Pi.zero_apply] at hone
    exact zero_ne_one hone
  let e := fun y => Projectivization.mk ℂ (v y) (hv y)
  have test (y : Y) (g : MvPolynomial (Fin (n + 1)) ℂ) (hg : g.IsHomogeneous 1) :
      g ∈ P y ↔ eval (e y).rep g = 0 :=
    representative_test (P y) (d y) (hd y) (v y) (hv y)
      (ht (d y) ⟨y, hd y⟩).2 g hg
  have hne (b : Fin (n + 1)) (y : Y) : X b ∉ P y ↔ (e y).rep b ≠ 0 :=
    not_congr ((test y _ (isHomogeneous_X ℂ b)).trans (by rw [eval_X]))
  have hpre (b : Fin (n + 1)) : D b = e ⁻¹' (ambientOpen b : Set Lin) :=
    Set.ext (hne b)
  refine ⟨e, ?_, test⟩
  apply closed_embedding_of_charts e ambientOpen (ambient_cover n) ambientCoordinate
    ambient_embedding
  · intro b
    rw [← hpre b]
    exact (charts b).1
  intro b
  apply transfer_closed e b (D b) (hpre b) (w b) (hw b)
  intro y
  funext i
  have he := (test y.val (X i - C (w b y i) * X b)
    ((isHomogeneous_X ℂ i).sub ((isHomogeneous_X ℂ b).C_mul (w b y i)))).mp ((ht b y).2 i)
  rw [map_sub, map_mul, eval_X, eval_C, eval_X, sub_eq_zero] at he
  have hb := (hne b y.val).mp y.property
  rw [Pi.smul_apply, smul_eq_mul, he, mul_comm ((e y.val).rep b)⁻¹, mul_assoc,
    mul_inv_cancel₀ hb, mul_one]

end MMPCheck.Projective
end
