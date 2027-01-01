/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Relative homotopies on handles

A product comparison fixed over a nonempty subset admits a homotopy
relative to those fibers exactly when its transverse coordinate on the
zero section has a real lift vanishing on the specified subset.
-/

open Set unitInterval

noncomputable section
namespace RicciFlow.Topology.BoundaryLift

variable {Z : Type*} [TopologicalSpace Z] {p : ℝ} {n : ℕ}

abbrev Fiber (n : ℕ) (p : ℝ) := Fin n → AddCircle p
abbrev Product (Z : Type*) (n : ℕ) (p : ℝ) := Z × Fiber n p

structure Segments (Z : Type*) [TopologicalSpace Z] where
  along : C(I × Z × Z, Z)
  start (x y : Z) : along (0, x, y) = x
  stop (x y : Z) : along (1, x, y) = y
  stay (t : I) (x : Z) : along (t, x, x) = x

def SectionLift (B : Set Z) (g : C(Product Z n p, Product Z n p)) :=
  ∃ w : C(Z, Fin n → ℝ), (∀ z i, (w z i : AddCircle p) = (g (z, 0)).2 i) ∧
    ∀ z ∈ B, w z = 0

-- BEGIN READER family
theorem family {A : Type*} [TopologicalSpace A] (d : C(I × A, AddCircle p))
    (h₀ : ∀ a, d (0, a) = 0) :
    ∃ u : C(A, ℝ), (∀ a, (u a : AddCircle p) = d (1, a)) ∧
      ∀ a, (∀ t, d (t, a) = 0) → u a = 0 := by
  have cov := AddCircle.isCoveringMap_coe p
  let f := ContinuousMap.const A (0 : ℝ)
  have start (a : A) : d (0, a) = (f a : AddCircle p) :=
    (h₀ a).trans (AddCircle.coe_zero p).symm
  let v := cov.liftHomotopy d f start
  have proj (t : I) (a : A) : (v (t, a) : AddCircle p) = d (t, a) :=
    congrFun (cov.liftHomotopy_lifts d f start) (t, a)
  refine ⟨⟨fun a => v (1, a), v.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    proj 1, fun a ha => ?_⟩
  have c : Continuous (fun t : I => v (t, a)) :=
    v.continuous.comp (continuous_id.prodMk continuous_const)
  exact (cov.const_of_comp c (fun t s =>
    ((proj t a).trans (ha t)).trans ((proj s a).trans (ha s)).symm) 1 0).trans
      (cov.liftHomotopy_zero d f start a)
-- END READER family

-- BEGIN READER fiber
theorem fiber {B : Set Z} (d : C(Product Z n p, AddCircle p))
    (hz : ∀ z, d (z, 0) = 0) (hb : ∀ z ∈ B, ∀ t, d (z, t) = 0)
    (L : Segments Z) (hB : B.Nonempty) :
    ∃ u : C(Product Z n p, ℝ), (∀ a, (u a : AddCircle p) = d a) ∧
      (∀ z, u (z, 0) = 0) ∧ ∀ z ∈ B, ∀ t, u (z, t) = 0 := by
  obtain ⟨z₀, h₀⟩ := hB
  let F : C(I × Product Z n p, AddCircle p) :=
    ⟨fun a => d (L.along (a.1, z₀, a.2.1), a.2.2), by fun_prop⟩
  have hf (a : Product Z n p) : F (0, a) = 0 := by
    change d (L.along (0, z₀, a.1), a.2) = 0
    rw [L.start]
    exact hb z₀ h₀ a.2
  obtain ⟨u, hu, hfix⟩ := family F hf
  have h (a : Product Z n p) : (u a : AddCircle p) = d a := by
    rw [hu]
    change d (L.along (1, z₀, a.1), a.2) = d a
    rw [L.stop]
  have hzero (z : Z) : u (z, 0) = 0 := hfix (z, 0) (fun _ => hz _)
  refine ⟨u, h, hzero, fun z hzb t => ?_⟩
  have c : Continuous (fun t => u (z, t)) :=
    u.continuous.comp (continuous_const.prodMk continuous_id)
  have eq (a b : Fiber n p) : (u (z, a) : AddCircle p) = (u (z, b) : AddCircle p) := by
    rw [h, h, hb z hzb a, hb z hzb b]
  exact ((AddCircle.isCoveringMap_coe p).const_of_comp c eq t 0).trans (hzero z)
-- END READER fiber

-- BEGIN READER restore
theorem restore {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) (L : Segments Z)
    (hB : B.Nonempty) (hw : SectionLift B g) :
    ∃ D : C(Product Z n p, Fin n → ℝ),
      (∀ x i, (D x i : AddCircle p) = (g x).2 i - x.2 i) ∧
        ∀ z ∈ B, ∀ t, D (z, t) = 0 := by
  obtain ⟨w, hw, hzero⟩ := hw
  let d (i : Fin n) : C(Product Z n p, AddCircle p) :=
    ⟨fun a => (g a).2 i - a.2 i - (g (a.1, 0)).2 i, by fun_prop⟩
  have hz (i : Fin n) (z : Z) : d i (z, 0) = 0 := by simp [d]
  have hb (i : Fin n) (z : Z) (h : z ∈ B) (t : Fiber n p) : d i (z, t) = 0 := by
    simp [d, hf z h]
  choose u hu _ hv using fun i => fiber (d i) (hz i) (hb i) L hB
  refine ⟨⟨fun a i => u i a + w a.1 i, by fun_prop⟩, ?_, ?_⟩
  · intro x i
    change ((u i x + w x.1 i : ℝ) : AddCircle p) = _
    rw [AddCircle.coe_add, hu, hw]
    exact sub_add_cancel _ _
  · intro z h t
    funext i
    change u i (z, t) + w z i = 0
    rw [hv i z h t, hzero z h]
    exact zero_add _
-- END READER restore

-- BEGIN READER sufficient
theorem sufficient {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) (L : Segments Z)
    (hB : B.Nonempty) (hw : SectionLift B g) :
    Nonempty ((ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) := by
  obtain ⟨D, hd, hD⟩ := restore g hf L hB hw
  let H : C(I × Product Z n p, Product Z n p) :=
    ⟨fun a => (L.along (a.1, a.2.1, (g a.2).1), fun i => a.2.2 i +
      ((a.1.val * D a.2 i : ℝ) : AddCircle p)), by
      apply Continuous.prodMk
      · fun_prop
      · exact continuous_pi fun i => ((continuous_apply i).comp continuous_snd.snd).add
          ((AddCircle.continuous_mk' p).comp (by fun_prop))⟩
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro a
    apply Prod.ext
    · exact L.start _ _
    · funext i
      change a.2 i + (((0 : I).val * D a i : ℝ) : AddCircle p) = a.2 i
      simp
  · intro a
    apply Prod.ext
    · exact L.stop _ _
    · funext i
      change a.2 i + (((1 : ℝ) * D a i : ℝ) : AddCircle p) = (g a).2 i
      rw [one_mul, hd, add_comm, sub_add_cancel]
  · rintro t ⟨z, u⟩ hz
    change H (t, z, u) = (z, u)
    apply Prod.ext
    · change L.along (t, z, (g (z, u)).1) = z
      rw [hf z hz u]
      exact L.stay _ _
    · funext i
      change u i + ((t.val * D (z, u) i : ℝ) : AddCircle p) = u i
      simp [hD z hz u]
-- END READER sufficient

-- BEGIN READER necessary
theorem necessary {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (H : (ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) : SectionLift B g := by
  let d (i : Fin n) : C(I × Z, AddCircle p) :=
    ⟨fun a => (H (a.1, a.2, 0)).2 i, by fun_prop⟩
  have h (i : Fin n) (z : Z) : d i (0, z) = 0 := by
    change (H (0, z, 0)).2 i = 0
    rw [H.apply_zero]
    rfl
  choose w hw hz using fun i => family (d i) (h i)
  refine ⟨⟨fun z i => w i z, by fun_prop⟩, ?_, ?_⟩
  · intro z i
    refine (hw i z).trans ?_
    change (H (1, z, 0)).2 i = _
    rw [H.apply_one]
  · intro z hB
    funext i
    refine hz i z (fun t => ?_)
    change (H (t, z, 0)).2 i = 0
    rw [H.eq_fst t (x := (z, 0)) hB]
    rfl
-- END READER necessary

-- BEGIN READER criterion
theorem criterion {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) (L : Segments Z)
    (hB : B.Nonempty) :
    Nonempty ((ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) ↔ SectionLift B g := by
  exact ⟨fun ⟨H⟩ => necessary g H, sufficient g hf L hB⟩
-- END READER criterion

-- BEGIN READER box
theorem box [Fact (0 < p)] {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) {a : ℝ} (ha : 0 ≤ a) (hp : 2 * a < p)
    (hbox : ∀ z i, ∃ y : ℝ, |y| ≤ a ∧ (y : AddCircle p) = (g (z, 0)).2 i) :
    SectionLift B g := by
  let c := -(p / 2)
  have hmem {x : ℝ} (h : |x| ≤ a) : x ∈ Ico c (c + p) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    dsimp [c]
    constructor <;> linarith
  have hm : c ∈ Ico c (c + p) := ⟨le_rfl, by linarith⟩
  let f (i : Fin n) (z : Z) := (g (z, 0)).2 i
  have avoid (z : Z) (i : Fin n) : f i z ≠ (c : AddCircle p) := by
    obtain ⟨y, hy, h⟩ := hbox z i
    intro he
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem hy) hm).mp (h.trans he)
    have := (abs_le.mp hy).1
    dsimp [c] at hh
    linarith
  let w (i : Fin n) (z : Z) := (AddCircle.equivIco p c (f i z)).val
  have hc (i : Fin n) : Continuous (w i) := by
    have hh : Continuous (f i) := by unfold f; fun_prop
    exact continuous_subtype_val.comp (continuous_iff_continuousAt.mpr fun z =>
      (AddCircle.continuousAt_equivIco p c (avoid z i)).comp hh.continuousAt)
  refine ⟨⟨fun z i => w i z, continuous_pi hc⟩, ?_, ?_⟩
  · intro z i
    obtain ⟨y, hy, he⟩ := hbox z i
    change ((AddCircle.equivIco p c ((g (z, 0)).2 i)).val : AddCircle p) = _
    rw [← he, AddCircle.equivIco_coe_eq (hmem hy)]
  · intro z h
    funext i
    change (AddCircle.equivIco p c (f i z)).val = 0
    have h0 : f i z = ((0 : ℝ) : AddCircle p) := by simp [f, hf z h]
    rw [h0, AddCircle.equivIco_coe_eq (hmem (by simpa using ha : |(0 : ℝ)| ≤ a))]
-- END READER box

abbrev Cube (k : ℕ) := Fin k → Set.Icc (-1 : ℝ) 1

def rim (k : ℕ) : Set (Cube k) := {z | ∃ i, |(z i).val| = 1}

-- BEGIN READER segments
theorem segments (k : ℕ) : Nonempty (Segments (Cube k)) := by
  let blend (s : I) (x y : Set.Icc (-1 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 :=
    ⟨(1 - s.val) * x.val + s.val * y.val, by
      have hs := sub_nonneg.mpr s.property.2
      constructor
      · linarith [mul_le_mul_of_nonneg_left x.property.1 hs,
          mul_le_mul_of_nonneg_left y.property.1 s.property.1]
      · linarith [mul_le_mul_of_nonneg_left x.property.2 hs,
          mul_le_mul_of_nonneg_left y.property.2 s.property.1]⟩
  let L : C(I × Cube k × Cube k, Cube k) :=
    ⟨fun a i => blend a.1 (a.2.1 i) (a.2.2 i), by
      unfold blend
      fun_prop⟩
  refine ⟨⟨L, ?_, ?_, ?_⟩⟩
  · intro x y
    funext i
    apply Subtype.ext
    simp [L, blend]
  · intro x y
    funext i
    apply Subtype.ext
    simp [L, blend]
  · intro s x
    funext i
    apply Subtype.ext
    change (1 - s.val) * (x i).val + s.val * (x i).val = (x i).val
    ring
-- END READER segments

-- BEGIN READER handle
theorem handle [Fact (0 < p)] {k : ℕ} (hk : 0 < k)
    (g : C(Product (Cube k) n p, Product (Cube k) n p))
    (hf : ∀ z ∈ rim k, ∀ t, g (z, t) = (z, t)) {a : ℝ} (ha : 0 ≤ a) (hp : 2 * a < p)
    (hbox : ∀ z i, ∃ y : ℝ, |y| ≤ a ∧ (y : AddCircle p) = (g (z, 0)).2 i) :
    Nonempty ((ContinuousMap.id _).HomotopyRel g {x | x.1 ∈ rim k}) := by
  have hB : (rim k).Nonempty :=
    ⟨fun _ => ⟨1, by norm_num⟩, ⟨0, hk⟩, abs_one⟩
  obtain ⟨L⟩ := segments k
  exact sufficient g hf L hB (box g hf ha hp hbox)
-- END READER handle

-- BEGIN READER based
theorem based (g : C(Product Z n p, Product Z n p)) (L : Segments Z)
    (z₀ : Z) (h₀ : g (z₀, 0) = (z₀, 0)) :
    ∃ w : C(Z, Fin n → ℝ), (∀ z i, (w z i : AddCircle p) = (g (z, 0)).2 i) ∧
      w z₀ = 0 := by
  let d (i : Fin n) : C(I × Z, AddCircle p) :=
    ⟨fun a => (g (L.along (a.1, z₀, a.2), 0)).2 i, by fun_prop⟩
  have h (i : Fin n) (z : Z) : d i (0, z) = 0 := by
    simp [d, L.start, h₀]
  choose w hw hz using fun i => family (d i) (h i)
  refine ⟨⟨fun z i => w i z, by fun_prop⟩, ?_, ?_⟩
  · intro z i
    exact (hw i z).trans (by simp [d, L.stop])
  · funext i
    exact hz i z₀ (fun t => by simp [d, L.stay, h₀])
-- END READER based

-- BEGIN READER connected
theorem connected {B : Set Z} [PreconnectedSpace B]
    (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) (L : Segments Z) (hB : B.Nonempty) :
    Nonempty ((ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) := by
  apply sufficient g hf L hB
  obtain ⟨z₀, h₀⟩ := hB
  obtain ⟨w, hw, hz⟩ := based g L z₀ (hf z₀ h₀ 0)
  refine ⟨w, hw, ?_⟩
  intro z hzb
  funext i
  have hi (x : B) : (w x.val i : AddCircle p) = 0 := by
    rw [hw, hf x.val x.property 0]
    rfl
  have c : Continuous (fun x : B => w x.val i) := by fun_prop
  have he := (AddCircle.isCoveringMap_coe p).const_of_comp c
    (fun x y => (hi x).trans (hi y).symm) ⟨z, hzb⟩ ⟨z₀, h₀⟩
  exact he.trans (congrFun hz i)
-- END READER connected

-- BEGIN READER obstruction
theorem obstruction {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (z : C(I, Z)) (h₀ : z 0 ∈ B) (h₁ : z 1 ∈ B) (i : Fin n) (u : C(I, ℝ))
    (hu : ∀ s, (u s : AddCircle p) = (g (z s, 0)).2 i) (ht : u 0 ≠ u 1) :
    ¬ Nonempty ((ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) := by
  rintro ⟨H⟩
  obtain ⟨w, hw, hz⟩ := necessary g H
  have c : Continuous (fun s => u s - w (z s) i) := by fun_prop
  have h (s : I) : ((u s - w (z s) i : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, hu, hw, sub_self]
  have he := (AddCircle.isCoveringMap_coe p).const_of_comp c
    (fun a b => (h a).trans (h b).symm) 0 1
  apply ht
  simpa [hz _ h₀, hz _ h₁] using he
-- END READER obstruction

-- BEGIN READER jump
theorem jump {B : Set Z} (g : C(Product Z n p, Product Z n p))
    (hf : ∀ z ∈ B, ∀ t, g (z, t) = (z, t)) (L : Segments Z)
    {z₀ : Z} (h₀ : z₀ ∈ B) :
    Nonempty ((ContinuousMap.id _).HomotopyRel g {a | a.1 ∈ B}) ↔
    ∀ z ∈ B, ∀ i (u : C(I, ℝ)),
      (∀ s, (u s : AddCircle p) = (g (L.along (s, z₀, z), 0)).2 i) → u 0 = u 1 := by
  constructor
  · intro H z hz i u hu
    let c : C(I, Z) := ⟨fun s => L.along (s, z₀, z), by fun_prop⟩
    have h₁ : c 0 ∈ B := by simpa [c, L.start] using h₀
    have h₂ : c 1 ∈ B := by simpa [c, L.stop] using hz
    by_contra h
    exact obstruction g c h₁ h₂ i u hu h H
  · intro test
    obtain ⟨w, hw, hw₀⟩ := based g L z₀ (hf z₀ h₀ 0)
    apply sufficient g hf L ⟨z₀, h₀⟩
    refine ⟨w, hw, ?_⟩
    intro z hz
    funext i
    let u : C(I, ℝ) := ⟨fun s => w (L.along (s, z₀, z)) i, by fun_prop⟩
    have he := test z hz i u (fun s => hw _ i)
    simpa [u, L.start, L.stop, hw₀] using he.symm
-- END READER jump

abbrev Strip := Product I 1 1

def turn (u : C(I, ℝ)) : Strip ≃ₜ Strip where
  toFun x := (x.1, fun i => x.2 i + (u x.1 : AddCircle (1 : ℝ)))
  invFun x := (x.1, fun i => x.2 i - (u x.1 : AddCircle (1 : ℝ)))
  left_inv x := Prod.ext rfl (funext fun _ => add_sub_cancel_right _ _)
  right_inv x := Prod.ext rfl (funext fun _ => sub_add_cancel _ _)
  continuous_toFun := by
    exact continuous_fst.prodMk (continuous_pi fun i => ((continuous_apply i).comp
      continuous_snd).add ((AddCircle.continuous_mk' 1).comp (u.continuous.comp continuous_fst)))
  continuous_invFun := by
    exact continuous_fst.prodMk (continuous_pi fun i => ((continuous_apply i).comp
      continuous_snd).sub ((AddCircle.continuous_mk' 1).comp (u.continuous.comp continuous_fst)))

-- BEGIN READER strip
theorem strip (u : C(I, ℝ)) :
    Nonempty ((ContinuousMap.id _).HomotopyRel
      ⟨turn u, (turn u).continuous⟩ {a | a.1 ∈ ({0, 1} : Set I)}) ↔
      (u 0 : AddCircle (1 : ℝ)) = 0 ∧ u 0 = u 1 := by
  constructor
  · rintro ⟨H⟩
    constructor
    · have h := H.eq_snd 0 (x := (0, 0)) (by simp)
      rw [H.apply_zero] at h
      have he := congrArg (fun x : Strip => x.2 0) h.symm
      simpa [turn] using he
    · by_contra h
      exact obstruction (B := ({0, 1} : Set I)) ⟨turn u, (turn u).continuous⟩
        (ContinuousMap.id I) (by simp) (by simp) 0 u (fun s => by simp [turn]) h ⟨H⟩
  · rintro ⟨h₀, he⟩
    let H : C(I × Strip, Strip) := ⟨fun a =>
      (a.2.1, fun i => a.2.2 i + ((a.1.val * (u a.2.1 - u 0) : ℝ) : AddCircle (1 : ℝ))), by
        exact continuous_snd.fst.prodMk (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_snd.snd).add
            ((AddCircle.continuous_mk' 1).comp (by fun_prop)))⟩
    refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
    · intro x
      exact Prod.ext rfl (funext fun i => by simp [H])
    · intro x
      exact Prod.ext rfl (funext fun i => by simp [H, turn, h₀])
    · rintro t ⟨s, y⟩ (hs : s ∈ ({0, 1} : Set I))
      have h : u s = u 0 := by
        rcases hs with rfl | (rfl : s = 1)
        · rfl
        · exact he.symm
      exact Prod.ext rfl (funext fun i => by simp [H, h])
-- END READER strip

-- BEGIN READER half
theorem half :
    ∃ g : Strip ≃ₜ Strip,
      (∀ z ∈ ({0, 1} : Set I), ∀ t, g (z, t) = (z, t)) ∧
      (∀ z i, ∃ y : ℝ, |y| ≤ 1 / 2 ∧ (y : AddCircle (1 : ℝ)) = (g (z, 0)).2 i) ∧
      ¬ Nonempty ((ContinuousMap.id _).HomotopyRel ⟨g, g.continuous⟩
        {x | x.1 ∈ ({0, 1} : Set I)}) := by
  let u : C(I, ℝ) := ⟨fun s => s.val, continuous_subtype_val⟩
  refine ⟨turn u, ?_, ?_, ?_⟩
  · rintro z (hz : z ∈ ({0, 1} : Set I)) t
    have hu : (u z : AddCircle (1 : ℝ)) = 0 := by
      rcases hz with rfl | (rfl : z = 1)
      · exact AddCircle.coe_zero _
      · exact AddCircle.coe_period _
    exact Prod.ext rfl (funext fun i => by simp [turn, hu])
  · intro z i
    change ∃ y : ℝ, _ ∧ _ = 0 + (z.val : AddCircle (1 : ℝ))
    rw [zero_add]
    rcases le_total z.val (1/2) with h | h
    · exact ⟨z.val, by rw [abs_of_nonneg z.property.1]; exact h, rfl⟩
    · refine ⟨z.val - 1, ?_, ?_⟩
      · rw [abs_le]
        constructor <;> linarith [z.property.2]
      · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  · intro h
    exact zero_ne_one ((strip u).mp h).2
-- END READER half

end RicciFlow.Topology.BoundaryLift
