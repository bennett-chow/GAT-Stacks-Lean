/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# An immersion near the coordinate tori

The circle here is the perimeter of a square. We construct an open annular
embedding, compose it in cyclic order and prove that the three formulas
define a local homeomorphism on the union of three open slabs.
-/

open Set
noncomputable section
namespace RicciFlow.Topology.SquareTorus

def stretch (d x : ℝ) : ℝ := x + min d (max (x - 1) 0) - min d (max (-x - 1) 0)

def undo (d y : ℝ) : ℝ := y - min d (max ((y - 1) / 2) 0) + min d (max ((-y - 1) / 2) 0)

-- BEGIN READER stretch_inverse
/-- One-dimensional expansion and recovery at a fixed level. -/
theorem stretch_inverse {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    undo d (stretch d x) = x ∧ stretch d (undo d x) = x := by
  unfold stretch undo
  simp only [max_def, min_def]
  constructor <;> grind
-- END READER stretch_inverse

def radius (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

def both (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.1, f p.2)

abbrev Edge := {p : ℝ × ℝ // radius p = 3}

private theorem radius_bounds {x y a : ℝ} :
    max |x| |y| = a ↔ |x| ≤ a ∧ |y| ≤ a ∧ (|x| = a ∨ |y| = a) := by
  rw [max_def]
  split <;> grind

private theorem stretch_size {d : ℝ} (h : d ∈ Ioo (0 : ℝ) 2) (x : ℝ) :
    (|x| ≤ 3 → |stretch d x| ≤ 3 + d) ∧
    (|x| = 3 → |stretch d x| = 3 + d) := by
  obtain ⟨h₀,h₁⟩ := h
  unfold stretch
  simp only [max_def, min_def, abs_eq_max_neg]
  split_ifs <;> grind

private theorem undo_size {d : ℝ} (h : d ∈ Ioo (0 : ℝ) 2) (x : ℝ) :
    (|x| ≤ 3 + d → |undo d x| ≤ 3) ∧
    (|x| = 3 + d → |undo d x| = 3) := by
  obtain ⟨h₀,h₁⟩ := h
  unfold undo
  simp only [max_def, min_def, abs_eq_max_neg]
  split_ifs <;> grind

private theorem change_radius {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, (|x| ≤ a → |f x| ≤ b) ∧ (|x| = a → |f x| = b))
    (p : ℝ × ℝ) (h : radius p = a) : radius (both f p) = b := by
  obtain ⟨hx,hy,hxy⟩ := radius_bounds.mp h
  exact radius_bounds.mpr ⟨(hf _).1 hx, (hf _).1 hy, hxy.imp (hf _).2 (hf _).2⟩

def level (t : ℝ) : ℝ := 1 - t / 6

def band (p : Edge × ℝ) : ℝ × ℝ :=
  let w := both (stretch (level p.2)) p.1.val
  (w.1, 6 * (w.2 + 4))

def unscale (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 / 6 - 4)

def depth (p : ℝ × ℝ) : ℝ := radius (unscale p) - 3

def annulus := {p : ℝ × ℝ | depth p ∈ Ioo 0 2}

private theorem good_level {t : ℝ} (ht : |t| < 6) : level t ∈ Ioo 0 2 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp ht
  unfold level
  constructor <;> linarith

private theorem cancel_scale (p : Edge × ℝ) :
    unscale (band p) = both (stretch (level p.2)) p.1.val := by
  refine Prod.ext rfl ?_
  dsimp [unscale, band]
  linarith

-- BEGIN READER band_depth
/-- The square radius recovers the level and bounds the next input. -/
theorem band_depth (p : Edge × ℝ) (hp : |p.2| < 6) :
    depth (band p) = level p.2 ∧ |(band p).1| < 5 := by
  have hd := good_level hp
  have hr : radius (unscale (band p)) = 3 + level p.2 := by
    rw [cancel_scale]
    exact change_radius (stretch_size hd) _ p.1.property
  constructor
  · unfold depth
    linarith
  · have hx : |(band p).1| ≤ 3 + level p.2 := (radius_bounds.mp hr).1
    linarith [hd.2]
-- END READER band_depth

def base (p : ℝ × ℝ) := both (undo (depth p)) (unscale p)

private theorem base_mem (p : ℝ × ℝ) (h : p ∈ annulus) : radius (base p) = 3 := by
  exact change_radius (undo_size h) _ (by unfold depth; linarith)

open Classical in
def recover (p : ℝ × ℝ) : Edge × ℝ :=
  (if h : p ∈ annulus then ⟨base p, base_mem p h⟩ else ⟨(3,3),by norm_num [radius]⟩,
    6 * (1 - depth p))

private theorem recover_fst (p : ℝ × ℝ) (h : p ∈ annulus) :
    (recover p).1.val = base p := by
  simp only [recover, dite_eq_left h]

private theorem band_mem (p : Edge × ℝ) (h : |p.2| < 6) : band p ∈ annulus := by
  change depth (band p) ∈ Ioo 0 2
  rw [(band_depth p h).1]
  exact good_level h

private theorem recover_mem (p : ℝ × ℝ) (hp : p ∈ annulus) : |(recover p).2| < 6 := by
  have h : 0 < depth p ∧ depth p < 2 := hp
  change |6 * (1 - depth p)| < 6
  rw [abs_lt]
  constructor <;> linarith

-- BEGIN READER band_inverse
/-- The planar formulas are inverse on the full open strip and annulus. -/
theorem band_inverse :
    (∀ p : Edge × ℝ, |p.2| < 6 → recover (band p) = p) ∧
    (∀ p ∈ annulus, band (recover p) = p) := by
  constructor
  · intro p h
    have hi := fun x => (stretch_inverse (good_level h).1.le x).1
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [recover_fst _ (band_mem p h)]
      unfold base
      rw [cancel_scale, (band_depth p h).1]
      exact Prod.ext (hi _) (hi _)
    · change 6 * (1 - depth (band p)) = p.2
      rw [(band_depth p h).1]
      unfold level
      linarith
  · intro p h
    have hd : level (recover p).2 = depth p := by
      dsimp [recover, level]
      linarith
    have hi := fun x => (stretch_inverse (show 0 ≤ depth p from h.1.le) x).2
    unfold band
    rw [hd, recover_fst _ h]
    dsimp [base, both, unscale]
    rw [hi, hi]
    exact Prod.ext rfl (by dsimp; linarith)
-- END READER band_inverse

def strip := {p : Edge × ℝ | |p.2| < 6}

@[fun_prop] private theorem depth_cont : Continuous depth := by
  unfold depth radius unscale
  fun_prop

private theorem recover_cont : ContinuousOn recover annulus := by
  have hc : Continuous base := by
    unfold base both unscale undo
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict]
  let f (p : annulus) : Edge := ⟨base p.val, base_mem _ p.property⟩
  have hf : Continuous f := (hc.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous (fun p : annulus => (f p, 6 * (1 - depth p.val))) := by
    fun_prop
  convert hg using 1
  funext p
  exact Prod.ext (Subtype.ext (recover_fst _ p.property)) rfl

def belt : OpenPartialHomeomorph (Edge × ℝ) (ℝ × ℝ) where
  toFun := band
  invFun := recover
  source := strip
  target := annulus
  map_source' := fun {p} h => band_mem p h
  map_target' := fun {p} h => recover_mem p h
  left_inv' := fun {p} h => band_inverse.1 p h
  right_inv' := fun {p} h => band_inverse.2 p h
  continuousOn_toFun := by
    apply Continuous.continuousOn
    unfold band both stretch level
    fun_prop
  continuousOn_invFun := recover_cont
  open_source := isOpen_lt (continuous_snd.abs) continuous_const
  open_target := isOpen_Ioo.preimage depth_cont

def bottom : Set Edge := {p | |p.val.1| < 1 ∧ p.val.2 < 0}

private theorem bottom_y {p : Edge} (hp : p ∈ bottom) : p.val.2 = -3 := by
  have hx := hp.1
  have hy := hp.2
  obtain ⟨_,_,hor⟩ := radius_bounds.mp p.property
  rw [abs_of_neg hy] at hor
  rcases hor with h | h <;> linarith

-- BEGIN READER straight
/-- Along the short bottom edge, the entire transverse interval is straight. -/
theorem straight (p : Edge) (hp : p ∈ bottom) (t : ℝ) (ht : |t| < 6) :
    band (p,t) = (p.val.1,t) := by
  obtain ⟨h₀,h₁⟩ := good_level ht
  obtain ⟨hl,hr⟩ := abs_lt.mp hp.1
  dsimp [band, both, stretch]
  rw [bottom_y hp]
  unfold level at *
  simp only [max_def, min_def]
  apply Prod.ext <;> dsimp <;> grind
-- END READER straight

private theorem mem_bottom_point (x : ℝ) (h : |x| < 1) : radius (x,-3) = 3 := by
  dsimp [radius]
  rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact max_eq_right (by linarith)

def point (x : ℝ) : Edge :=
  if h : |x| < 1 then ⟨(x,-3),mem_bottom_point x h⟩ else ⟨(3,3),by norm_num [radius]⟩

private theorem point_val (x : ℝ) (h : |x| < 1) : (point x).val = (x,-3) := by
  simp only [point, dite_eq_left h]

def readEdge : OpenPartialHomeomorph Edge ℝ where
  toFun p := p.val.1
  invFun := point
  source := bottom
  target := {x | |x| < 1}
  map_source' := fun {_} h => h.1
  map_target' := by
    intro x hx
    change |(point x).val.1| < 1 ∧ (point x).val.2 < 0
    rw [point_val _ hx]
    exact ⟨hx,by norm_num⟩
  left_inv' := by
    intro p hp
    refine Subtype.ext ?_
    change (point p.val.1).val = p.val
    rw [point_val _ hp.1]
    exact Prod.ext rfl (bottom_y hp).symm
  right_inv' := by
    intro x hx
    rw [point_val _ hx]
  continuousOn_toFun := (continuous_subtype_val.fst).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (x : {x : ℝ // |x| < 1}) : Edge := ⟨(x.val,-3),mem_bottom_point _ x.property⟩
    have hf : Continuous f :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    change Continuous (fun x : {x : ℝ // |x| < 1} => point x.val)
    convert hf using 1
    funext x
    exact Subtype.ext (point_val _ x.property)
  open_source := (isOpen_lt continuous_subtype_val.fst.abs continuous_const).inter
    (isOpen_lt continuous_subtype_val.snd continuous_const)
  open_target := isOpen_lt continuous_id.abs continuous_const

abbrev Torus := Edge × Edge × Edge
abbrev Space := ℝ × ℝ × ℝ

def turn (X : Type) [TopologicalSpace X] : (X × X × X) ≃ₜ (X × X × X) :=
  (Homeomorph.prodComm X (X × X)).trans (Homeomorph.prodAssoc X X X)

def roll : OpenPartialHomeomorph Torus Space :=
  ((OpenPartialHomeomorph.refl Edge).prod
    (((OpenPartialHomeomorph.refl Edge).prod readEdge).trans belt)).trans
      ((Homeomorph.prodAssoc Edge ℝ ℝ).symm.toOpenPartialHomeomorph.trans
        ((belt.prod (OpenPartialHomeomorph.refl ℝ)).trans
          (Homeomorph.prodAssoc ℝ ℝ ℝ).toOpenPartialHomeomorph))

def formula (p : Torus) : Space :=
  let b := band (p.2.1, p.2.2.val.1)
  let a := band (p.1, b.1)
  (a.1, a.2, b.2)

-- BEGIN READER slab
/-- Every point of the third slab is in the chart, and the chart has the stated formula. -/
theorem slab (p : Torus) : (p ∈ roll.source ↔ p.2.2 ∈ bottom) ∧ roll p = formula p := by
  refine ⟨⟨fun h => h.1.2.1.2, fun h => ?_⟩, rfl⟩
  have hz : |p.2.2.val.1| < 6 := lt_trans h.1 (by norm_num)
  have hw := (band_depth (p.2.1, p.2.2.val.1) hz).2
  exact ⟨⟨trivial, ⟨⟨trivial, h⟩, hz⟩⟩, trivial,
    ⟨lt_trans hw (by norm_num), trivial⟩, trivial⟩
-- END READER slab

def first : OpenPartialHomeomorph Torus Space :=
  (turn Edge).toOpenPartialHomeomorph.trans
    (roll.trans (turn ℝ).symm.toOpenPartialHomeomorph)

def second : OpenPartialHomeomorph Torus Space :=
  (turn Edge).symm.toOpenPartialHomeomorph.trans
    (roll.trans (turn ℝ).toOpenPartialHomeomorph)

private theorem first_source (p : Torus) : p ∈ first.source ↔ p.1 ∈ bottom :=
  ⟨fun h => (slab (turn Edge p)).1.mp h.2.1,
    fun h => ⟨trivial,(slab (turn Edge p)).1.mpr h,trivial⟩⟩

private theorem second_source (p : Torus) : p ∈ second.source ↔ p.2.1 ∈ bottom :=
  ⟨fun h => (slab ((turn Edge).symm p)).1.mp h.2.1,
    fun h => ⟨trivial,(slab ((turn Edge).symm p)).1.mpr h,trivial⟩⟩

-- BEGIN READER overlap
/-- On the intersection of the third and first slabs the same pair of
coordinates is rolled, leaving the remaining short coordinate unchanged. -/
theorem overlap (x y z : Edge) (hx : x ∈ bottom) (hz : z ∈ bottom) :
    roll (x,y,z) = first (x,y,z) := by
  have hz' : |z.val.1| < 6 := lt_trans hz.1 (by norm_num)
  have hx' : |x.val.1| < 6 := lt_trans hx.1 (by norm_num)
  have h := (band_depth (y,z.val.1) hz').2
  change formula (x,y,z) = (turn ℝ).symm (formula (y,z,x))
  dsimp only [formula]
  rw [straight x hx _ (lt_trans h (by norm_num)), straight z hz _ hx']
  rfl
-- END READER overlap

private theorem overlap12 (p : Torus) (h₁ : p.1 ∈ bottom) (h₂ : p.2.1 ∈ bottom) :
    first p = second p :=
  congrArg (turn ℝ).symm (overlap p.2.1 p.2.2 p.1 h₂ h₁)

private theorem overlap23 (p : Torus) (h₂ : p.2.1 ∈ bottom) (h₃ : p.2.2 ∈ bottom) :
    second p = roll p :=
  congrArg (turn ℝ) (overlap p.2.2 p.1 p.2.1 h₃ h₂)

def slabs : Set Torus :=
  {p | p.2.2 ∈ bottom ∨ p.1 ∈ bottom ∨ p.2.1 ∈ bottom}

open Classical in
def immerse (p : Torus) : Space :=
  if p.2.2 ∈ bottom then roll p else if p.1 ∈ bottom then first p else second p

-- BEGIN READER local_immersion
/-- The cyclic construction is a local homeomorphism on all three open slabs. -/
theorem local_immersion : IsLocalHomeomorphOn immerse slabs := by
  apply IsLocalHomeomorphOn.mk
  intro p hp
  rcases hp with h | h | h
  · refine ⟨roll, (slab p).1.mpr h, ?_⟩
    intro q hq
    exact ite_eq_left ((slab q).1.mp hq)
  · refine ⟨first, (first_source p).mpr h, ?_⟩
    intro q hq
    have hx := (first_source q).mp hq
    unfold immerse
    split
    · exact overlap _ _ _ hx (by assumption)
    · rfl
  · refine ⟨second, (second_source p).mpr h, ?_⟩
    intro q hq
    have hy := (second_source q).mp hq
    unfold immerse
    split
    · exact (overlap23 q hy (by assumption)).symm
    · split
      · exact overlap12 q (by assumption) hy
      · rfl
-- END READER local_immersion

-- BEGIN READER fixed_box
/-- In the central box the chart returns the original three real coordinates. -/
theorem fixed_box (x y z : Edge) (hx : x ∈ bottom) (hy : y ∈ bottom) (hz : z ∈ bottom) :
    immerse (x,y,z) = (x.val.1,y.val.1,z.val.1) := by
  unfold immerse
  rw [ite_eq_left (show (x,y,z).2.2 ∈ bottom from hz), (slab _).2]
  dsimp only [formula]
  rw [straight y hy _ (lt_trans hz.1 (by norm_num))]
  dsimp
  rw [straight x hx _ (lt_trans hy.1 (by norm_num))]
-- END READER fixed_box

def east : Edge := ⟨(3, -19/9), by norm_num [radius]⟩
def west : Edge := ⟨(-3, -20/9), by norm_num [radius]⟩
def zeroPoint : Edge := ⟨(0,-3), by norm_num [radius]⟩

-- BEGIN READER three_sheets
/-- A specific triple point. Each of these points belongs to just one slab. -/
theorem three_sheets :
    let v : Space := (14/3,14/3,14/3)
    immerse (east,west,zeroPoint) = v ∧
    immerse (zeroPoint,east,west) = v ∧
    immerse (west,zeroPoint,east) = v := by
  have he : east ∉ bottom := by norm_num [east,bottom]
  have hw : west ∉ bottom := by norm_num [west,bottom]
  have hz : zeroPoint ∈ bottom := by norm_num [zeroPoint,bottom]
  have h : formula (east,west,zeroPoint) = (14/3,14/3,14/3) := by
    norm_num [formula, east, west, zeroPoint, band, level, both, stretch, min_def, max_def]
  dsimp only [immerse]
  simp only [ite_eq_left hz, ite_eq_right he, ite_eq_right hw]
  change formula (east,west,zeroPoint) = _ ∧
    (turn ℝ).symm (formula (east,west,zeroPoint)) = _ ∧
    turn ℝ (formula (east,west,zeroPoint)) = _
  rw [h]
  exact ⟨rfl,rfl,rfl⟩
-- END READER three_sheets

/-! ## One shell in normalized coordinates

The inner radius is a, the input radius a*w and the absolute value of the
coordinate a*u. The new radius is 11 + a*w/23. -/

def push (a w u : ℝ) :=
  min ((a / 23 + 11) * u) ((a / 23 + 11 / 2) * u + 11 * (1 - w / 2))

def pull (a w y : ℝ) :=
  max (y / (a / 23 + 11)) ((y - 11 * (1 - w / 2)) / (a / 23 + 11 / 2))

-- BEGIN READER shell_inverse
/-- Both affine pieces have positive slope. Their minimum is inverted by
taking the maximum of their two affine inverses. -/
theorem shell_inverse (a w : ℝ) (ha : 0 < a) :
    StrictMono (push a w) ∧ Function.LeftInverse (pull a w) (push a w) ∧
      Function.RightInverse (pull a w) (push a w) := by
  have h : 0 < a / 23 + 11 := by linarith
  have k : 0 < a / 23 + 11 / 2 := by linarith
  have le (u y : ℝ) : push a w u ≤ y ↔ u ≤ pull a w y := by
    unfold push pull
    rw [min_le_iff, le_max_iff, le_div_iff₀ h, le_div_iff₀ k]
    constructor <;> rintro (h'|h')
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have lt (u y : ℝ) : push a w u < y ↔ u < pull a w y := by
    unfold push pull
    rw [min_lt_iff, lt_max_iff, lt_div_iff₀ h, lt_div_iff₀ k]
    constructor <;> rintro (h'|h')
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have left (u : ℝ) : pull a w (push a w u) = u :=
    le_antisymm (not_lt.mp (mt (lt u _).mpr (lt_irrefl _))) ((le u _).mp le_rfl)
  refine ⟨?_, left, ?_⟩
  · intro x y hxy
    exact (lt x _).mpr (by rw [left]; exact hxy)
  · intro y
    exact le_antisymm ((le _ y).mpr le_rfl) (not_lt.mp (mt (lt _ y).mp (lt_irrefl _)))
-- END READER shell_inverse

-- BEGIN READER shell_faces
/-- At the two radial faces the same normalized direction gives the same
fraction of the output radius. These are exactly the seam identities. -/
theorem shell_faces (a w : ℝ) (hw : w ∈ Icc (1 : ℝ) 2) :
    push a w 0 = 0 ∧ push a w w = 11 + a * w / 23 ∧
    ∀ v ∈ Icc (0 : ℝ) 1, push a 1 v = (11 + a / 23) * v ∧
      push a 2 (2 * v) = (11 + 2 * a / 23) * v := by
  obtain ⟨h,k⟩ := hw
  unfold push
  refine ⟨?_,?_,?_⟩
  · rw [min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right (by linarith)]
    linarith
  · intro v hv
    obtain ⟨hs,ht⟩ := hv
    constructor
    · rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right (by linarith)]
      linarith
-- END READER shell_faces

end RicciFlow.Topology.SquareTorus
