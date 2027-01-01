/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UnitInterval

/-! # The two tetrahedra of the figure-eight knot complement

A face is named by its missing vertex. Orient an edge by ordering its ends.
Cross one face and leave through the other face incident on the new edge.
The two resulting circuits see six sectors each and preserve the endpoint order.
The corresponding equilateral cusp triangles are developed in lattice coordinates.
-/

namespace RicciFlow.Geometrization.FigureEight.Incidence
abbrev V := Fin 4
abbrev Corner := Bool × V

/-- On A, in order of missing vertex, the four vertex maps (extended to the missing vertex).
The rows on B are their actual inverses, indexed by the missing target vertex. -/
def faceMap (onB : Bool) (f : V) : V → V :=
  if onB then ![![2,3,1,0], ![3,0,1,2], ![0,1,3,2], ![0,3,2,1]] f
  else ![![1,2,3,0], ![0,3,2,1], ![3,2,0,1], ![0,1,3,2]] f

theorem paired_faces_are_inverse : ∀ (b : Bool) (f v : V),
    faceMap (!b) (faceMap b f f) (faceMap b f v) = v := by decide

/-- A flag at an oriented edge also records the next face to cross. -/
structure Flag where
  onB : Bool
  first : V
  last : V
  face : V
deriving DecidableEq, Repr

def Valid (e : Flag) : Prop :=
  e.first ≠ e.last ∧ e.face ≠ e.first ∧ e.face ≠ e.last

instance (e : Flag) : Decidable (Valid e) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def step (e : Flag) : Flag :=
  let p := faceMap e.onB e.face
  let other : V := ⟨(6 - (e.first.val + e.last.val + e.face.val)) % 4, Nat.mod_lt _ (by decide)⟩
  ⟨!e.onB,p e.first,p e.last,p other⟩

def around : Nat → Flag → Flag
  | 0, e => e
  | n+1, e => step (around n e)

/-- Equality of corners, after forgetting the orientation of an edge and its next face. -/
def sameEdge (e d : Flag) : Bool :=
  e.onB == d.onB && ((e.first == d.first && e.last == d.last) ||
    (e.first == d.last && e.last == d.first))

def blue : Flag := ⟨false,0,1,2⟩
def red : Flag := ⟨false,0,2,1⟩
def hits (root e : Flag) : Bool := (List.range 6).any fun n => sameEdge (around n root) e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
-- Enumerate the labelled oriented edge flags by kernel reduction.
/-- Every labelled edge belongs to precisely one of the two circuits. Each closes
with the original ordered endpoints and has no earlier return, even as an unoriented edge. -/
theorem six_sectors_per_edge : ∀ (b : Bool) (i j f : V), Valid ⟨b,i,j,f⟩ →
    let e : Flag := ⟨b,i,j,f⟩
    hits blue e ≠ hits red e ∧ around 6 e = e ∧
      ∀ k : Fin 5, sameEdge (around (k.val+1) e) e = false := by decide

def walk (c : Corner) : List V → Option Corner
  | [] => some c
  | f :: fs => if f = c.2 then none else walk (!c.1,faceMap c.1 f c.2) fs

def pathFromA0 (c : Corner) : List V :=
  if c.1 then ![[1],[1,1,1],[2,1,1],[2]] c.2 else ![[],[1,1,1,2],[2,1],[1,1]] c.2

/-- The eight ideal corners form just one ideal vertex. The witness lists the faces
crossed from A₀, and a path that crosses the face missing its corner would fail. -/
theorem all_corners_reached : ∀ c : Corner, walk (false,0) (pathFromA0 c) = some c := by decide

/-- Cusp plane coordinates in the unit equilateral basis. Each row labels the
three ends of edges leaving its ideal corner. The unused diagonal entry is zero. -/
def plane (b : Bool) (v : V) : V → ℤ × ℤ :=
  if b then ![![(0,0),(0,1),(1,0),(1,1)], ![(2,0),(0,0),(1,1),(2,1)],
    ![(3,0),(3,1),(0,0),(2,1)], ![(3,1),(4,1),(4,0),(0,0)]] v
  else ![![(0,0),(0,0),(1,0),(0,1)], ![(2,0),(0,0),(2,1),(3,0)],
    ![(3,0),(4,0),(0,0),(3,1)], ![(2,0),(1,0),(1,1),(0,0)]] v

/-- Columns along the fundamental strip. Each A-triangle is lower and each B-triangle upper. -/
def col (b : Bool) (v : V) : V := if b then v else ![0,2,3,1] v

/-- Obtain the vector from the developed A endpoint to its face-paired B endpoint. -/
def shift (v f w : V) : ℤ × ℤ :=
  plane true (faceMap false f v) (faceMap false f w) - plane false v w

/-- Every source side matches its target by one of the period translations. The
same translation at both endpoints also identifies every affine point of that side. -/
theorem paired_cusp_sides_translate : ∀ v f a b : V, v ≠ f → a ≠ v → b ≠ v →
    a ≠ f → b ≠ f → shift v f a = shift v f b ∧ 4 ∣ (shift v f a).1 := by
  decide

/-- Both fundamental periods actually occur, up to reversing a side pairing. -/
theorem both_periods_occur :
    (∃ v f w : V, v ≠ f ∧ w ≠ v ∧ w ≠ f ∧ shift v f w = (4,0)) ∧
    (∃ v f w : V, v ≠ f ∧ w ≠ v ∧ w ≠ f ∧ shift v f w = (0,1)) := by decide

/-- One oriented side of a lower triangle and its corresponding side of an upper
triangle, before passage to any quotient. Coordinates on each tile are local. -/
structure PairedSide where
  lowerCol : V
  upperCol : V
  lowerStart : ℤ × ℤ
  lowerFinish : ℤ × ℤ
  upperStart : ℤ × ℤ
  upperFinish : ℤ × ℤ
deriving DecidableEq, Repr

def localPoint (b : Bool) (v w : V) : ℤ × ℤ := plane b v w - ((↑(col b v).val : ℤ),0)

/-- Read off the complete side correspondence directly from the face table. -/
def faceSide (v f a b : V) : PairedSide :=
  let p := faceMap false f
  ⟨col false v, col true (p v), localPoint false v a, localPoint false v b,
    localPoint true (p v) (p a), localPoint true (p v) (p b)⟩

def PairedSide.reverse (s : PairedSide) : PairedSide :=
  ⟨s.lowerCol,s.upperCol,s.lowerFinish,s.lowerStart,s.upperFinish,s.upperStart⟩

/-- The diagonal, left side and bottom side of the lower triangle, each
with its prescribed upper neighbor in the strip of four lozenges. -/
def stripSide (c : V) (kind : Fin 3) (rev : Bool) : PairedSide :=
  let side : PairedSide := ![
    ⟨c,c,(1,0),(0,1),(1,0),(0,1)⟩,
    ⟨c,c-1,(0,0),(0,1),(1,0),(1,1)⟩,
    ⟨c,c,(0,0),(1,0),(0,1),(1,1)⟩] kind
  if rev then side.reverse else side

def Distinct (v f a b : V) : Prop :=
  v ≠ f ∧ a ≠ v ∧ b ≠ v ∧ a ≠ f ∧ b ≠ f ∧ a ≠ b

instance (v f a b : V) : Decidable (Distinct v f a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
-- Test all tetrahedron flags against the twelve paired sides in both orientations.
/-- The face pairings give all twelve side pairs of the strip and no others,
with both ordered endpoints of every side matched before taking the quotient. -/
theorem face_and_strip_pairings_agree :
    (∀ v f a b : V, Distinct v f a b → ∃ kind rev,
      faceSide v f a b = stripSide (col false v) kind rev) ∧
    (∀ (c : V) (kind : Fin 3) (rev : Bool), ∃ v f a b : V,
      Distinct v f a b ∧ faceSide v f a b = stripSide c kind rev) := by decide

end RicciFlow.Geometrization.FigureEight.Incidence

/-! # Eight triangles giving the torus cross-section of two ideal tetrahedra

In the basis 1, exp(πi/3) of the horosphere, a strip of four unit lozenges
is a fundamental parallelogram. Split every lozenge along its descending
diagonal. We take the quotient by actual side identifications and construct
a homeomorphism to the torus whose periods in these coordinates are 4 and 1.
-/

noncomputable section
open Set Function Topology
namespace RicciFlow.Geometrization.FigureEight

abbrev Coordinates := Fin 4 × Bool × unitInterval × unitInterval

def closedTriangles : Set Coordinates :=
  {p | p.2.1 = false ∧ (p.2.2.1 : ℝ) + (p.2.2.2 : ℝ) ≤ 1} ∪
  {p | p.2.1 = true ∧ 1 ≤ (p.2.2.1 : ℝ) + (p.2.2.2 : ℝ)}

abbrev TilePoint := ↥closedTriangles

namespace TilePoint

def col (p : TilePoint) : Fin 4 := p.val.1
def upper (p : TilePoint) : Bool := p.val.2.1
def x (p : TilePoint) : unitInterval := p.val.2.2.1
def y (p : TilePoint) : unitInterval := p.val.2.2.2

/-- The lower and upper triangles share precisely their diagonal. -/
theorem shared_diagonal (p q : TilePoint) (hf : p.upper ≠ q.upper)
    (hx : p.x = q.x) (hy : p.y = q.y) : (p.x : ℝ) + p.y = 1 := by
  obtain ⟨f,h⟩ | ⟨f,h⟩ := p.property <;> obtain ⟨f',h'⟩ | ⟨f',h'⟩ := q.property
  · exact (hf (f.trans f'.symm)).elim
  · exact le_antisymm h (by simpa only [hx,hy] using (show (1:ℝ) ≤ (q.x:ℝ) + q.y from h'))
  · exact le_antisymm (by simpa only [hx,hy] using (show (q.x:ℝ) + q.y ≤ 1 from h')) h
  · exact (hf (f.trans f'.symm)).elim

end TilePoint

instance : CompactSpace TilePoint := by
  apply isCompact_iff_compactSpace.mp
  have hs : Continuous (fun p : Coordinates => (p.2.2.1 : ℝ) + (p.2.2.2 : ℝ)) := by fun_prop
  have hb : Continuous (fun p : Coordinates => p.2.1) := by fun_prop
  exact ((isClosed_eq hb continuous_const).inter (isClosed_le hs continuous_const) |>.union
    ((isClosed_eq hb continuous_const).inter (isClosed_le continuous_const hs))).isCompact

/-- Pointwise affine identifications of the diagonal, neighboring lozenges,
and the two pairs of opposite sides of the parallelogram. -/
inductive EdgeGluing : TilePoint → TilePoint → Prop
  | diagonal (p q) : p.col = q.col → p.x = q.x → p.y = q.y → EdgeGluing p q
  | rightSide (p q) : q.col = p.col + 1 → p.x = 1 → q.x = 0 → p.y = q.y → EdgeGluing p q
  | topSide (p q) : p.col = q.col → p.x = q.x → p.y = 1 → q.y = 0 → EdgeGluing p q

def tilingSetoid : Setoid TilePoint := Relation.EqvGen.setoid EdgeGluing
abbrev CuspSection := Quotient tilingSetoid
abbrev FlatTorus := AddCircle (4:ℝ) × AddCircle (1:ℝ)

def place (c : Fin 4) (a b : unitInterval) : TilePoint :=
  if h : (a:ℝ) + b ≤ 1 then ⟨(c,false,a,b), Or.inl ⟨rfl,h⟩⟩
  else ⟨(c,true,a,b), Or.inr ⟨rfl,le_of_not_ge h⟩⟩

@[simp] theorem place_col (c : Fin 4) (a b : unitInterval) : (place c a b).col = c := by
  unfold place
  split <;> rfl
@[simp] theorem place_x (c : Fin 4) (a b : unitInterval) : (place c a b).x = a := by
  unfold place
  split <;> rfl
@[simp] theorem place_y (c : Fin 4) (a b : unitInterval) : (place c a b).y = b := by
  unfold place
  split <;> rfl

/-- The image of an actual point of a triangle in the torus of periods (4,0),(0,1). -/
def fold (p : TilePoint) : FlatTorus :=
  (↑((p.col.val : ℝ) + p.x), ↑(p.y : ℝ))

private theorem next_column_at_right (c : Fin 4) :
    (((c+1).val:ℝ) : AddCircle (4:ℝ)) = ↑((c.val:ℝ)+1) := by
  fin_cases c <;> norm_num [Fin.add_def, AddCircle.coe_period]

theorem fold_respects_edges {p q : TilePoint} (h : EdgeGluing p q) : fold p = fold q := by
  cases h with
  | diagonal hc hx hy => simp only [fold,hc,hx,hy]
  | rightSide hc hx hx' hy =>
    simp [fold,hc,hx,hx',hy,next_column_at_right]
  | topSide hc hx hy hy' =>
    simp [fold,hc,hx,hy,hy']

theorem fold_respects_identifications {p q : TilePoint} (h : tilingSetoid.r p q) :
    fold p = fold q := by
  change Relation.EqvGen EdgeGluing p q at h
  induction h with
  | rel _ _ h => exact fold_respects_edges h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem has_normal_representative (p : TilePoint) :
    ∃ q : TilePoint, tilingSetoid.r p q ∧ (q.x:ℝ) < 1 ∧ (q.y:ℝ) < 1 := by
  obtain ⟨m, hm, hmx⟩ : ∃ m : TilePoint, tilingSetoid.r p m ∧ (m.x:ℝ) < 1 := by
    by_cases hx : p.x = 1
    · let m := place (p.col+1) 0 p.y
      exact ⟨m, Relation.EqvGen.rel _ _ (EdgeGluing.rightSide p m (by simp [m]) hx
        (by simp [m]) (by simp [m])), by simp [m]⟩
    · exact ⟨p, Relation.EqvGen.refl p, lt_of_le_of_ne p.x.property.2
        (fun he => hx (Subtype.ext he))⟩
  by_cases hy : m.y = 1
  · let q := place m.col m.x 0
    exact ⟨q, Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.rel _ _
      (EdgeGluing.topSide m q (by simp [q]) (by simp [q]) hy (by simp [q]))),
      by simpa [q] using hmx, by simp [q]⟩
  · exact ⟨m, hm, hmx, lt_of_le_of_ne m.y.property.2 (fun he => hy (Subtype.ext he))⟩

private local instance fourPositive : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private theorem normal_points_identified {p q : TilePoint}
    (hpx : (p.x : ℝ) < 1) (hpy : (p.y : ℝ) < 1)
    (hqx : (q.x : ℝ) < 1) (hqy : (q.y : ℝ) < 1) (heq : fold p = fold q) : EdgeGluing p q := by
  have hinterval (w : TilePoint) (hx : (w.x:ℝ) < 1) :
      (w.col.val:ℝ) + w.x ∈ Ico (0:ℝ) (0+4) := by
    have hc : (w.col.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ w.col.isLt
    exact ⟨add_nonneg (by positivity) w.x.property.1, by linarith⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hinterval p hpx) (hinterval q hqx)).mp
    (congrArg Prod.fst heq)
  have hc : p.col = q.col := by
    by_contra h
    rcases lt_or_gt_of_ne h with hpq | hqp
    · have hl : (p.col.val:ℝ)+1 ≤ q.col.val := by exact_mod_cast Nat.succ_le_of_lt hpq
      linarith [q.x.property.1]
    · have hl : (q.col.val:ℝ)+1 ≤ p.col.val := by exact_mod_cast Nat.succ_le_of_lt hqp
      linarith [p.x.property.1]
  rw [hc] at he
  have hy (w : TilePoint) (hw : (w.y:ℝ)<1) : (w.y:ℝ) ∈ Ico (0:ℝ) (0+1) :=
    ⟨w.y.property.1, by simpa using hw⟩
  exact .diagonal p q hc (Subtype.ext (add_left_cancel he))
    (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hy p hpy) (hy q hqy)).mp
      (congrArg Prod.snd heq)))

/-- The periods identify exactly the points glued by the three kinds of side pairings. -/
theorem same_torus_point_iff (p q : TilePoint) : fold p = fold q ↔ tilingSetoid.r p q := by
  constructor
  · intro he
    obtain ⟨a,ha,hax,hay⟩ := has_normal_representative p
    obtain ⟨b,hb,hbx,hby⟩ := has_normal_representative q
    have eq := (fold_respects_identifications ha).symm.trans
      (he.trans (fold_respects_identifications hb))
    exact tilingSetoid.trans ha (tilingSetoid.trans
      (Relation.EqvGen.rel _ _ (normal_points_identified hax hay hbx hby eq))
      (tilingSetoid.symm hb))
  · exact fold_respects_identifications

theorem fold_surjective : Surjective fold := by
  rintro ⟨a,b⟩
  let u := AddCircle.equivIco (4:ℝ) 0 a
  let v := AddCircle.equivIco (1:ℝ) 0 b
  let c : Fin 4 := ⟨⌊(u:ℝ)⌋₊, (Nat.floor_lt u.property.1).mpr (by simpa using u.property.2)⟩
  let x : unitInterval := ⟨(u:ℝ)-(c.val:ℝ),
    by simpa [c] using sub_nonneg.mpr (Nat.floor_le u.property.1),
    by have := Nat.lt_floor_add_one (u:ℝ); change _ - (⌊(u:ℝ)⌋₊:ℝ) ≤ 1; linarith⟩
  let y : unitInterval := ⟨v.val,v.property.1,by simpa using v.property.2.le⟩
  refine ⟨place c x y, Prod.ext ?_ ?_⟩
  · change (↑(((place c x y).col.val:ℝ)+(place c x y).x) : AddCircle (4:ℝ)) = a
    rw [place_col, place_x]
    change (↑((c.val:ℝ) + ((u:ℝ)-(c.val:ℝ))) : AddCircle (4:ℝ)) = a
    rw [add_sub_cancel]
    exact AddCircle.coe_equivIco
  · change (↑((place c x y).y:ℝ) : AddCircle (1:ℝ)) = b
    rw [place_y]
    exact AddCircle.coe_equivIco

/-- Glue the eight closed triangles along their edges. The quotient is the
actual flat torus, including all its edges and vertices. -/
def cuspSectionHomeomorph : CuspSection ≃ₜ FlatTorus := by
  let f : CuspSection → FlatTorus :=
    Quotient.lift fold (fun _ _ h => fold_respects_identifications h)
  have hi : Injective f := by
    intro a b
    induction a using Quotient.inductionOn with | _ p =>
      induction b using Quotient.inductionOn with | _ q =>
        exact fun h => Quotient.sound ((same_torus_point_iff p q).mp h)
  have hs : Surjective f := by
    intro y
    obtain ⟨p, hp⟩ := fold_surjective y
    exact ⟨Quotient.mk _ p, hp⟩
  have hcol : Continuous (fun p : TilePoint => (p.col.val : ℝ)) :=
    (continuous_of_discreteTopology : Continuous (fun c : Fin 4 => (c.val:ℝ))).comp
      (continuous_fst.comp continuous_subtype_val)
  have hf : Continuous f := by
    apply continuous_quot_lift
    exact ((AddCircle.continuous_mk' (4:ℝ)).comp
      (hcol.add (by unfold TilePoint.x; fun_prop))).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp (by unfold TilePoint.y; fun_prop))
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) hf

@[simp] theorem cuspSectionHomeomorph_mk (p : TilePoint) :
    cuspSectionHomeomorph (Quotient.mk _ p) = fold p := rfl

end RicciFlow.Geometrization.FigureEight

/-! # The shortest translations on the figure-eight cusp

Develop the eight corner triangles as unit equilateral triangles in the complex
plane. In the resulting lattice a primitive short direction is ω = (1+i√3)/2,
and 4-2ω is the perpendicular primitive direction. These results concern the
horospherical flat metric, measured in units of the triangle side.
-/

noncomputable section
namespace RicciFlow.Geometrization.FigureEight.Lattice

def omega : ℂ := ⟨1/2,Real.sqrt 3/2⟩

def translation (m n : ℤ) : ℂ := 4 * (m : ℂ) + (n : ℂ) * omega

private theorem sqrt_three_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem shape_relations : omega^2 - omega + 1 = 0 ∧ omega^6 = 1 ∧ ‖omega‖ = 1 := by
  have h : omega ^ 2 - omega + 1 = 0 := by
    apply Complex.ext <;>
      simp [pow_two, omega, Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt_three_sq]
  refine ⟨h, ?_, ?_⟩
  · linear_combination (omega^4 + omega^3 - omega - 1) * h
  · rw [Complex.norm_def]
    have hs : Complex.normSq omega = 1 := by
      rw [Complex.normSq_apply]
      change (1/2:ℝ)*(1/2) + (Real.sqrt 3/2)*(Real.sqrt 3/2) = 1
      nlinarith [sqrt_three_sq]
    rw [hs, Real.sqrt_one]

/-- The exact squared length for every lattice translation, including long
slopes. The two squares come from perpendicular rectangular directions. -/
theorem squared_length (m n : ℤ) :
    ‖translation m n‖ ^ 2 = ((n:ℝ) + 2*m)^2 + 12*(m:ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [translation, omega, Complex.mul_re, Complex.mul_im]
  nlinarith [show (n:ℝ)^2 * (Real.sqrt 3)^2 = (n:ℝ)^2 * 3 by rw [sqrt_three_sq]]

/-- In the Euclidean cusp plane the shortest nonzero translations are exactly
the two orientations of ω. -/
theorem shortest_translations (m n : ℤ) (hnonzero : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ ‖translation m n‖ ∧ (‖translation m n‖ = 1 ↔ m = 0 ∧ (n = 1 ∨ n = -1)) := by
  have h := squared_length m n
  have hlen := norm_nonneg (translation m n)
  by_cases hm : m = 0
  · subst m
    have hn : n ≠ 0 := hnonzero.resolve_left (by simp)
    have hd : (1:ℤ) ≤ n^2 := by nlinarith [sq_pos_of_ne_zero hn]
    have hd' : (1:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hd
    simp only [Int.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro he
      have he' : n^2 = (1:ℤ) := by exact_mod_cast (show (n:ℝ)^2 = 1 by nlinarith)
      have hx : (n-1)*(n+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx with hk | hk
      · exact ⟨rfl, Or.inl (by omega)⟩
      · exact ⟨rfl, Or.inr (by omega)⟩
    · rintro ⟨_, rfl | rfl⟩ <;> norm_num at h <;> rcases h with h | h <;> linarith
  · have hm' : (1:ℤ) ≤ m^2 := by nlinarith [sq_pos_of_ne_zero hm]
    have hlarge : 12 ≤ ‖translation m n‖ ^ 2 := by
      have hm'' : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hm'
      nlinarith [sq_nonneg ((n:ℝ) + 2*m)]
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro hf
      nlinarith
    · rintro ⟨hzero,_⟩
      exact (hm hzero).elim

/-- Among translations independent of the short direction, the two shortest
ones are ±(4−2ω), perpendicular to ω and of length 2√3. -/
theorem shortest_independent (m n : ℤ) (hm : m ≠ 0) :
    2 * Real.sqrt 3 ≤ ‖translation m n‖ ∧
      (‖translation m n‖ = 2 * Real.sqrt 3 ↔
        (m = 1 ∧ n = -2) ∨ (m = -1 ∧ n = 2)) := by
  have h := squared_length m n
  have hlen := norm_nonneg (translation m n)
  have hroot := Real.sqrt_nonneg (3:ℝ)
  have hm' : (1:ℤ) ≤ m^2 := by nlinarith [sq_pos_of_ne_zero hm]
  have hm'' : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hm'
  have hsmall : 12 ≤ ‖translation m n‖ ^ 2 := by nlinarith [sq_nonneg ((n:ℝ)+2*m)]
  refine ⟨by nlinarith [sqrt_three_sq], ?_⟩
  constructor
  · intro he
    have hsq : ‖translation m n‖ ^ 2 = 12 := by rw [he]; nlinarith [sqrt_three_sq]
    have hlin : (n:ℝ)+2*m = 0 := by nlinarith [sq_nonneg ((n:ℝ)+2*m)]
    have hnm : n + 2*m = 0 := by exact_mod_cast hlin
    have hone : (m:ℝ)^2 = 1 := by rw [hlin] at h; nlinarith
    have hon : m^2 = (1:ℤ) := by exact_mod_cast hone
    have hz : (m-1)*(m+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hpos | hneg
    · left; constructor <;> omega
    · right; constructor <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num at h <;> nlinarith [sqrt_three_sq]

end RicciFlow.Geometrization.FigureEight.Lattice

/-! # The torus glued by the original face maps of the two ideal tetrahedra

Start with the eight horospherical triangles indexed as in the face table.
A face identification is the affine map of the entire side determined by its
two labelled ends. Glue precisely these sides, including their vertices.
-/

noncomputable section
namespace RicciFlow.Geometrization.FigureEight
open Incidence

private def along (a b : ℤ) (t : unitInterval) : ℝ := (1 - (t : ℝ)) * a + t * b

private theorem along_reverse (a b : ℤ) (t : unitInterval) :
    along b a t = along a b (unitInterval.symm t) := by
  simp only [along, unitInterval.coe_symm_eq]
  ring

/-- A pair of actual points on the A and B triangles at the same affine parameter. -/
structure OnSide (s : PairedSide) (p q : TilePoint) (t : unitInterval) : Prop where
  lower_tile : p.upper = false
  upper_tile : q.upper = true
  lower_col : p.col = s.lowerCol
  upper_col : q.col = s.upperCol
  lower_x : (p.x : ℝ) = along s.lowerStart.1 s.lowerFinish.1 t
  lower_y : (p.y : ℝ) = along s.lowerStart.2 s.lowerFinish.2 t
  upper_x : (q.x : ℝ) = along s.upperStart.1 s.upperFinish.1 t
  upper_y : (q.y : ℝ) = along s.upperStart.2 s.upperFinish.2 t

private theorem OnSide.unreverse {s : PairedSide} {p q : TilePoint} {t : unitInterval}
    (h : OnSide s.reverse p q t) : OnSide s p q (unitInterval.symm t) :=
  ⟨h.lower_tile, h.upper_tile, h.lower_col, h.upper_col,
    h.lower_x.trans (along_reverse _ _ _), h.lower_y.trans (along_reverse _ _ _),
    h.upper_x.trans (along_reverse _ _ _), h.upper_y.trans (along_reverse _ _ _)⟩

/-- Face gluing on the cusp, expressed solely through the paired faces and
their labelled endpoints. The quotient uses the equivalence relation it generates. -/
def CuspFacePair (p q : TilePoint) : Prop :=
  ∃ v f a b : V, Distinct v f a b ∧ ∃ t, OnSide (faceSide v f a b) p q t

private theorem face_pair_iff {p q : TilePoint} :
    CuspFacePair p q ↔ ∃ (c : V) (k : Fin 3) (t : unitInterval),
      OnSide (stripSide c k false) p q t := by
  constructor
  · rintro ⟨v,f,a,b,hd,t,h⟩
    obtain ⟨k,rev,he⟩ := face_and_strip_pairings_agree.1 v f a b hd
    rw [he] at h
    cases rev with
    | false => exact ⟨_,k,t,h⟩
    | true => exact ⟨_,k,_,h.unreverse⟩
  · rintro ⟨c,k,t,h⟩
    obtain ⟨v,f,a,b,hd,he⟩ := face_and_strip_pairings_agree.2 c k false
    exact ⟨v,f,a,b,hd,t,he.symm ▸ h⟩

def cuspFaceSetoid : Setoid TilePoint := Relation.EqvGen.setoid CuspFacePair

private theorem strip_diagonal (p q : TilePoint) (hp : p.upper = false) (hq : q.upper = true)
    (hc : p.col = q.col) (hx : p.x = q.x) (hy : p.y = q.y)
    (hs : (p.x : ℝ) + p.y = 1) : cuspFaceSetoid.r p q := by
  apply Relation.EqvGen.rel _ _ (face_pair_iff.mpr ⟨p.col,0,p.y,?_⟩)
  constructor
  · exact hp
  · exact hq
  · rfl
  · exact hc.symm
  · simp [stripSide, along]; linarith
  · simp [stripSide, along]
  · rw [← hx]; simp [stripSide, along]; linarith
  · rw [← hy]; simp [stripSide, along]

private theorem same_position {p q : TilePoint} (hc : p.col = q.col)
    (hx : p.x = q.x) (hy : p.y = q.y) : cuspFaceSetoid.r p q := by
  by_cases h : p.upper = q.upper
  · have hpq : p = q := Subtype.ext (Prod.ext hc (Prod.ext h (Prod.ext hx hy)))
    subst q
    exact cuspFaceSetoid.refl p
  have hs := TilePoint.shared_diagonal p q h hx hy
  cases hp : p.upper <;> cases hq : q.upper
  · exact (h (hp.trans hq.symm)).elim
  · exact strip_diagonal p q hp hq hc hx hy hs
  · exact cuspFaceSetoid.symm (strip_diagonal q p hq hp hc.symm hx.symm hy.symm
      (by simpa only [← hx, ← hy] using hs))
  · exact (h (hp.trans hq.symm)).elim

private def lower (c : V) (a b : unitInterval) (h : (a : ℝ) + b ≤ 1) : TilePoint :=
  ⟨(c,false,a,b),Or.inl ⟨rfl,h⟩⟩

private def upper (c : V) (a b : unitInterval) (h : 1 ≤ (a : ℝ) + b) : TilePoint :=
  ⟨(c,true,a,b),Or.inr ⟨rfl,h⟩⟩

private theorem right_pair (c : V) (y : unitInterval) :
    let p := upper c 1 y (by simpa using y.property.1)
    let q := lower (c+1) 0 y (by simpa using y.property.2)
    cuspFaceSetoid.r p q := by
  dsimp only
  apply cuspFaceSetoid.symm
  apply Relation.EqvGen.rel _ _ (face_pair_iff.mpr ⟨c+1,1,y,?_⟩)
  constructor <;> simp [upper,lower,TilePoint.upper,TilePoint.x,TilePoint.y,TilePoint.col,
    stripSide,along]

private theorem top_pair (c : V) (x : unitInterval) :
    let p := upper c x 1 (by simpa using x.property.1)
    let q := lower c x 0 (by simpa using x.property.2)
    cuspFaceSetoid.r p q := by
  dsimp only
  apply cuspFaceSetoid.symm
  apply Relation.EqvGen.rel _ _ (face_pair_iff.mpr ⟨c,2,x,?_⟩)
  constructor <;> simp [upper,lower,TilePoint.upper,TilePoint.x,TilePoint.y,TilePoint.col,
    stripSide,along]

private theorem tiling_edge_is_face_identification {p q : TilePoint} (h : EdgeGluing p q) :
    cuspFaceSetoid.r p q := by
  cases h with
  | diagonal hc hx hy => exact same_position hc hx hy
  | rightSide hc hx hx' hy =>
    let a := upper p.col 1 p.y (by simpa using p.y.property.1)
    let b := lower (p.col+1) 0 p.y (by simpa using p.y.property.2)
    have ha : cuspFaceSetoid.r p a := same_position rfl hx rfl
    have hb : cuspFaceSetoid.r b q := same_position hc.symm hx'.symm hy
    exact cuspFaceSetoid.trans ha (cuspFaceSetoid.trans (right_pair p.col p.y) hb)
  | topSide hc hx hy hy' =>
    let a := upper p.col p.x 1 (by simpa using p.x.property.1)
    let b := lower p.col p.x 0 (by simpa using p.x.property.2)
    have ha : cuspFaceSetoid.r p a := same_position rfl rfl hy
    have hb : cuspFaceSetoid.r b q := same_position hc hx hy'.symm
    exact cuspFaceSetoid.trans ha (cuspFaceSetoid.trans (top_pair p.col p.x) hb)

private theorem face_identification_in_tiling {p q : TilePoint} (h : CuspFacePair p q) :
    tilingSetoid.r p q := by
  obtain ⟨c,k,t,hp,hq,hc,hd,px,py,qx,qy⟩ := face_pair_iff.mp h
  fin_cases k
  · have hx : (p.x : ℝ) = q.x := px.trans qx.symm
    have hy : (p.y : ℝ) = q.y := py.trans qy.symm
    exact Relation.EqvGen.rel _ _ (.diagonal p q (hc.trans hd.symm)
      (Subtype.ext hx) (Subtype.ext hy))
  · have hleft : p.x = 0 := by simpa [stripSide,along] using px
    have hright : q.x = 1 := by simpa [stripSide,along] using qx
    have hy : (q.y : ℝ) = p.y := qy.trans py.symm
    have hc' : p.col = c := hc
    have hd' : q.col = c-1 := hd
    exact tilingSetoid.symm (Relation.EqvGen.rel _ _ (.rightSide q p
      (by simp [hc',hd']) hright hleft (Subtype.ext hy)))
  · have hbottom : p.y = 0 := by simpa [stripSide,along] using py
    have htop : q.y = 1 := by simpa [stripSide,along] using qy
    have hx : (q.x : ℝ) = p.x := qx.trans px.symm
    exact tilingSetoid.symm (Relation.EqvGen.rel _ _ (.topSide q p
      (hd.trans hc.symm) (Subtype.ext hx) htop hbottom))

/-- Two points agree after the original tetrahedron face identifications exactly
when they agree in the developed torus of periods (4,0) and (0,1). -/
theorem face_quotient_identifies_exactly (p q : TilePoint) :
    cuspFaceSetoid.r p q ↔ fold p = fold q := by
  rw [same_torus_point_iff]
  constructor
  · intro h
    change Relation.EqvGen CuspFacePair p q at h
    induction h with
    | rel _ _ h => exact face_identification_in_tiling h
    | refl a => exact tilingSetoid.refl a
    | symm _ _ _ ih => exact tilingSetoid.symm ih
    | trans _ _ _ _ _ ha hb => exact tilingSetoid.trans ha hb
  · intro h
    change Relation.EqvGen EdgeGluing p q at h
    induction h with
    | rel _ _ h => exact tiling_edge_is_face_identification h
    | refl a => exact cuspFaceSetoid.refl a
    | symm _ _ _ ih => exact cuspFaceSetoid.symm ih
    | trans _ _ _ _ _ ha hb => exact cuspFaceSetoid.trans ha hb

/-- The actual eight cusp triangles, glued by the four tetrahedron face
maps, have quotient homeomorphic to the two-period torus. -/
def figureEightCuspHomeomorph : Quotient cuspFaceSetoid ≃ₜ FlatTorus :=
  (Homeomorph.Quotient.congrRight fun p q =>
    (face_quotient_identifies_exactly p q).trans (same_torus_point_iff p q)).trans
      cuspSectionHomeomorph

end RicciFlow.Geometrization.FigureEight

/-! # The Euclidean plane covers the actual eight-triangle cusp torus

Write a point as x+yω. Reduce x modulo four and y modulo one. Undoing the
homeomorphism from the face-pairing quotient gives the covering projection.
Its fibers are the orbits of actual translations by 4m+nω in the complex plane.
-/

noncomputable section
open Set Function Filter Topology
namespace RicciFlow.Geometrization.FigureEight
open _root_.RicciFlow.Geometrization.FigureEight.Lattice

/-- Convert between the complex plane and coefficient pairs in the equilateral basis. -/
def obliqueCoordinates : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re - z.im / Real.sqrt 3, 2*z.im / Real.sqrt 3)
  invFun q := ⟨q.1+q.2/2, q.2*Real.sqrt 3/2⟩
  left_inv z := by
    apply Complex.ext <;> dsimp
    all_goals field_simp
    all_goals ring
  right_inv q := by
    apply Prod.ext <;> dsimp
    all_goals field_simp
    all_goals ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.add (continuous_snd.div_const 2)).prodMk
        ((continuous_snd.mul continuous_const).div_const 2))

private def reduceCoordinates : ℝ × ℝ → FlatTorus :=
  Prod.map ((↑) : ℝ → AddCircle (4:ℝ)) ((↑) : ℝ → AddCircle (1:ℝ))

/-- The projection to the actual quotient glued by the four face maps. -/
def planeProjection : ℂ → Quotient cuspFaceSetoid :=
  figureEightCuspHomeomorph.symm ∘ reduceCoordinates ∘ obliqueCoordinates

private theorem period_eq {p x y : ℝ} :
    (↑x : AddCircle p) = ↑y ↔ ∃ m : ℤ, x-y = (m:ℝ)*p := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  exact exists_congr fun _ => eq_comm

theorem coordinates_translate (z : ℂ) (m n : ℤ) :
    obliqueCoordinates (z + translation m n) =
      ((obliqueCoordinates z).1 + 4*(m:ℝ), (obliqueCoordinates z).2 + n) := by
  have re (w : ℂ) : (obliqueCoordinates w).1 = w.re - w.im / Real.sqrt 3 := rfl
  have im (w : ℂ) : (obliqueCoordinates w).2 = 2*w.im / Real.sqrt 3 := rfl
  apply Prod.ext
  · rw [re, re z]
    simp [translation, omega, Complex.mul_re, Complex.mul_im]
    field_simp
    ring
  · rw [im, im z]
    simp [translation, omega, Complex.mul_im]
    field_simp

/-- A closed path on the torus lifts between points differing by precisely
one of these lattice vectors. Here equality of fibers is proved on the
original side-pairing quotient of the eight triangles. -/
theorem plane_fibers (z w : ℂ) :
    planeProjection z = planeProjection w ↔ ∃ m n : ℤ, z = w + translation m n := by
  change figureEightCuspHomeomorph.symm _ = figureEightCuspHomeomorph.symm _ ↔ _
  rw [figureEightCuspHomeomorph.symm.injective.eq_iff, Prod.ext_iff]
  change ((↑(obliqueCoordinates z).1 : AddCircle (4:ℝ)) = ↑(obliqueCoordinates w).1 ∧
    (↑(obliqueCoordinates z).2 : AddCircle (1:ℝ)) = ↑(obliqueCoordinates w).2) ↔ _
  rw [period_eq,period_eq]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    refine ⟨m,n, obliqueCoordinates.injective (Prod.ext ?_ ?_)⟩ <;>
      rw [coordinates_translate] <;> dsimp <;> linarith
  · rintro ⟨m,n,rfl⟩
    rw [coordinates_translate]
    exact ⟨⟨m,by dsimp; ring⟩,⟨n,by dsimp; ring⟩⟩

/-- The labelled period group acts by translations in the developed cusp plane. -/
private instance latticeAction : AddAction (ℤ × ℤ) ℂ where
  vadd m z := z + translation m.1 m.2
  zero_vadd z := by
    change z + translation 0 0 = z
    simp [translation]
  add_vadd a b z := by
    change z + translation (a.1+b.1) (a.2+b.2) = z + translation b.1 b.2 + translation a.1 a.2
    simp [translation,add_mul,mul_add]
    ring

/-- The lattice gives a covering because it is exactly transitive on each
fiber and distinct translates of any open radius-½ ball are disjoint. -/
theorem lattice_quotient_cover : IsAddQuotientCoveringMap planeProjection (ℤ × ℤ) := by
  have hopen : IsOpenQuotientMap reduceCoordinates :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  refine { toIsQuotientMap := figureEightCuspHomeomorph.symm.isQuotientMap.comp
             (hopen.isQuotientMap.comp obliqueCoordinates.isQuotientMap),
           continuous_const_vadd := fun g => continuous_id.add continuous_const,
           apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · intro z w
    rw [plane_fibers]
    constructor
    · rintro ⟨m,n,rfl⟩
      exact ⟨(m,n),rfl⟩
    · rintro ⟨⟨m,n⟩,rfl⟩
      exact ⟨m,n,rfl⟩
  · rintro z
    refine ⟨Metric.ball z (1/2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
    rintro ⟨m,n⟩ ⟨y,⟨x,hx,rfl⟩,hy⟩
    change dist (x + translation m n) z < 1/2 at hy
    change dist x z < 1/2 at hx
    have hsmall : ‖translation m n‖ < 1 := by
      have h := dist_triangle_right (x + translation m n) x z
      rw [dist_eq_norm, add_sub_cancel_left] at h
      linarith
    by_contra h
    have hn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra! h'
      exact h (Prod.ext h'.1 h'.2)
    exact (not_lt_of_ge (shortest_translations m n hn).1) hsmall

theorem plane_is_covering : IsCoveringMap planeProjection := by
  exact lattice_quotient_cover.isCoveringMap

/-- Winding numbers for loops on the actual triangle quotient, read by lifting
to the developed plane from z. The two orders agree because translations commute. -/
def winding (z : ℂ) :
    FundamentalGroup (Quotient cuspFaceSetoid) (planeProjection z) ≃* Multiplicative (ℤ × ℤ) :=
  (lattice_quotient_cover.fundamentalGroupEquiv ⟨z,rfl⟩).trans MulOpposite.opMulEquiv.symm

private theorem projection_translate (z : ℂ) (m n : ℤ) :
    planeProjection (z + translation m n) = planeProjection z :=
  (plane_fibers _ _).mpr ⟨m,n,rfl⟩

/-- Project the straight segment from z to z+4m+nω. Its endpoints agree on the torus. -/
def slopeLoop (z : ℂ) (m n : ℤ) : Path (planeProjection z) (planeProjection z) :=
  ((Path.segment z (z + translation m n)).map plane_is_covering.continuous).cast
    rfl (projection_translate z m n).symm

/-- The loop drawn with the two specified periods has exactly those winding numbers. -/
theorem winding_of_slope_loop (z : ℂ) (m n : ℤ) :
    winding z (FundamentalGroup.fromPath ⟦slopeLoop z m n⟧) = Multiplicative.ofAdd (m,n) := by
  let e : planeProjection ⁻¹' {planeProjection z} := ⟨z,rfl⟩
  let y : planeProjection ⁻¹' {planeProjection z} := ⟨z+translation m n,projection_translate z m n⟩
  have hmon : plane_is_covering.monodromy ⟦slopeLoop z m n⟧ e = y := by
    apply plane_is_covering.monodromy_eq_of_map_eq (Γ := ⟦Path.segment z (z+translation m n)⟧)
    rfl
  apply MulOpposite.op_injective
  change lattice_quotient_cover.fundamentalGroupToMulOpposite e
    (FundamentalGroup.fromPath ⟦slopeLoop z m n⟧) = _
  apply lattice_quotient_cover.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  exact (congrArg Subtype.val hmon).symm

/-- A projected straight slope contracts exactly when both winding numbers vanish. -/
theorem contractible_slope_iff (z : ℂ) (m n : ℤ) :
    FundamentalGroup.fromPath ⟦slopeLoop z m n⟧ = 1 ↔ m = 0 ∧ n = 0 := by
  rw [← (winding z).injective.eq_iff, winding_of_slope_loop, map_one]
  exact Prod.ext_iff

/-- The cusp obtained from these face pairings is a torus, with a covering
by the developed plane and with the identified pairs given by the period lattice. -/
theorem figure_eight_cusp :
    Nonempty (Quotient cuspFaceSetoid ≃ₜ FlatTorus) ∧ IsCoveringMap planeProjection ∧
      ∀ z w, planeProjection z = planeProjection w ↔
        ∃ m n : ℤ, z = w + translation m n := by
  exact ⟨⟨figureEightCuspHomeomorph⟩,plane_is_covering,plane_fibers⟩

end RicciFlow.Geometrization.FigureEight

open RicciFlow.Geometrization.FigureEight
#print axioms Incidence.paired_faces_are_inverse
#print axioms Incidence.six_sectors_per_edge
#print axioms Incidence.all_corners_reached
#print axioms Incidence.paired_cusp_sides_translate
#print axioms Incidence.both_periods_occur
#print axioms Incidence.face_and_strip_pairings_agree
#print axioms same_torus_point_iff
#print axioms cuspSectionHomeomorph
#print axioms Lattice.shape_relations
#print axioms Lattice.squared_length
#print axioms Lattice.shortest_translations
#print axioms Lattice.shortest_independent
#print axioms face_quotient_identifies_exactly
#print axioms figureEightCuspHomeomorph
#print axioms plane_fibers
#print axioms lattice_quotient_cover
#print axioms plane_is_covering
#print axioms winding
#print axioms winding_of_slope_loop
#print axioms contractible_slope_iff
#print axioms figure_eight_cusp
