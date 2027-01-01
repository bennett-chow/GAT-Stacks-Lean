import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-! # The integer Heisenberg group acting on the standard Nil metric -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Metric
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates

@[ext] structure Lattice where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

instance : Mul Lattice := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩⟩
instance : One Lattice := ⟨⟨0,0,0⟩⟩
instance : Inv Lattice := ⟨fun a => ⟨-a.x,-a.y,-a.z+a.x*a.y⟩⟩
@[simp] theorem mx (a b : Lattice) : (a*b).x = a.x+b.x := rfl
@[simp] theorem my (a b : Lattice) : (a*b).y = a.y+b.y := rfl
@[simp] theorem mz (a b : Lattice) : (a*b).z = a.z+b.z+a.x*b.y := rfl
@[simp] theorem ix (a : Lattice) : a⁻¹.x = -a.x := rfl
@[simp] theorem iy (a : Lattice) : a⁻¹.y = -a.y := rfl
@[simp] theorem iz (a : Lattice) : a⁻¹.z = -a.z+a.x*a.y := rfl
@[simp] theorem ox : (1 : Lattice).x = 0 := rfl
@[simp] theorem oy : (1 : Lattice).y = 0 := rfl
@[simp] theorem oz : (1 : Lattice).z = 0 := rfl
instance : Group Lattice := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [mx,my,mz] <;> ring)
  (fun a => by ext <;> simp)
  (fun a => by ext <;> simp)

def horizontalX : Lattice := ⟨1,0,0⟩
def horizontalY : Lattice := ⟨0,1,0⟩
def vertical (n : ℤ) : Lattice := ⟨0,0,n⟩

/-- Applying the two horizontal generators in opposite orders differs by
exactly one positive turn in the fiber. -/
theorem commutator_is_one_turn :
    horizontalX * horizontalY * horizontalX⁻¹ * horizontalY⁻¹ = vertical 1 ∧
    horizontalY * horizontalX ≠ horizontalX * horizontalY := by decide

theorem vertical_central (n : ℤ) (a : Lattice) : vertical n * a = a * vertical n := by
  ext <;> simp [vertical,add_comm]

def point (x y z : ℝ) : E := WithLp.toLp 2 ![x,y,z]

def translate (a : Lattice) (p : E) : E :=
  point (a.x+p 0) (a.y+p 1) (a.z+p 2+a.x*p 1)
@[simp] theorem translate_x (a : Lattice) (p : E) : translate a p 0 = a.x+p 0 := rfl
@[simp] theorem translate_y (a : Lattice) (p : E) : translate a p 1 = a.y+p 1 := rfl
@[simp] theorem translate_z (a : Lattice) (p : E) : translate a p 2 = a.z+p 2+a.x*p 1 := rfl

instance : MulAction Lattice E where
  smul := translate
  one_smul p := by
    change translate 1 p = p
    ext i; fin_cases i <;> simp
  mul_smul a b p := by
    change translate (a*b) p = translate a (translate b p)
    ext i; fin_cases i <;> simp [translate,point] <;> ring

private theorem act_eq_shift (a : Lattice) : translate a =
    coordinateShift .nil 0 (point a.x a.y a.z) := by
  funext p
  ext i; fin_cases i <;> simp [translate,point,coordinateShift,coordinateShiftLinear]; ring

instance : ContinuousConstSMul Lattice E :=
  ⟨fun a => by change Continuous (translate a); rw [act_eq_shift]; exact (coordinateShift_contDiff _ _ _).continuous⟩
instance : ContMDiffConstSMul (𝓡 3) ∞ Lattice E :=
  ⟨fun a => by change ContMDiff _ _ _ (translate a); rw [act_eq_shift]; exact (coordinateShift_contDiff _ _ _).contMDiff⟩

theorem free_action (a : Lattice) (p : E) (eq : a • p = p) : a = 1 := by
  change translate a p = p at eq
  have hx : a.x = 0 := by exact_mod_cast (add_eq_right.mp (congrArg (fun z : E => z 0) eq) : (a.x : ℝ) = 0)
  have hy : a.y = 0 := by exact_mod_cast (add_eq_right.mp (congrArg (fun z : E => z 1) eq) : (a.y : ℝ) = 0)
  have hz := congrArg (fun z : E => z 2) eq
  simp only [translate_z,hx,Int.cast_zero,zero_mul,add_zero,add_eq_right,Int.cast_eq_zero] at hz
  exact Lattice.ext hx hy hz

instance : IsCancelSMul Lattice E := isCancelSMul_of_free free_action

private theorem in_integer_interval {c : ℤ} {B : ℝ} (hc : |(c : ℝ)| ≤ B) :
    c ∈ Icc (-⌈B⌉) ⌈B⌉ := by
  have h := abs_le.mp (hc.trans (Int.le_ceil B))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

/-- If a translate of a compact box meets a second fixed compact box,
the two horizontal integer shifts are bounded, and then so is the shear
contribution to the vertical integer shift. -/
instance lattice_proper : ProperlyDiscontinuousSMul Lattice E where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨R,bound⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall (0 : E)
    let B := R+R
    let C := B+B*R
    refine ((((finite_Icc (-⌈B⌉) ⌈B⌉).prod (finite_Icc (-⌈B⌉) ⌈B⌉)).prod
      (finite_Icc (-⌈C⌉) ⌈C⌉)).image (fun q : (ℤ × ℤ) × ℤ => Lattice.mk q.1.1 q.1.2 q.2)).subset ?_
    rintro a ⟨_,⟨p,hp,rfl⟩,hL⟩
    let q := translate a p
    have coords (u : E) (hu : u ∈ K ∪ L) (i : Fin 3) : |u i| ≤ R :=
      (PiLp.norm_apply_le u i).trans (mem_closedBall_zero_iff.mp (bound hu))
    have pbd := coords p (Or.inl hp)
    have qbd := coords q (Or.inr hL)
    have diff (i : Fin 3) : |q i - p i| ≤ B :=
      (abs_sub _ _).trans (add_le_add (qbd i) (pbd i))
    have ax : |(a.x : ℝ)| ≤ B := by simpa [q] using diff 0
    have ay : |(a.y : ℝ)| ≤ B := by simpa [q] using diff 1
    have dz : (a.z : ℝ) = (q 2-p 2) - a.x*p 1 := by simp [q]; ring
    have az : |(a.z : ℝ)| ≤ C := by
      rw [dz]
      exact (abs_sub _ _).trans (add_le_add (diff 2) ((abs_mul _ _).le.trans
        (mul_le_mul ax (pbd 1) (abs_nonneg _) ((abs_nonneg _).trans ax))))
    exact ⟨((a.x,a.y),a.z),⟨⟨in_integer_interval ax,in_integer_interval ay⟩,in_integer_interval az⟩,rfl⟩

theorem isometric_translations (a : Lattice) :
    Diffeomorph.pullbackMetric (coordinateModelMetric .nil)
      (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) a) = coordinateModelMetric .nil := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetric_inner]
  change (coordinateModelMetric .nil).inner (translate a p) (mfderiv (𝓡 3) (𝓡 3) (translate a) p v)
    (mfderiv (𝓡 3) (𝓡 3) (translate a) p w) = _
  rw [act_eq_shift,mfderiv_eq_fderiv,(coordinateShift_hasFDerivAt _ _ _ _).fderiv]
  change coordinateBilinear .nil _ (coordinateShiftLinear .nil 0 _ v)
    (coordinateShiftLinear .nil 0 _ w) = coordinateBilinear .nil p v w
  exact (coordinateBilinear_apply _ _ _ _).trans
    ((coordinateShift_preserves_inner _ _ _ _ _ _).trans (coordinateBilinear_apply _ _ _ _).symm)

end RicciFlowStacksProject.NilExample
end

/-! # A closed Nil quotient and its circle fibers over the torus -/
noncomputable section
open DifferentialGeometry GC.Geometry Set
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
abbrev Q := MulAction.orbitRel.Quotient Lattice E
abbrev T := AddCircle (1 : ℝ)
def project : E → Q := Quotient.mk''

theorem projection_cover : IsQuotientCoveringMap project Lattice :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private theorem same_projection (a : Lattice) (p : E) : project (translate a p) = project p :=
  MulAction.orbitRel.Quotient.quotient_smul_eq (g := a) (a := p)

private def reduction (p : E) : Lattice :=
  ⟨-⌊p 0⌋,-⌊p 1⌋,-⌊p 2 - (⌊p 0⌋ : ℝ)*p 1⌋⟩

/-- Every orbit meets the half-open unit cube; the shear by the first
integer shift must be included before reducing the vertical coordinate. -/
theorem reduce_to_cube (p : E) : ∃ a : Lattice, ∀ i, (translate a p) i ∈ Ico (0:ℝ) 1 := by
  refine ⟨reduction p,?_⟩
  intro i
  fin_cases i
  · simpa [reduction,sub_eq_neg_add] using
      (show p 0 - ⌊p 0⌋ ∈ Ico (0:ℝ) 1 from ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
  · simpa [reduction,sub_eq_neg_add] using
      (show p 1 - ⌊p 1⌋ ∈ Ico (0:ℝ) 1 from ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
  · let t := p 2 - (⌊p 0⌋ : ℝ)*p 1
    have eq : translate (reduction p) p 2 = t - ⌊t⌋ := by simp only [translate_z,reduction,t,Int.cast_neg,neg_mul]; ring
    rw [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,eq]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem compact_quotient : CompactSpace Q := by
  let h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph
  let K := Icc (0 : Fin 3 → ℝ) (fun _ => 1)
  have comp : IsCompact ((project ∘ h.symm) '' K) :=
    isCompact_Icc.image (projection_cover.isCoveringMap.continuous.comp h.symm.continuous)
  have allQ : Set.univ ⊆ (project ∘ h.symm) '' K := by
    intro q _
    obtain ⟨p,rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨a,small⟩ := reduce_to_cube p
    refine ⟨h (translate a p), ⟨fun i => (small i).1,fun i => (small i).2.le⟩,?_⟩
    change project (h.symm (h (translate a p))) = project p
    rw [h.symm_apply_apply,same_projection]
  exact ⟨(eq_univ_of_univ_subset allQ) ▸ comp⟩

/-- The quotient carries a complete local Nil geometry, with the original
Nil metric as the exact pullback of its quotient metric. -/
theorem nil_quotient_metric : ∃ g : SmoothRiemannianMetric (𝓡 3) Q,
    RiemannianMetricComplete g ∧ HasThurstonAtlas g .nil ∧
      localPullMetric g project (isLocalDiffeomorph_orbitMk (𝓡 3) Lattice E) = coordinateModelMetric .nil := by
  let m := coordinateModelMetric .nil
  exact ⟨quotientMetric Lattice m isometric_translations,
    GC.Geometry.RiemannianMetricComplete.quotient (coordinateModelMetric_complete .nil) isometric_translations,
    (coordinateModelMetric_hasThurstonAtlas .nil).quotient isometric_translations,
    localPullMetric_quotientMetric _ isometric_translations⟩

/-- Lift loops from the orbit of the origin. The endpoint records an
integer Heisenberg element; inversion accounts for the path-composition convention. -/
def fundamental_group : FundamentalGroup Q (project 0) ≃* Lattice :=
  (projection_cover.fundamentalGroupEquiv (⟨0,rfl⟩ : project ⁻¹' {project 0})).trans
    (MulEquiv.inv' Lattice).symm

private theorem integer_period (m : ℤ) : (((m : ℝ) : T)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m,by simp⟩

/-- The two horizontal coordinates modulo integers define the base torus. -/
def base : Q → T × T := Quotient.lift (fun p : E => (p 0,p 1)) (by
  rintro p q ⟨a,rfl⟩
  change ((translate a q 0 : T),(translate a q 1 : T)) = _
  simp [integer_period])

theorem base_project (p : E) : base (project p) = ((p 0 : T),(p 1 : T)) := rfl

private theorem equal_circle_iff (x y : ℝ) : (x : T) = (y : T) ↔ ∃ m : ℤ, x = m+y := by
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  constructor <;> rintro ⟨m,hm⟩ <;> refine ⟨m,?_⟩ <;> simp only [zsmul_eq_mul,mul_one] at * <;> linarith

def rise (t : ℝ) (p : E) : E := point (p 0) (p 1) (p 2+t)

/-- The points above the same base value differ, modulo the lattice, by a
vertical shift. It returns to its starting point exactly at integer times. -/
theorem circle_fiber (p q : E) :
    (base (project q) = base (project p) ↔ ∃ t : ℝ, project q = project (rise t p)) ∧
    (∀ t : ℝ, project (rise t p) = project p ↔ ∃ n : ℤ, t = n) := by
  constructor
  · constructor
    · intro eq
      obtain ⟨a,ha⟩ := (equal_circle_iff _ _).mp (congrArg Prod.fst eq)
      obtain ⟨b,hb⟩ := (equal_circle_iff _ _).mp (congrArg Prod.snd eq)
      let t := q 2 - p 2 - a*p 1
      refine ⟨t,?_⟩
      apply Quotient.sound
      refine ⟨(⟨a,b,0⟩ : Lattice),?_⟩
      change translate _ (rise t p) = q
      ext i; fin_cases i
      · exact ha.symm
      · exact hb.symm
      · simp [translate,rise,point,t]; ring
    · rintro ⟨t,eq⟩
      exact (congrArg base eq).trans rfl
  · intro t
    constructor
    · intro eq
      obtain ⟨a,ha⟩ := Quotient.exact eq
      change translate a p = rise t p at ha
      have hx : a.x = 0 := by exact_mod_cast (add_eq_right.mp (congrArg (fun u : E => u 0) ha) : (a.x:ℝ) = 0)
      have hz := congrArg (fun u : E => u 2) ha
      change a.z+p 2+a.x*p 1 = p 2+t at hz
      rw [hx,Int.cast_zero,zero_mul,add_zero] at hz
      exact ⟨a.z,by linarith⟩
    · rintro ⟨n,rfl⟩
      apply Quotient.sound
      refine ⟨vertical n,?_⟩
      change translate (vertical n) p = rise n p
      ext i; fin_cases i <;> simp [translate,rise,point,vertical,add_comm]

end RicciFlowStacksProject.NilExample
end

/-! # Lifting a rectangle in the base torus -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter
open scoped Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
open Path.Homotopic

private theorem rise_add (p : E) (s t : ℝ) : rise (s+t) p = rise t (rise s p) := by
  ext i; fin_cases i <;> simp [rise,point,add_assoc]

private theorem diff_period (p : E) (s t : ℝ) :
    project (rise s p) = project (rise t p) ↔ ∃ n : ℤ, s-t = n := by
  convert! (circle_fiber (rise t p) p).2 (s-t) using 2
  rw [← rise_add]; congr 2; ring

theorem continuous_base : Continuous base := by
  apply (projection_cover.isCoveringMap.isQuotientMap projection_cover.surjective).continuous_iff.mpr
  change Continuous (fun p : E => ((p 0 : T),(p 1 : T)))
  fun_prop

/-- Starting over any specified point, vertical translation parametrizes
the whole fiber homeomorphically by the ordinary period-one circle. -/
theorem fiber_homeomorph (p : E) :
    ∃ e : T ≃ₜ {q : Q // base q = base (project p)},
      ∀ t : ℝ, (e (t : T)).1 = project (rise t p) := by
  let F := {q : Q // base q = base (project p)}
  let f (t : ℝ) : F := ⟨project (rise t p),rfl⟩
  have cyc : Function.Periodic f 1 := by
    intro t
    exact Subtype.ext ((diff_period p _ _).mpr ⟨1,by push_cast; ring⟩)
  let β : T → F := cyc.lift
  have rule (t : ℝ) : (β (t : T)).1 = project (rise t p) := rfl
  have inj : Function.Injective β := by
    intro u v eq
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨n,hn⟩ := (diff_period p s t).mp (congrArg Subtype.val eq)
    rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn.symm⟩
  have onto : Function.Surjective β := by
    rintro ⟨q,hq⟩
    obtain ⟨q,rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨t,ht⟩ := (circle_fiber p q).1.mp hq
    exact ⟨(t : T),Subtype.ext ht.symm⟩
  have cont : Continuous β := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
    change Continuous f
    apply Continuous.subtype_mk
    apply projection_cover.isCoveringMap.continuous.comp
    change Continuous (fun t : ℝ => WithLp.toLp 2 ![p 0,p 1,p 2+t])
    fun_prop
  let b := Equiv.ofBijective β ⟨inj,onto⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := b) cont,rule⟩

def origin : E := point 0 0 0
def vertex1 (a : ℝ) := point a 0 0
def vertex2 (a b : ℝ) := point a b (a*b)
def vertex3 (a b : ℝ) := point 0 b (a*b)
def finish (a b : ℝ) := point 0 0 (a*b)

/-- The derivative of the straight segment is the displacement q − p.
Its vertical component in the invariant coframe is dz − x dy. -/
def HorizontalLeg (p q : E) : Prop := ∀ t : unitInterval,
  coordinateCoframe .nil (Path.segment p q t) (q-p) 2 = 0

theorem horizontal_rectangle (a b : ℝ) :
    HorizontalLeg origin (vertex1 a) ∧ HorizontalLeg (vertex1 a) (vertex2 a b) ∧
    HorizontalLeg (vertex2 a b) (vertex3 a b) ∧ HorizontalLeg (vertex3 a b) (finish a b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro t <;>
    change coordinateCoframe .nil (AffineMap.lineMap _ _ (t:ℝ)) _ 2 = 0 <;>
    rw [AffineMap.lineMap_apply_module'] <;>
    simp [coordinateCoframe,origin,vertex1,vertex2,vertex3,finish,point]

def rectangle (a b : ℝ) : Path origin (finish a b) :=
  (((Path.segment origin (vertex1 a)).trans (Path.segment (vertex1 a) (vertex2 a b))).trans
    (Path.segment (vertex2 a b) (vertex3 a b))).trans (Path.segment (vertex3 a b) (finish a b))

theorem rectangle_closes_iff (a b : ℝ) :
    project (finish a b) = project origin ↔ ∃ n : ℤ, a*b = n := by
  have eq : rise (a*b) origin = finish a b := by ext i; fin_cases i <;> simp [origin,rise,point,finish]
  rw [← eq]
  exact (circle_fiber origin origin).2 _

private theorem closed_unit : project origin = project (finish 1 1) :=
  ((rectangle_closes_iff 1 1).mpr ⟨1,by norm_num⟩).symm

private def πc : C(E,Q) := ⟨project,projection_cover.isCoveringMap.continuous⟩

def downLoop (p : Path origin (finish 1 1)) : FundamentalGroup Q (project origin) :=
  ((Path.Homotopic.Quotient.mk p).map πc).cast rfl closed_unit

/-- The projected four horizontal segments represent exactly the vertical
fiber loop. Lifting from the origin ends at height one, so its class is nontrivial. -/
theorem projected_square_is_fiber :
    downLoop (rectangle 1 1) = downLoop (Path.segment origin (finish 1 1)) ∧
    downLoop (rectangle 1 1) ≠ 1 := by
  constructor
  · have eq : Path.Homotopic.Quotient.mk (rectangle 1 1) = Path.Homotopic.Quotient.mk (Path.segment origin (finish 1 1)) :=
      Subsingleton.elim _ _
    exact congrArg (fun c : Path.Homotopic.Quotient origin (finish 1 1) => (c.map πc).cast rfl closed_unit) eq
  · let c := downLoop (rectangle 1 1)
    let s : project ⁻¹' {project origin} := ⟨origin,rfl⟩
    let e : project ⁻¹' {project origin} := ⟨finish 1 1,closed_unit.symm⟩
    have reached : projection_cover.isCoveringMap.monodromy c s = e := by
      apply projection_cover.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk (rectangle 1 1))
      change (Path.Homotopic.Quotient.mk (rectangle 1 1)).map πc =
        (((Path.Homotopic.Quotient.mk (rectangle 1 1)).map πc).cast rfl closed_unit).cast rfl closed_unit.symm
      let q := (Path.Homotopic.Quotient.mk (rectangle 1 1)).map πc
      exact ((q.cast_cast rfl closed_unit rfl closed_unit.symm).trans q.cast_rfl_rfl).symm
    intro trivialLoop
    change c = 1 at trivialLoop
    rw [trivialLoop,FundamentalGroup.one_def,IsCoveringMap.monodromy_refl] at reached
    have last := congrArg (fun u : project ⁻¹' {project origin} => u.1 2) reached
    norm_num [s,e,origin,finish,point] at last

end RicciFlowStacksProject.NilExample
end

#print axioms RicciFlowStacksProject.NilExample.commutator_is_one_turn
#print axioms RicciFlowStacksProject.NilExample.vertical_central
#print axioms RicciFlowStacksProject.NilExample.free_action
#print axioms RicciFlowStacksProject.NilExample.lattice_proper
#print axioms RicciFlowStacksProject.NilExample.isometric_translations
#print axioms RicciFlowStacksProject.NilExample.projection_cover
#print axioms RicciFlowStacksProject.NilExample.reduce_to_cube
#print axioms RicciFlowStacksProject.NilExample.compact_quotient
#print axioms RicciFlowStacksProject.NilExample.nil_quotient_metric
#print axioms RicciFlowStacksProject.NilExample.fundamental_group
#print axioms RicciFlowStacksProject.NilExample.circle_fiber
#print axioms RicciFlowStacksProject.NilExample.continuous_base
#print axioms RicciFlowStacksProject.NilExample.fiber_homeomorph
#print axioms RicciFlowStacksProject.NilExample.horizontal_rectangle
#print axioms RicciFlowStacksProject.NilExample.rectangle_closes_iff
#print axioms RicciFlowStacksProject.NilExample.projected_square_is_fiber
