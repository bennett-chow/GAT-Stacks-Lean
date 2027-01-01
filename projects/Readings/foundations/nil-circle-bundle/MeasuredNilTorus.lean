import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Descent
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Covering.BallImage
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.GromovHausdorff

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

/-! # Weighted smooth metrics in the Nil coframe -/
noncomputable section
open DifferentialGeometry GC.Geometry Bundle Manifold
open scoped Manifold ContDiff Bundle
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

def weight (s : ℝ) (i : Fin 3) : ℝ := if i = 2 then s⁻¹ else s

def weightedForm (s : ℝ) (p : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i : Fin 3, weight s i • (coordinateCoframeForm .nil p i).smulRight (coordinateCoframeForm .nil p i)

theorem weightedForm_apply (s : ℝ) (p v w : E) :
    weightedForm s p v w = ∑ i : Fin 3, weight s i * (coordinateCoframe .nil p v i * coordinateCoframe .nil p w i) := by
  simp [weightedForm,ContinuousLinearMap.smulRight_apply,smul_eq_mul]

private theorem weighted_pos {s : ℝ} (hs : 0 < s) (p v : E) (hv : v ≠ 0) :
    0 < weightedForm s p v v := by
  have ne : coordinateCoframe .nil p v ≠ 0 := by
    intro eq
    exact hv (coordinateCoframe_injective .nil p (eq.trans (coordinateCoframe_zero .nil p).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have hw (j : Fin 3) : 0 < weight s j := by unfold weight; split <;> positivity
  rw [weightedForm_apply]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (mul_self_pos.mpr hi)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
set_option pp.universes false in
theorem weightedForm_smooth (s : ℝ) : ContDiff ℝ ∞ (weightedForm s) := by
  let horizontal := (coordinateCoframeForm .nil 0 0).smulRight (coordinateCoframeForm .nil 0 0)
    + (coordinateCoframeForm .nil 0 1).smulRight (coordinateCoframeForm .nil 0 1)
  have eq : weightedForm s = fun p => s⁻¹ • coordinateBilinear .nil p + (s-s⁻¹) • horizontal := by
    funext p
    ext v w
    simp [weightedForm_apply, ContinuousLinearMap.smulRight_apply, horizontal, weight,
      coordinateInner, coordinateCoframe, Fin.sum_univ_three,smul_eq_mul]
    ring
  rw [eq]
  exact ((coordinateBilinear_contDiff .nil).const_smul _).add contDiff_const

set_option backward.isDefEq.respectTransparency false in
def nilMetric (s : ℝ) (hs : 0 < s) : SmoothRiemannianMetric I E where
  inner := weightedForm s
  symm p v w := by
    change weightedForm s p v w = weightedForm s p w v
    simp only [weightedForm_apply]; congr 1; ext i; ring
  pos := weighted_pos hs
  isVonNBounded p := Geometry.posDef_isVonNBounded (weightedForm s p) (weighted_pos hs p)
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! (weightedForm_smooth s).contMDiff.contMDiffAt using 1
    ext p v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

end RicciFlowStacksProject.NilExample
end

/-! # Intrinsic curvature in a left-invariant Nil frame -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection GC.Geometry Bundle Manifold
open scoped Manifold ContDiff Bundle
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

def frame (a p : E) : E := a + (p 0 * a 1) • EuclideanSpace.single 2 1
def unframe (p v : E) : E := v - (p 0 * v 1) • EuclideanSpace.single 2 1
theorem frame_unframe (p v : E) : frame (unframe p v) p = v := by
  ext i; fin_cases i <;> simp [frame,unframe]

private def proj0 : E →L[ℝ] ℝ := PiLp.proj 2 _ 0
private theorem Dframe (a p : E) : HasFDerivAt (frame a)
    (proj0.smulRight (a 1 • EuclideanSpace.single 2 1)) p := by
  convert! (proj0.hasFDerivAt.smul_const (a 1 • EuclideanSpace.single 2 1)).const_add a using 1
  funext z
  simp [frame,proj0,smul_smul]

private theorem sframe (a : E) : ContMDiff I ((𝓡 3).prod (𝓡 3)) ∞
    (fun p : E => (⟨p,frame a p⟩ : TangentBundle I E)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  unfold frame
  fun_prop

def bracket (a b : E) := point 0 0 (a 0*b 1-b 0*a 1)
theorem frame_bracket (a b : E) :
    VectorField.mlieBracket I (frame a) (frame b) = frame (bracket a b) := by
  funext p
  erw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  change fderiv ℝ (frame b) p (frame a p) - fderiv ℝ (frame a) p (frame b p) = _
  rw [(Dframe b p).fderiv,(Dframe a p).fderiv]
  ext i; fin_cases i <;> simp [frame,bracket,point,proj0,smul_smul]

def gram (A C : ℝ) (a b : E) : ℝ := A*(a 0*b 0+a 1*b 1)+C*a 2*b 2

def gamma (A C : ℝ) (a b : E) : E := point
  (C/(2*A)*(a 1*b 2+a 2*b 1)) (-C/(2*A)*(a 0*b 2+a 2*b 0)) ((a 0*b 1-a 1*b 0)/2)

variable (g : SmoothRiemannianMetric I E) (A C : ℝ)
def InvariantGram : Prop := ∀ (p a b : E), g.inner p (frame a p) (frame b p) = gram A C a b

set_option backward.isDefEq.respectTransparency false in
/-- The Koszul formula in the invariant frame, with two horizontal vectors
of squared length A and one central vector of squared length C. -/
theorem nil_connection (hA : A ≠ 0) (hg : InvariantGram g A C) (a b : E) :
    covApply (LeviCivita g) (frame a) (frame b) = frame (gamma A C a b) := by
  funext p
  apply Operator.metricFlatLinear_injective g p
  apply LinearMap.ext
  intro v
  obtain ⟨c, rfl⟩ : ∃ c, frame c p = v := ⟨unframe p v,frame_unframe p v⟩
  change g.inner p (LeviCivita g (frame b) p (frame a p)) (frame c p) =
    g.inner p (frame (gamma A C a b) p) (frame c p)
  rw [LeviCivita_eq_leviCivitaConnectionOfMetric,leviCivitaConnectionOfMetric_inner_eq_koszulScalar g
    (frame a) (frame b) (frame c) p ((sframe a).mdifferentiable (by simp) p)
    ((sframe b).mdifferentiable (by simp) p) ((sframe c).mdifferentiable (by simp) p)]
  unfold InvariantGram at hg
  have constantPair (u v : E) :
      (fun y => g.inner y (frame u y) (frame v y)) = fun _ : E => gram A C u v := funext (fun y => hg y u v)
  unfold koszulScalar directionalDerivAlong
  erw [constantPair b c,constantPair c a,constantPair a b,
    frame_bracket b c,frame_bracket c a,frame_bracket a b]
  erw [hg p a (bracket b c),hg p b (bracket c a),hg p c (bracket a b),hg p (gamma A C a b) c]
  simp only [mvfderiv_const, zero_apply,zero_add,sub_zero]
  simp [gram,bracket,gamma,point]
  field_simp
  ring

def curvatureVector (a b c : E) : E :=
  gamma A C a (gamma A C b c) - gamma A C b (gamma A C a c) - gamma A C (bracket a b) c

set_option backward.isDefEq.respectTransparency false in
theorem nil_riemann (hA : A ≠ 0) (hg : InvariantGram g A C) (a b c p : E) :
    riemannOp (LeviCivita g) p (frame a p) (frame b p) (frame c p) =
      frame (curvatureVector A C a b c) p := by
  erw [riemannOp_apply_smooth (LeviCivita g) (sframe a) (sframe b) (sframe c),riemannSec_def,
    nil_connection g A C hA hg b c,nil_connection g A C hA hg a c,frame_bracket]
  change covApply (LeviCivita g) (frame a) (frame (gamma A C b c)) p -
    covApply (LeviCivita g) (frame b) (frame (gamma A C a c)) p -
    covApply (LeviCivita g) (frame (bracket a b)) (frame c) p = _
  simp only [nil_connection g A C hA hg,curvatureVector]
  have linear (u v w : E) : frame u p - frame v p - frame w p = frame (u-v-w) p := by
    ext i; fin_cases i <;> simp [frame]; ring
  exact linear _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Tracing the actual Riemann tensor gives the two equal horizontal
Ricci coefficients and the positive central coefficient. -/
theorem nil_ricci (hA : A ≠ 0) (hg : InvariantGram g A C) (p a b : E) :
    ricciTensor g p (frame a p) (frame b p) =
      -(C/(2*A))*(a 0*b 0+a 1*b 1) + (C ^ 2 / (2 * A ^ 2))*a 2*b 2 := by
  let B : Module.Basis (Fin 3) ℝ (TangentSpace I p) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [ricciTensor_apply,LinearMap.trace_eq_matrix_trace ℝ B]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  have term (i : Fin 3) :
      B.repr (ricciEndo g p (frame a p) (frame b p) (B i)) i =
      frame (curvatureVector A C (unframe p (EuclideanSpace.single i 1)) a b) p i := by
    change ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i) : E →L[ℝ] ℝ) (riemannOp (LeviCivita g) p (B i) (frame a p) (frame b p)) = _
    have ei : B i = (EuclideanSpace.single i 1 : E) := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
    rw [ei]
    conv_lhs => rw [← frame_unframe p (EuclideanSpace.single i 1)]
    exact congrArg (fun q : E => q i) (nil_riemann g A C hA hg _ a b p)
  simp_rw [term]
  rw [Fin.sum_univ_three]
  simp [frame,unframe,curvatureVector,gamma,bracket,point]
  ring

end RicciFlowStacksProject.NilExample
end

/-! # A homogeneous Ricci flow on the Nil circle bundle -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open GC.Geometry Bundle Manifold Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

theorem nilMetric_gram (s : ℝ) (hs : 0 < s) : InvariantGram (nilMetric s hs) s s⁻¹ := by
  intro p a b
  change weightedForm s p (frame a p) (frame b p) = _
  simp [weightedForm_apply, Fin.sum_univ_three,coordinateCoframe,frame,weight,gram]; ring

def size (t : ℝ) : ℝ := Real.exp (Real.log (1+3*t)/3)
theorem size_pos (t : ℝ) : 0 < size t := Real.exp_pos _
theorem size_cube (t : ℝ) (ht : 0 < 1+3*t) : size t ^ 3 = 1+3*t := by
  unfold size
  rw [← Real.exp_nat_mul, ← Real.exp_log ht]
  congr 1
  norm_num
  ring

theorem size_derivative (t : ℝ) (ht : 0 < 1+3*t) : HasDerivAt size ((size t)⁻¹ ^ 2) t := by
  have base : HasDerivAt (fun r : ℝ => 1+3*r) 3 t := by
    simpa using (((hasDerivAt_id t).const_mul 3).const_add 1)
  convert! ((base.log ht.ne').div_const 3).exp using 1
  change (size t)⁻¹ ^ 2 = size t * _
  rw [← size_cube t ht]
  field_simp [(size_pos t).ne']


def nilFlow (t : ℝ) := nilMetric (size t) (size_pos t)

theorem nil_flow_equation (t : ℝ) (ht : 0 < 1+3*t) (p v w : E) :
    HasDerivAt (fun r => (nilFlow r).inner p v w) (-2 * ricciTensor (nilFlow t) p v w) t := by
  obtain ⟨a,rfl⟩ : ∃ a, frame a p = v := ⟨unframe p v,frame_unframe p v⟩
  obtain ⟨b,rfl⟩ : ∃ b, frame b p = w := ⟨unframe p w,frame_unframe p w⟩
  have compare : (fun r => (nilFlow r).inner p (frame a p) (frame b p)) =
      fun r => gram (size r) (size r)⁻¹ a b := funext (fun r => nilMetric_gram _ (size_pos r) p a b)
  rw [compare, nil_ricci (nilFlow t) _ _ (size_pos t).ne' (nilMetric_gram _ _) p a b]
  have h := size_derivative t ht
  unfold gram
  convert! (h.mul_const (a 0*b 0+a 1*b 1)).add (((h.inv (size_pos t).ne').mul_const (a 2)).mul_const (b 2)) using 1
  field_simp [(size_pos t).ne']
  ring

end RicciFlowStacksProject.NilExample
end

/-! # The solution and the length of a fiber on the compact quotient -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow GC.Geometry Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

set_option backward.isDefEq.respectTransparency false in
theorem weighted_isometric (s : ℝ) (hs : 0 < s) (a : Lattice) :
    Diffeomorph.pullbackMetric (nilMetric s hs)
      (MulAction.smulDiffeomorph (n := ∞) I a) = nilMetric s hs := by
  have shift : translate a = coordinateShift .nil 0 (point a.x a.y a.z) := by
    funext p; ext i; fin_cases i <;> simp [translate,point,coordinateShift,coordinateShiftLinear]; ring
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetric_inner]
  change weightedForm s (translate a p) (mfderiv I I (translate a) p v) (mfderiv I I (translate a) p w) = _
  rw [shift,mfderiv_eq_fderiv,(coordinateShift_hasFDerivAt _ _ _ _).fderiv]
  change weightedForm s (coordinateShift .nil 0 (point a.x a.y a.z) p)
    (coordinateShiftLinear .nil 0 (point a.x a.y a.z) v)
    (coordinateShiftLinear .nil 0 (point a.x a.y a.z) w) = weightedForm s p v w
  simp only [weightedForm_apply,coordinateShift_preserves_coframe]

def bundleFlow (t : ℝ) : SmoothRiemannianMetric I Q :=
  quotientMetric Lattice (nilFlow t) (weighted_isometric _ (size_pos t))

theorem bundle_pullback (t : ℝ) : localPullMetric (bundleFlow t) project
    (isLocalDiffeomorph_orbitMk I Lattice E) = nilFlow t :=
  localPullMetric_quotientMetric _ _

/-- At every point of the actual compact quotient this family evolves by minus twice its Ricci tensor. -/
theorem bundle_flow_equation (t : ℝ) (ht : 0 < 1+3*t) (q : Q) (v w : TangentSpace I q) :
    HasDerivAt (fun r => (bundleFlow r).inner q v w) (-2 * ricciTensor (bundleFlow t) q v w) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_ricciFlow_of_surjective_localPullMetric nilFlow project
    (isLocalDiffeomorph_orbitMk I Lattice E) Quotient.mk''_surjective bundleFlow (mem_univ t)
    (fun s _ => bundle_pullback s) (fun p a b => (nil_flow_equation t ht p a b).hasDerivWithinAt) q v w

def fiberCurve (p : E) (u : ℝ) : Q := project (rise u p)

private theorem rise_deriv (p : E) (u : ℝ) : HasDerivAt (fun u => rise u p) (EuclideanSpace.single 2 1) u := by
  have eq : (fun u => rise u p) = fun u : ℝ => p + u • EuclideanSpace.single 2 1 := by
    funext v; ext i; fin_cases i <;> simp [rise,point,add_comm]
  rw [eq]
  simpa using (((hasDerivAt_id u).smul_const (EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3) 2 1)).const_add p)

theorem fiber_speed (t : ℝ) (p : E) (u : ℝ) : riemannianCurveSpeed (bundleFlow t) (fiberCurve p) u =
    Real.sqrt (size t)⁻¹ := by
  have hf : IsLocalDiffeomorph I I ∞ project := isLocalDiffeomorph_orbitMk I Lattice E
  change riemannianCurveSpeed (bundleFlow t) (project ∘ fun s => rise s p) u = _
  erw [riemannianCurveSpeed_comp _ (hf.contMDiff.mdifferentiable (by simp) _) (rise_deriv p u).differentiableAt,
    (rise_deriv p u).deriv,← localPullMetric_inner (bundleFlow t) project hf,bundle_pullback]
  change Real.sqrt (weightedForm _ _ _ _) = _
  simp [weightedForm_apply, Fin.sum_univ_three, weight, coordinateCoframe]

/-- One complete period of the circle on the moving quotient metric, measured by integrating its speed. -/
theorem fiber_circumference (t : ℝ) (p : E) :
    riemannianCurveELength (bundleFlow t) (fiberCurve p) 0 1 = ENNReal.ofReal (Real.sqrt (size t)⁻¹) := by
  simp [riemannianCurveELength,fiber_speed,Real.volume_Icc]

end RicciFlowStacksProject.NilExample
end

/-! # The sharp lower sectional curvature in a weighted Nil metric -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness GC.Geometry Bundle Manifold Set
open scoped Manifold ContDiff Bundle ENNReal
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

def minor (i j : Fin 3) (a b : E) := a i * b j - a j * b i

theorem nil_area (A C : ℝ) (a b : E) :
    gram A C a a * gram A C b b - (gram A C a b)^2 =
    A^2 * minor 0 1 a b ^ 2 + A*C*(minor 0 2 a b ^ 2 + minor 1 2 a b ^ 2) := by
  unfold gram minor
  ring

set_option backward.isDefEq.respectTransparency false in
theorem nil_numerator (g : SmoothRiemannianMetric I E) (A C : ℝ) (hA : A ≠ 0)
    (hg : InvariantGram g A C) (p a b : E) :
    metricRm04StandardAt g p (frame a p) (frame b p) (frame b p) (frame a p) =
      (-3*C/4)*minor 0 1 a b ^ 2 + C ^ 2/(4*A)*(minor 0 2 a b ^ 2 + minor 1 2 a b ^ 2) := by
  rw [metricRm04StandardAt_eq_inner_riemannOp, nil_riemann g A C hA hg, hg]
  simp [gram,minor,curvatureVector,gamma,bracket,point]
  field_simp
  ring

/-- The horizontal plane realizes the least sectional curvature at every point. -/
theorem nil_lower_iff (g : SmoothRiemannianMetric I E) (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hg : InvariantGram g A C) (p : E) (K : ℝ) :
    SectionalBoundedBelowAt g p K ↔ K ≤ -3*C/(4*A^2) := by
  constructor
  · intro hk
    have test := hk (frame (point 1 0 0) p) (frame (point 0 1 0) p)
    rw [nil_numerator g A C hA.ne' hg, hg, hg, hg, nil_area] at test
    simp [minor,point] at test
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · intro hk
    apply SectionalBoundedBelowAt.mono (K' := -3*C/(4*A^2)) _ hk
    intro v w
    obtain ⟨a,rfl⟩ : ∃ a, frame a p = v := ⟨unframe p v, frame_unframe p v⟩
    obtain ⟨b,rfl⟩ : ∃ b, frame b p = w := ⟨unframe p w, frame_unframe p w⟩
    rw [nil_numerator g A C hA.ne' hg, hg, hg, hg, nil_area]
    field_simp
    nlinarith [mul_nonneg (by positivity : 0 ≤ A*C ^ 2) (sq_nonneg (minor 0 2 a b)),
      mul_nonneg (by positivity : 0 ≤ A*C ^ 2) (sq_nonneg (minor 1 2 a b))]

end RicciFlowStacksProject.NilExample
end

/-! # Compare a closed Nil fiber with the actual curvature radius -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness GC.Geometry Bundle Manifold Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "I" => (𝓡 3)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem quotient_lower_iff (t : ℝ) (q : Q) (K : ℝ) :
    SectionalBoundedBelowAt (bundleFlow t) q K ↔ K ≤ -3*(size t)⁻¹/(4*(size t)^2) := by
  obtain ⟨p,rfl⟩ : ∃ p, project p = q := Quotient.mk''_surjective q
  let hf : IsLocalDiffeomorph I I ∞ project := isLocalDiffeomorph_orbitMk I Lattice E
  let D := hf.mfderivToContinuousLinearEquiv (by simp) p
  have hD (v : TangentSpace I p) : D v = mfderiv I I project p v := rfl
  rw [← nil_lower_iff (nilFlow t) _ _ (size_pos t) (inv_pos.mpr (size_pos t)) (nilMetric_gram _ _) p,
    ← bundle_pullback t]
  constructor
  · intro h a b
    simpa only [localPullMetric_inner, metricRm04StandardAt_localPullMetric] using
      h (mfderiv I I project p a) (mfderiv I I project p b)
  · intro h v w
    obtain ⟨a,rfl⟩ := D.surjective v
    obtain ⟨b,rfl⟩ := D.surjective w
    simpa only [hD,localPullMetric_inner,metricRm04StandardAt_localPullMetric] using h a b

def nilRadius (t : ℝ) := Real.sqrt (4*(size t)^3/3)
theorem radius_pos (t : ℝ) : 0 < nilRadius t := by unfold nilRadius; positivity [size_pos t]

private theorem admissible_radius (t r : ℝ) (hr : 0 < r) :
    -(r^2)⁻¹ ≤ -3*(size t)⁻¹/(4*(size t)^2) ↔ r ≤ nilRadius t := by
  have hs := size_pos t
  have hR := radius_pos t
  have sq : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    field_simp at h
    nlinarith [sq]
  · intro h
    have hsq := sq_le_sq' (by linarith : -(nilRadius t) ≤ r) h
    field_simp
    nlinarith [sq]

/-- Take the actual supremum of radii on whose entire ball sectional curvature is at least minus the inverse radius squared. -/
theorem quotient_curvature_radius (t : ℝ) (q : Q) :
    curvatureRadius (bundleFlow t) q = ENNReal.ofReal (nilRadius t) := by
  unfold curvatureRadius
  apply le_antisymm
  · apply iSup_le; intro r; apply iSup_le; intro hr; apply iSup_le; intro h
    have hq : q ∈ riemannianBallOf (bundleFlow t) q r := by
      change riemannianEDistOf _ q q < ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    exact ENNReal.ofReal_le_ofReal ((admissible_radius t r hr).mp ((quotient_lower_iff t q _).mp (h q hq)))
  · refine le_iSup_of_le (nilRadius t) (le_iSup_of_le (radius_pos t) (le_iSup_of_le ?_ le_rfl))
    intro x _
    exact (quotient_lower_iff t x _).mpr ((admissible_radius t _ (radius_pos t)).mpr le_rfl)

theorem fiber_radius_ratio (t : ℝ) (p : E) :
    (riemannianCurveELength (bundleFlow t) (fiberCurve p) 0 1).toReal /
      (curvatureRadius (bundleFlow t) (project p)).toReal = Real.sqrt 3/(2*(size t)^2) := by
  rw [fiber_circumference,quotient_curvature_radius,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (radius_pos t).le]
  have hs := size_pos t
  have hR := radius_pos t
  have hRs : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
  have hleft := Real.sq_sqrt (inv_pos.mpr hs).le
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply (div_eq_div_iff hR.ne' (by positivity)).mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,hleft,hRs,h3]
  field_simp
  ring

theorem size_atTop : Tendsto size atTop atTop := by
  unfold size
  apply Real.tendsto_exp_atTop.comp
  apply Tendsto.atTop_div_const (by norm_num : 0 < (3 : ℝ))
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))

/-- The full closed fiber tends to zero in units of the curvature radius on this single immortal flow. -/
theorem short_fiber_at_curvature_radius (p : E) :
    Tendsto (fun t => (riemannianCurveELength (bundleFlow t) (fiberCurve p) 0 1).toReal /
      (curvatureRadius (bundleFlow t) (project p)).toReal) atTop (𝓝 0) := by
  simp_rw [fiber_radius_ratio]
  have h : Tendsto (fun t => 2*(size t)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp size_atTop).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_const_nhds (x := Real.sqrt 3)).mul (tendsto_inv_atTop_zero.comp h)

end RicciFlowStacksProject.NilExample
end

/-! # Joint smoothness and the immortal solution on the compact bundle -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow GC.Geometry Bundle Manifold Set
open scoped Manifold ContDiff Bundle Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)

private def positiveTime := {t : ℝ | 0 < 1+3*t}
private theorem time_open : IsOpen positiveTime :=
  isOpen_lt continuous_const (by fun_prop)
private theorem size_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ size positiveTime := by
  intro t ht
  change 0 < 1+3*t at ht
  apply ContMDiffAt.contMDiffWithinAt
  unfold size
  apply ContDiffAt.contMDiffAt
  fun_prop (disch := positivity)

set_option backward.isDefEq.respectTransparency false in
theorem nil_joint : ContMDiffOn (𝓘(ℝ).prod J₀) ((𝓡 3).prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × E => (⟨q.2,(nilFlow q.1).inner q.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ) (fun p : E => TangentSpace J₀ p →L[ℝ] TangentSpace J₀ p →L[ℝ] ℝ)))
      (Ici 0 ×ˢ univ) := by
  apply metricCLMSection_jointContMDiffOn_of_local_coefficients
  intro p t ht
  refine ⟨univ,isOpen_univ,mem_univ p, ?_, positiveTime,time_open, ?_,
    fun q v w => weightedForm (size q.1) q.2 v w, ?_, ?_⟩
  · intro y _
    change y ∈ (chartAt E p).source
    exact mem_univ y
  · change 0 < 1+3*t
    have := (mem_Ici.mp ht); linarith
  · intro v w q hq
    have hs : ContMDiffAt (𝓘(ℝ).prod J₀) 𝓘(ℝ) ∞ (fun z : ℝ × E => size z.1) q :=
      ((size_smooth q.1 hq.1).contMDiffAt (time_open.mem_nhds hq.1)).comp q contMDiffAt_fst
    have hi : ContMDiffAt (𝓘(ℝ).prod J₀) 𝓘(ℝ) ∞ (fun z : ℝ × E => (size z.1)⁻¹) q :=
      hs.inv₀ (size_pos _).ne'
    have coord : ContMDiffAt (𝓘(ℝ).prod J₀) 𝓘(ℝ) ∞ (fun z : ℝ × E => z.2 0) q :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : E →L[ℝ] ℝ).contMDiff.contMDiffAt).comp q contMDiffAt_snd
    apply ContMDiffAt.contMDiffWithinAt
    simp [weightedForm_apply,Fin.sum_univ_three,weight,coordinateCoframe]
    exact ((hs.mul contMDiffAt_const).add (hs.mul contMDiffAt_const)).add
      (hi.mul ((contMDiffAt_const.sub (coord.mul contMDiffAt_const)).mul
        (contMDiffAt_const.sub (coord.mul contMDiffAt_const))))
  · intro s _ y _ v w
    change weightedForm (size s) y v w = weightedForm (size s) y _ _
    simp only [TangentBundle.symmL_model_space]
    rfl

/-- In the native smooth Ricci-flow interface, this same quotient family is an immortal solution from time zero. -/
theorem compact_nil_solution :
    IsSolutionOn ({base := {metric := bundleFlow}} : SolutionOn (I := 𝓡 3) (M := Q) (RealTimeInterval.closedInfinite 0)) := by
  apply isSolutionOn_of_joint_metric _ (uniqueDiffOn_Ici (0 : ℝ)) _
  · exact metricCLMSection_jointContMDiffOn_of_surjective_localPullMetric nilFlow (Ici 0) nil_joint
      bundleFlow project (isLocalDiffeomorph_orbitMk J₀ Lattice E) Quotient.mk''_surjective
      (fun t _ => bundle_pullback t)
  · intro t ht q v w
    have pos : 0 < t := ht
    exact (bundle_flow_equation t (by linarith) q v w).hasDerivWithinAt

end RicciFlowStacksProject.NilExample
end

/-! # A marked base generator and the fiber in the same moving metric -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry GC.Geometry Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)

def rayX (u : ℝ) : E := u • EuclideanSpace.single 0 1
def baseLoop (u : ℝ) : Q := project (rayX u)

theorem base_loop_closes : baseLoop 1 = baseLoop 0 := by
  have eq : rayX 1 = translate horizontalX (rayX 0) := by
    ext i; fin_cases i <;> simp [rayX, horizontalX,translate,point]
  exact (congrArg project eq).trans (MulAction.orbitRel.Quotient.quotient_smul_eq (g := horizontalX) (a := rayX 0))

set_option backward.isDefEq.respectTransparency false in
private theorem ray_deriv (u : ℝ) : HasDerivAt rayX (EuclideanSpace.single 0 1) u := by
  unfold rayX
  simpa using! (hasDerivAt_id u).smul_const (EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3) 0 1)

theorem base_speed (t u : ℝ) : riemannianCurveSpeed (bundleFlow t) baseLoop u = Real.sqrt (size t) := by
  have hf : IsLocalDiffeomorph J₀ J₀ ∞ project := isLocalDiffeomorph_orbitMk J₀ Lattice E
  change riemannianCurveSpeed (bundleFlow t) (project ∘ rayX) u = _
  erw [riemannianCurveSpeed_comp _ (hf.contMDiff.mdifferentiable (by simp) _) (ray_deriv u).differentiableAt,
    (ray_deriv u).deriv,← localPullMetric_inner (bundleFlow t) project hf,bundle_pullback]
  change Real.sqrt (weightedForm _ _ _ _) = _
  simp [weightedForm_apply,Fin.sum_univ_three,weight,coordinateCoframe]

/-- One circuit about the first base generator has squared length s, while one turn of the fiber has squared length 1/s. -/
theorem two_circuits (t : ℝ) (p : E) :
    riemannianCurveELength (bundleFlow t) baseLoop 0 1 = ENNReal.ofReal (Real.sqrt (size t)) ∧
    riemannianCurveELength (bundleFlow t) (fiberCurve p) 0 1 = ENNReal.ofReal (Real.sqrt (size t)⁻¹) := by
  exact ⟨by simp [riemannianCurveELength,base_speed,Real.volume_Icc],fiber_circumference t p⟩

end RicciFlowStacksProject.NilExample
end

/-! # The compact Nil quotient at the curvature scale -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open GC.Geometry Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)

/-- Time-independent straight segments in the unit cube give a uniform path to each orbit. -/
def cubeSpeed (t : ℝ) := Real.sqrt (2*size t + (size t)⁻¹)

private theorem cube_ray_length (t : ℝ) (p : E) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    riemannianEDistOf (bundleFlow t) (project 0) (project p) ≤ ENNReal.ofReal (cubeSpeed t) := by
  let γ : ℝ → Q := project ∘ fun u : ℝ => u • p
  have hf : IsLocalDiffeomorph J₀ J₀ ∞ project := isLocalDiffeomorph_orbitMk J₀ Lattice E
  have smooth : ContDiff ℝ ∞ (fun u : ℝ => u • p) := contDiff_id.smul contDiff_const
  have curve : ContMDiff 𝓘(ℝ) J₀ 1 γ := (hf.contMDiff.of_le (by simp)).comp (smooth.contMDiff.of_le (by simp))
  have start : γ 0 = project 0 := by simp [γ]
  have finish : γ 1 = project p := by simp [γ]
  rw [← start,← finish]
  simpa using riemannianEDistOf_le_of_curve_speed_bound (bundleFlow t) (zero_le_one : (0:ℝ) ≤ 1) curve.contMDiffOn
    (C := cubeSpeed t) (by
      intro u hu
      change riemannianCurveSpeed (bundleFlow t) (project ∘ fun u : ℝ => u • p) u ≤ _
      have der : HasDerivAt (fun u : ℝ => u • p) p u := by simpa using (hasDerivAt_id u).smul_const p
      erw [riemannianCurveSpeed_comp _ (hf.contMDiff.mdifferentiable (by simp) _) der.differentiableAt,
        der.deriv,← localPullMetric_inner (bundleFlow t) project hf,bundle_pullback]
      apply Real.sqrt_le_sqrt
      change weightedForm _ _ _ _ ≤ _
      simp [weightedForm_apply,weight,coordinateCoframe,Fin.sum_univ_three]
      have hx := hp 0
      have hy := hp 1
      have hz := hp 2
      have hux : u*p 0 ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hu.1.le hx.1,
        (mul_le_mul_of_nonneg_left hx.2 hu.1.le).trans (by simpa using hu.2.le)⟩
      have hxy : u*p 0*p 1 ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hux.1 hy.1,
        (mul_le_mul_of_nonneg_left hy.2 hux.1).trans (by simpa using hux.2)⟩
      have hd : |p 2-u*p 0*p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1,hxy.2],by linarith [hz.2,hxy.1]⟩
      have coordBound (x : ℝ) (h : |x| ≤ 1) : x*x ≤ 1 := by nlinarith [sq_abs x, sq_le_sq' (by linarith [abs_nonneg x]) h]
      have hs := size_pos t
      nlinarith [mul_le_mul_of_nonneg_left (coordBound (p 0) (by simpa [abs_of_nonneg hx.1] using hx.2)) hs.le,
        mul_le_mul_of_nonneg_left (coordBound (p 1) (by simpa [abs_of_nonneg hy.1] using hy.2)) hs.le,
        mul_le_mul_of_nonneg_left (coordBound _ hd) (inv_nonneg.mpr hs.le)])

theorem compact_distance (t : ℝ) (q q' : Q) : riemannianEDistOf (bundleFlow t) q q' ≤
    ENNReal.ofReal (2*cubeSpeed t) := by
  have each (z : Q) : riemannianEDistOf (bundleFlow t) (project 0) z ≤ ENNReal.ofReal (cubeSpeed t) := by
    obtain ⟨p,rfl⟩ : ∃ p, project p = z := Quotient.mk''_surjective z
    obtain ⟨a,ha⟩ := reduce_to_cube p
    obtain he := cube_ray_length t (translate a p) fun j => ⟨(ha j).1,(ha j).2.le⟩
    have eq : project (translate a p) = project p := MulAction.orbitRel.Quotient.quotient_smul_eq (g := a) (a := p)
    simpa only [eq] using he
  calc
    _ ≤ _ := riemannianEDistOf_triangle _ _ (project 0) _
    _ ≤ ENNReal.ofReal (cubeSpeed t) + ENNReal.ofReal (cubeSpeed t) := by
      rw [riemannianEDistOf_comm _ q]; exact add_le_add (each q) (each q')
    _ = _ := by rw [two_mul,ENNReal.ofReal_add (show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _) (show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _)]

/-- Every pair of possibly moving observers in this one closed quotient coalesces in curvature-radius units. -/
theorem all_points_collapse (q q' : ℝ → Q) :
    Tendsto (fun t => (riemannianEDistOf (bundleFlow t) (q t) (q' t)).toReal /
      (curvatureRadius (bundleFlow t) (q t)).toReal) atTop (𝓝 0) := by
  have speed (t : ℝ) (ht : 1 ≤ size t) : cubeSpeed t ≤ Real.sqrt (3*size t) := by
    apply Real.sqrt_le_sqrt
    nlinarith [inv_le_one_of_one_le₀ ht]
  have estimate (t : ℝ) (ht : 1 ≤ size t) : 2*cubeSpeed t / nilRadius t ≤ 3 / size t := by
    have hs := size_pos t
    have hR := radius_pos t
    apply (div_le_div_iff₀ hR hs).mpr
    apply (sq_le_sq₀ (by positivity [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _]) (by positivity)).mp
    have hss := sq_le_sq' (by linarith [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _, Real.sqrt_nonneg (3*size t)]) (speed t ht)
    rw [Real.sq_sqrt (by positivity)] at hss
    have hRs : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
    simp only [mul_pow,hRs]
    nlinarith [mul_le_mul_of_nonneg_right hss (sq_nonneg (size t))]
  have small : Tendsto (fun t => 3 / size t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x := (3:ℝ))).mul (tendsto_inv_atTop_zero.comp size_atTop)
  apply squeeze_zero' _ _ small
  · exact Eventually.of_forall (fun t => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · filter_upwards [size_atTop.eventually_ge_atTop 1] with t ht
    rw [quotient_curvature_radius,ENNReal.toReal_ofReal (radius_pos t).le]
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (compact_distance t (q t) (q' t))
    rw [ENNReal.toReal_ofReal (by positivity [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _])] at hb
    exact (div_le_div_of_nonneg_right hb (radius_pos t).le).trans (estimate t ht)

end RicciFlowStacksProject.NilExample
end

/-! # The exact volume of the compact Nil quotient along its Ricci flow -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open GC.Geometry Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology BigOperators
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩

private def gramIn (s : ℝ) (v : Fin 3 → E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => gram s s⁻¹ (v i) (v j)

private theorem det_gramIn (s : ℝ) (hs : 0 < s) (v : Fin 3 → E) :
    (gramIn s v).det = s * (gramIn 1 v).det := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v i j
  have decomp (r : ℝ) : gramIn r v = A * Matrix.diagonal ![r,r,r⁻¹] * A.transpose := by
    ext i j
    simp [gramIn,A,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal,gram]
    ring
  rw [decomp s,decomp 1]
  simp [Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_three]
  field_simp

set_option backward.isDefEq.respectTransparency false in
private theorem det_on_bundle (t : ℝ) (q : Q) (V : Fin 3 → TangentSpace J₀ q) :
    (Matrix.of fun i j => (bundleFlow t).inner q (V i) (V j)).det =
      size t * (Matrix.of fun i j => (bundleFlow 0).inner q (V i) (V j)).det := by
  obtain ⟨p,rfl⟩ : ∃ p, project p = q := Quotient.mk''_surjective q
  have hf : IsLocalDiffeomorph J₀ J₀ ∞ project := isLocalDiffeomorph_orbitMk J₀ Lattice E
  let D := hf.mfderivToContinuousLinearEquiv (by simp) p
  let a (i : Fin 3) := unframe p (D.symm (V i))
  have moved (i : Fin 3) : mfderiv J₀ J₀ project p (frame (a i) p) = V i := by
    change D (frame (unframe p _) p) = _
    rw [frame_unframe,D.apply_symm_apply]
  have vg (u : ℝ) : (Matrix.of fun i j => (bundleFlow u).inner (project p) (V i) (V j)) = gramIn (size u) a := by
    ext i j
    change (bundleFlow u).inner (project p) (V i) (V j) = gram _ _ _ _
    rw [← moved i,← moved j,← localPullMetric_inner (bundleFlow u) project hf,bundle_pullback]
    exact nilMetric_gram _ (size_pos u) p _ _
  rw [vg t,vg 0,show size 0 = 1 by simp [size]]
  exact det_gramIn _ (size_pos t) _

set_option backward.isDefEq.respectTransparency false in
/-- The density ratio is computed in a common basis of the tangent space, so it descends through every sheet of the covering. -/
theorem bundle_volume_density (t : ℝ) (q : Q) :
    riemannianVolumeDensity (bundleFlow 0) (bundleFlow t) q = Real.sqrt (size t) := by
  let : CompactSpace Q := compact_quotient
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let V (i : Fin 3) := (trivializationAt E (TangentSpace J₀) q).symmL ℝ q (b i)
  have factor (u : ℝ) := modelHaarScalarFactor_mul_chartDensity (bundleFlow u) q q b
  have ht := factor t
  have h0 := factor 0
  let c : ℝ := (Measure.addHaarScalarFactor (modelHaar : Measure E) volume : ℝ)
  change c * chartDensity (bundleFlow t) q q =
    Real.sqrt (Matrix.of fun i j => (bundleFlow t).inner q (V i) (V j)).det at ht
  change c * chartDensity (bundleFlow 0) q q =
    Real.sqrt (Matrix.of fun i j => (bundleFlow 0).inner q (V i) (V j)).det at h0
  rw [det_on_bundle, Real.sqrt_mul (size_pos t).le,← h0] at ht
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ q (mem_chart_source E q)]
  apply (div_eq_iff (chartDensity_pos _ q (mem_chart_source E q)).ne').mpr
  have hc : c ≠ 0 := by
    change (Measure.addHaarScalarFactor (modelHaar : Measure E) volume : ℝ) ≠ 0
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar : Measure E) volume).ne'
  apply mul_left_cancel₀ hc
  convert! ht using 1
  ring

/-- The whole Riemannian volume measure is multiplied by the square root of s. -/
theorem bundle_volume_measure (t : ℝ) : riemannianVolumeMeasure J₀ Q (bundleFlow t) =
    ENNReal.ofReal (Real.sqrt (size t)) • riemannianVolumeMeasure J₀ Q (bundleFlow 0) := by
  let : CompactSpace Q := compact_quotient
  rw [riemannianVolumeMeasure_eq_withDensity (bundleFlow 0) (bundleFlow t)]
  simp only [bundle_volume_density,withDensity_const]

end RicciFlowStacksProject.NilExample
end

/-! # Actual volume collapse at the curvature radius -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Integral.Measure GC.Geometry Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "J₀" => (𝓡 3)
local notation "E" => ModelCoordinates
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩

def initialVolume : ℝ := ((riemannianVolumeMeasure J₀ Q (bundleFlow 0)) univ).toReal

theorem volume_grows (t : ℝ) : ((riemannianVolumeMeasure J₀ Q (bundleFlow t)) univ).toReal =
    Real.sqrt (size t) * initialVolume := by
  rw [bundle_volume_measure,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rfl

/-- Once s > 3 even the entire quotient fits inside the curvature-radius ball about any center. -/
theorem curvature_ball_fills (t : ℝ) (ht : 3 < size t) (q : Q) :
    riemannianBallOf (bundleFlow t) q (nilRadius t) = univ := by
  apply eq_univ_of_forall
  intro x
  change riemannianEDistOf (bundleFlow t) q x < ENNReal.ofReal (nilRadius t)
  apply (compact_distance t q x).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (radius_pos t)).mpr
  have hs := size_pos t
  have hC : cubeSpeed t ^ 2 = 2*size t + (size t)⁻¹ := Real.sq_sqrt (by positivity)
  have hR : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
  have hs2 : 9 < (size t)^2 := by nlinarith
  have hcube : 9 * size t < size t ^ 3 := by nlinarith [mul_lt_mul_of_pos_right hs2 hs]
  have inv : (size t)⁻¹ ≤ size t := (inv_le_one_of_one_le₀ (by linarith : 1 ≤ size t)).trans (by linarith)
  apply (sq_lt_sq₀ (by positivity [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _]) (radius_pos t).le).mp
  rw [mul_pow,hC,hR]
  linarith

theorem actual_ball_mass (t : ℝ) (ht : 3 < size t) (q : Q) :
    (ballVolume (bundleFlow t) q (nilRadius t)).toReal / nilRadius t ^ 3 =
      (3 * Real.sqrt 3 / 8) * initialVolume / (size t)^4 := by
  unfold ballVolume
  rw [curvature_ball_fills t ht q,volume_grows]
  have hs := size_pos t
  have hR := radius_pos t
  have hR2 : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
  have h1 : 2*size t*Real.sqrt (size t) = Real.sqrt 3*nilRadius t := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),hR2]
    ring
  apply (div_eq_div_iff (pow_ne_zero _ hR.ne') (pow_ne_zero _ hs.ne')).mpr
  calc
    _ = (3/8 : ℝ) * initialVolume * (2*size t*Real.sqrt (size t)) * (4*(size t)^3/3) := by ring
    _ = _ := by rw [h1,← hR2]; ring

/-- With any moving choice of center the volume of its curvature-radius ball divided by the cube of that radius tends to zero. -/
theorem actual_volume_collapse (q : ℝ → Q) :
    Tendsto (fun t => (ballVolume (bundleFlow t) (q t) (nilRadius t)).toReal / nilRadius t ^ 3) atTop (𝓝 0) := by
  apply Tendsto.congr' (f₁ := fun t => (3 * Real.sqrt 3 / 8)*initialVolume / (size t)^4)
  · filter_upwards [size_atTop.eventually_gt_atTop 3] with t ht
    exact (actual_ball_mass t ht (q t)).symm
  · have h : Tendsto (fun t => (size t)^4) atTop atTop :=
      (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp size_atTop
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x := (3*Real.sqrt 3/8)*initialVolume)).mul (tendsto_inv_atTop_zero.comp h)

end RicciFlowStacksProject.NilExample
end

/-! # The compact metric limit at the curvature radius is a single point -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open GC.Geometry Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlowStacksProject.NilExample
local notation "J₀" => (𝓡 3)
local instance : CompactSpace Q := compact_quotient

def normalizedNil (t : ℝ) := scaleMetric ((nilRadius t)⁻¹ ^ 2) (by positivity [radius_pos t]) (bundleFlow t)

/-- The compact Gromov–Hausdorff distance uses the ordinary length metric of the rescaled tensor. -/
def distanceToPoint (t : ℝ) : ℝ := by
  letI := inducedMetricSpace (normalizedNil t)
  exact GromovHausdorff.ghDist Q Unit

theorem normalized_distance (t : ℝ) (x y : Q) :
    (riemannianEDistOf (normalizedNil t) x y).toReal = (riemannianEDistOf (bundleFlow t) x y).toReal / nilRadius t := by
  unfold normalizedNil
  rw [edistOf_scale,Real.sqrt_sq (inv_pos.mpr (radius_pos t)).le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr (radius_pos t)).le,div_eq_mul_inv,mul_comm]

theorem point_bound (t : ℝ) : distanceToPoint t ≤ cubeSpeed t / nilRadius t := by
  let := inducedMetricSpace (normalizedNil t)
  let f (_ : (univ : Set Q)) : Unit := ()
  let ε := 2*cubeSpeed t / nilRadius t
  have h := GromovHausdorff.ghDist_le_of_approx_subsets (ε₁ := 0) (ε₂ := ε) (ε₃ := 0) f
    (fun x => ⟨x,mem_univ x,(dist_self _).le⟩) (fun _ => ⟨⟨project 0,mem_univ _⟩,by simp [f]⟩) (by
      intro x y
      simp only [f,dist_self,sub_zero,abs_of_nonneg dist_nonneg]
      change (riemannianEDistOf (normalizedNil t) x.val y.val).toReal ≤ ε
      rw [normalized_distance]
      apply div_le_div_of_nonneg_right _ (radius_pos _).le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (compact_distance t x.val y.val)).trans_eq
        (ENNReal.toReal_ofReal (by positivity [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _])))
  change GromovHausdorff.ghDist Q Unit ≤ _
  exact h.trans_eq (by dsimp only [ε]; ring)

/-- After dividing its metric tensor by the square of the curvature radius, the actual compact quotient converges to a point. -/
theorem point_limit : Tendsto distanceToPoint atTop (𝓝 0) := by
  have small : Tendsto (fun t => 2*cubeSpeed t / nilRadius t) atTop (𝓝 0) := by
    have eq (t : ℝ) : 2*cubeSpeed t / nilRadius t = Real.sqrt (6/(size t)^2+3/(size t)^4) := by
      have hs := size_pos t
      have hR := radius_pos t
      have hC : cubeSpeed t ^ 2 = 2*size t + (size t)⁻¹ := Real.sq_sqrt (by positivity)
      have hRs : nilRadius t ^ 2 = 4*(size t)^3/3 := Real.sq_sqrt (by positivity)
      apply (sq_eq_sq₀ (by positivity [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _]) (Real.sqrt_nonneg _)).mp
      rw [div_pow,mul_pow,hC,hRs,Real.sq_sqrt (by positivity)]
      field_simp
      ring
    simp_rw [eq]
    have h2 : Tendsto (fun t => (size t)^2) atTop atTop := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp size_atTop
    have h4 : Tendsto (fun t => (size t)^4) atTop atTop := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp size_atTop
    simpa [div_eq_mul_inv,Function.comp_def] using
      (((tendsto_const_nhds (x := (6:ℝ))).mul (tendsto_inv_atTop_zero.comp h2)).add
        ((tendsto_const_nhds (x := (3:ℝ))).mul (tendsto_inv_atTop_zero.comp h4))).sqrt
  apply squeeze_zero (fun t => (show 0 ≤ distanceToPoint t from dist_nonneg)) _ small
  intro t
  apply (point_bound t).trans
  exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ cubeSpeed t from Real.sqrt_nonneg _]) (radius_pos _).le

end RicciFlowStacksProject.NilExample
end

/-! # The flat base torus at the intermediate length scale -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature GC.Geometry
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev FlatBase := PiLp 2 (fun _ : Fin 2 => T)

def floorProjection (q : Q) : FlatBase := WithLp.toLp 2 ![(base q).1,(base q).2]
def horizontalCoordinates : E →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(PiLp.proj 2 _ 0 : E →L[ℝ] ℝ), (PiLp.proj 2 _ 1 : E →L[ℝ] ℝ)])
@[simp] theorem horizontal_zero (v : E) : horizontalCoordinates v 0 = v 0 := rfl
@[simp] theorem horizontal_one (v : E) : horizontalCoordinates v 1 = v 1 := rfl

theorem floor_onto : Function.Surjective floorProjection := by
  intro z
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (z 0)
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (z 1)
  refine ⟨project (point a b 0),?_⟩
  ext i; fin_cases i <;> assumption

theorem floor_short (x y : E) : dist (floorProjection (project x)) (floorProjection (project y)) ≤
    dist (horizontalCoordinates x) (horizontalCoordinates y) := by
  rw [PiLp.dist_eq_of_L2,PiLp.dist_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two]
  apply Real.sqrt_le_sqrt
  have h (u v : ℝ) : dist (u:T) (v:T) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm,← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  apply add_le_add <;> apply pow_le_pow_left₀ dist_nonneg <;> exact h _ _

def horizontalScale (t : ℝ) := scaleMetric (size t)⁻¹ (inv_pos.mpr (size_pos t)) (bundleFlow t)
def horizontalCover (t : ℝ) := scaleMetric (size t)⁻¹ (inv_pos.mpr (size_pos t)) (nilFlow t)

theorem horizontal_pull (t : ℝ) : localPullMetric (horizontalScale t) project
    (isLocalDiffeomorph_orbitMk J₀ Lattice E) = horizontalCover t := by
  unfold horizontalScale horizontalCover
  exact (localPullMetric_scaleMetric (bundleFlow t) project (isLocalDiffeomorph_orbitMk J₀ Lattice E) _ _).trans
    (congrArg (scaleMetric _ _) (bundle_pullback t))

/-- Projecting the two horizontal coordinates cannot increase length at the intermediate scale. -/
theorem plane_short (t : ℝ) (x y : E) :
    edist (horizontalCoordinates x) (horizontalCoordinates y) ≤ riemannianEDistOf (horizontalCover t) x y := by
  let f := horizontalCoordinates
  let h := standardEuclideanMetric Plane
  let g := horizontalCover t
  have short (p : E) (v : TangentSpace J₀ p) :
      h.inner (f p) (mfderiv J₀ (𝓡 2) f p v) (mfderiv J₀ (𝓡 2) f p v) ≤ g.inner p v v := by
    change (standardEuclideanMetric Plane).inner (f p) _ _ ≤ _
    rw [mfderiv_eq_fderiv,f.hasFDerivAt.fderiv]
    change inner ℝ (horizontalCoordinates v) (horizontalCoordinates v) ≤ (size t)⁻¹ * weightedForm (size t) p v v
    let w : E := v
    change inner ℝ (horizontalCoordinates w) (horizontalCoordinates w) ≤ (size t)⁻¹ * weightedForm (size t) p w w
    rw [PiLp.inner_apply,Fin.sum_univ_two,weightedForm_apply,Fin.sum_univ_three]
    change w 0 * w 0 + w 1 * w 1 ≤ (size t)⁻¹ * (size t * (w 0 * w 0) + size t * (w 1 * w 1) + (size t)⁻¹ * ((w 2 - p 0 * w 1) * (w 2 - p 0 * w 1)))
    have hs := size_pos t
    field_simp
    nlinarith [sq_nonneg (w 2-p 0*w 1)]
  rw [← riemannianEDistOf_standardEuclideanMetric]
  rw [edistOf_iInf,edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let c := γ.map f.continuous
  have hfm : ContMDiff J₀ (𝓡 2) 1 f := f.contDiff.contMDiff
  have hc : ContMDiff (𝓡∂ 1) (𝓡 2) 1 c := hfm.comp hγ
  refine (iInf_le_of_le c (iInf_le_of_le hc le_rfl)).trans ?_
  apply lintegral_mono
  intro u
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have eq : (c : unitInterval → Plane) = f ∘ γ := rfl
  rw [eq,mfderiv_comp_apply u (hfm.contMDiffAt.mdifferentiableAt one_ne_zero) (hγ.contMDiffAt.mdifferentiableAt one_ne_zero)]
  exact short _ _

theorem base_distance_lower (t : ℝ) (q q' : Q) :
    ENNReal.ofReal (dist (floorProjection q) (floorProjection q')) ≤ riemannianEDistOf (horizontalScale t) q q' := by
  obtain ⟨x,rfl⟩ : ∃ x, project x = q := Quotient.mk''_surjective q
  by_contra! bad
  let r := dist (floorProjection (project x)) (floorProjection q')
  have inside : q' ∈ riemannianBallOf (horizontalScale t) (project x) r := bad
  rw [← Metric.image_riemannianBallOf_of_coveringMap_localPullMetric (horizontalCover t) (horizontalScale t)
    (p := project) (isLocalDiffeomorph_orbitMk J₀ Lattice E) projection_cover.isCoveringMap (horizontal_pull t) x r] at inside
  obtain ⟨y,hy,rfl⟩ := inside
  have contrad := (ENNReal.ofReal_le_ofReal (floor_short x y)).trans
    ((edist_dist _ _).symm.le.trans (plane_short t x y))
  exact contrad.not_gt hy

end RicciFlowStacksProject.NilExample
end

/-! # Lifting a shortest flat-base segment with constant vertical correction -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry GC.Geometry Bundle Manifold Set
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)

/-- Its vertical velocity is x dy plus the constant residual r. -/
def liftSegment (p : E) (a b r u : ℝ) : E :=
  p + u • point a b (p 0*b+r) + u^2 • point 0 0 (a*b/2)

set_option backward.isDefEq.respectTransparency false in
theorem segment_bound (t : ℝ) (p : E) (a b r : ℝ) :
    riemannianEDistOf (horizontalScale t) (project p) (project (liftSegment p a b r 1)) ≤
      ENNReal.ofReal (Real.sqrt (a^2+b^2+(r/size t)^2)) := by
  let γ := project ∘ liftSegment p a b r
  let v := point a b (p 0*b+r)
  let w := point 0 0 (a*b/2)
  have hf : IsLocalDiffeomorph J₀ J₀ ∞ project := isLocalDiffeomorph_orbitMk J₀ Lattice E
  have smooth : ContDiff ℝ ∞ (liftSegment p a b r) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const)
  have curve : ContMDiff 𝓘(ℝ) J₀ 1 γ := (hf.contMDiff.of_le (by simp)).comp (smooth.contMDiff.of_le (by simp))
  have start : γ 0 = project p := by simp [γ,liftSegment]
  change riemannianEDistOf (horizontalScale t) (project p) (γ 1) ≤ _
  rw [← start]
  simpa using riemannianEDistOf_le_of_curve_speed_bound (horizontalScale t) (zero_le_one : (0:ℝ) ≤ 1) curve.contMDiffOn
    (C := Real.sqrt (a^2+b^2+(r/size t)^2)) (by
      intro u _
      have der : HasDerivAt (liftSegment p a b r) (v + (2*u) • w) u := by
        change HasDerivAt (fun x : ℝ => p+x • v+x^2 • w) _ u
        simpa [Pi.add_def] using ((((hasDerivAt_id u).smul_const v).const_add p).add
          (((hasDerivAt_id u).pow 2).smul_const w))
      change riemannianCurveSpeed (horizontalScale t) (project ∘ liftSegment p a b r) u ≤ _
      erw [riemannianCurveSpeed_comp _ (hf.contMDiff.mdifferentiable (by simp) _) der.differentiableAt,
        der.deriv,← localPullMetric_inner (horizontalScale t) project hf,horizontal_pull]
      apply Real.sqrt_le_sqrt
      change (size t)⁻¹ * weightedForm _ _ _ _ ≤ _
      simp [weightedForm_apply,weight,coordinateCoframe,Fin.sum_univ_three,v,w,liftSegment,point]
      have hs := size_pos t
      field_simp
      ring_nf
      rfl)

def shortDisplacement (x : ℝ) := x - round x

theorem floor_distance (p q : E) : dist (floorProjection (project p)) (floorProjection (project q)) =
    Real.sqrt ((shortDisplacement (q 0-p 0))^2+(shortDisplacement (q 1-p 1))^2) := by
  rw [dist_comm,PiLp.dist_eq_of_L2,Fin.sum_univ_two]
  congr 1
  have component (x y : ℝ) : dist (x:T) (y:T) ^ 2 = shortDisplacement (x-y) ^ 2 := by
    rw [dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,sq_abs]
    rfl
  exact congrArg₂ (·+·) (component _ _) (component _ _)

theorem base_distance_quadratic (t : ℝ) (p q : E) :
    riemannianEDistOf (horizontalScale t) (project p) (project q) ≤
      ENNReal.ofReal (Real.sqrt ((dist (floorProjection (project p)) (floorProjection (project q)))^2 + (1/(2*size t))^2)) := by
  let i := -round (q 0-p 0)
  let j := -round (q 1-p 1)
  let a := shortDisplacement (q 0-p 0)
  let b := shortDisplacement (q 1-p 1)
  let z := q 2 + (i:ℝ)*q 1 - (p 2 + p 0*b + a*b/2)
  let k := -round z
  let r := shortDisplacement z
  let A : Lattice := ⟨i,j,k⟩
  have end_eq : liftSegment p a b r 1 = translate A q := by
    ext m; fin_cases m <;> simp [A,liftSegment,translate,point,r,shortDisplacement,a,b,k,z,i,j] <;> ring
  have same : project (translate A q) = project q :=
    MulAction.orbitRel.Quotient.quotient_smul_eq (g := A) (a := q)
  have bound := segment_bound t p a b r
  rw [end_eq,same] at bound
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr : |r| ≤ 1 / 2 := abs_sub_round z
  have hs := size_pos t
  have hr' : |r/size t| ≤ 1/(2*size t) := by
    rw [abs_div, abs_of_pos hs, ← div_div]
    exact div_le_div_of_nonneg_right hr hs.le
  have h := sq_le_sq' ((abs_le.mp hr').1) ((abs_le.mp hr').2)
  rw [floor_distance,Real.sq_sqrt (by positivity)]
  apply Real.sqrt_le_sqrt
  change a^2+b^2+_ ≤ a^2+b^2+_
  linarith

theorem base_distance_upper (t : ℝ) (p q : E) :
    riemannianEDistOf (horizontalScale t) (project p) (project q) ≤
      ENNReal.ofReal (dist (floorProjection (project p)) (floorProjection (project q)) + 1/(2*size t)) := by
  refine (base_distance_quadratic t p q).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (Real.sqrt_le_iff).mpr
  have hs := size_pos t
  exact ⟨by positivity, by nlinarith [mul_nonneg (dist_nonneg (x := floorProjection (project p)) (y := floorProjection (project q))) (show 0 ≤ 1/(2*size t) by positivity)]⟩

end RicciFlowStacksProject.NilExample
end

/-! # The horizontal ruler sees the flat two-torus -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry GC.Geometry Set Filter Metric
open scoped Manifold Topology ENNReal
namespace RicciFlowStacksProject.NilExample
local instance : CompactSpace Q := compact_quotient
local instance : CompactSpace FlatBase := (PiLp.homeomorph 2 (fun _ : Fin 2 => T)).symm.compactSpace
local instance : Nonempty FlatBase := ⟨0⟩

def distanceToBase (t : ℝ) : ℝ := by
  letI := inducedMetricSpace (horizontalScale t)
  exact GromovHausdorff.ghDist Q FlatBase

/-- The bundle projection has distortion at most half a fiber circumference in the horizontal scale. -/
theorem horizontal_distortion (t : ℝ) (x y : Q) :
    |(riemannianEDistOf (horizontalScale t) x y).toReal - dist (floorProjection x) (floorProjection y)| ≤ 1/(2*size t) := by
  obtain ⟨p,rfl⟩ : ∃ p, project p = x := Quotient.mk''_surjective x
  obtain ⟨q,rfl⟩ : ∃ q, project q = y := Quotient.mk''_surjective y
  have hi := base_distance_upper t p q
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have hlow := ENNReal.toReal_mono hfin (base_distance_lower t (project p) (project q))
  have hupp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal dist_nonneg] at hlow
  rw [ENNReal.toReal_ofReal (by positivity [size_pos t])] at hupp
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

theorem base_bound (t : ℝ) : distanceToBase t ≤ 1/(4*size t) := by
  let := inducedMetricSpace (horizontalScale t)
  let f (x : (univ : Set Q)) := floorProjection x.val
  have h := GromovHausdorff.ghDist_le_of_approx_subsets (ε₁ := 0) (ε₂ := 1/(2*size t)) (ε₃ := 0) f
    (fun x => ⟨x,mem_univ x,(dist_self _).le⟩) (fun y => by
      obtain ⟨x,rfl⟩ := floor_onto y
      exact ⟨⟨x,mem_univ _⟩,(dist_self _).le⟩) (fun x y => horizontal_distortion t x.val y.val)
  exact h.trans_eq (by ring)

/-- In the ordinary compact Gromov–Hausdorff distance, the limit of the metrics g(t)/s(t) is the flat two-torus. -/
theorem flat_base_limit : Tendsto distanceToBase atTop (𝓝 0) := by
  apply squeeze_zero (fun t => (show 0 ≤ distanceToBase t from dist_nonneg)) base_bound
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (size_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))

end RicciFlowStacksProject.NilExample
end

/-! # Volume of the actual quotient from an injective half-open fundamental cube -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates GC.Geometry Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology BigOperators
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩
local instance : CompactSpace Q := compact_quotient

def cell : Set E := {p | ∀ i, p i ∈ Ico (0:ℝ) 1}
theorem cell_measurable : MeasurableSet cell := by
  have eq : cell = ⋂ i : Fin 3, (fun p : E => p i) ⁻¹' Ico (0:ℝ) 1 := by ext; simp [cell]
  rw [eq]; exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico

theorem cell_covers : project '' cell = univ := by
  apply eq_univ_of_forall; intro q
  obtain ⟨p,rfl⟩ : ∃ p, project p = q := Quotient.mk''_surjective q
  obtain ⟨a,h⟩ := reduce_to_cube p
  exact ⟨translate a p,h,MulAction.orbitRel.Quotient.quotient_smul_eq (g := a) (a := p)⟩

theorem cell_injective : InjOn project cell := by
  intro p hp q hq eq
  have rel : MulAction.orbitRel Lattice E p q := Quotient.exact eq
  obtain ⟨a,ha⟩ := rel
  change translate a q = p at ha
  subst p
  have integer_zero (a : ℤ) (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) (hw : (a:ℝ)+v ∈ Ico (0:ℝ) 1) : a = 0 := by
    have F := Int.floor_eq_zero_iff.mpr hw
    rw [add_comm,Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr hv,zero_add] at F
    exact F
  have hx := integer_zero a.x _ (hq 0) (hp 0)
  have hy := integer_zero a.y _ (hq 1) (hp 1)
  have hz := integer_zero a.z _ (hq 2) (by simpa only [translate_z,hx,Int.cast_zero,zero_mul,add_zero] using hp 2)
  ext i; fin_cases i <;> simp [translate,point,hx,hy,hz]

set_option backward.isDefEq.respectTransparency false in
theorem cell_density (p : E) :
    (Measure.addHaarScalarFactor (modelHaar : Measure E) volume : ℝ) *
      paramDensity (bundleFlow 0) project p = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let B := (weightedForm 1 p).toBilinForm
  have h := modelHaarScalarFactor_mul_sqrt_det_toMatrix B b
  have eq : paramGramMatrix (bundleFlow 0) project p = LinearMap.BilinForm.toMatrix (chartModelBasis E) B := by
    ext i j
    rw [paramGramMatrix_apply,← localPullMetric_inner (bundleFlow 0) project (isLocalDiffeomorph_orbitMk J₀ Lattice E),bundle_pullback,LinearMap.BilinForm.toMatrix_apply]
    change weightedForm (size 0) p _ _ = weightedForm 1 p _ _
    simp [size]
  rw [paramDensity_apply,eq,h]
  have mat : LinearMap.BilinForm.toMatrix b.toBasis B = !![1,0,0;0,1+(p 0)^2,-p 0;0,-p 0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.BilinForm.toMatrix_apply,B,b,weightedForm_apply,weight,coordinateCoframe,Fin.sum_univ_three]
    ring
  rw [mat,Matrix.det_fin_three]
  simp
  ring_nf

theorem quotient_image_volume {K : Set E} (hK : MeasurableSet K) (hsub : K ⊆ cell) :
    riemannianVolumeMeasure J₀ Q (bundleFlow 0) (project '' K) = volume K := by
  have hf : IsLocalDiffeomorph J₀ J₀ ∞ project := isLocalDiffeomorph_orbitMk J₀ Lattice E
  rw [riemannianVolumeMeasure_image_eq (U := univ) _ isOpen_univ hK (subset_univ _)
    (hf.contMDiff.of_le (by simp)).contMDiffOn (cell_injective.mono hsub)]
  rw [show (modelHaar : Measure E) = _ from (modelHaar : Measure E).isAddLeftInvariant_eq_smul volume]
  rw [Measure.restrict_smul,lintegral_smul_measure]
  change (Measure.addHaarScalarFactor (modelHaar : Measure E) volume : ℝ≥0∞) * (∫⁻ a in K, ENNReal.ofReal (paramDensity (bundleFlow 0) project a) ∂volume) = _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have eq (p : E) : (Measure.addHaarScalarFactor (modelHaar : Measure E) volume : ℝ≥0∞) *
      ENNReal.ofReal (paramDensity (bundleFlow 0) project p) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _),cell_density,ENNReal.ofReal_one]
  simp_rw [eq]
  simp

end RicciFlowStacksProject.NilExample
end

/-! # The normalized Riemannian measure projects to uniform flat-torus area -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.Measure GC.Geometry Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology BigOperators
namespace RicciFlowStacksProject.NilExample
local notation "E" => ModelCoordinates
local notation "J₀" => (𝓡 3)
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩
local instance : CompactSpace Q := compact_quotient

theorem coordinates_preserve_volume : MeasurePreserving (EuclideanSpace.equiv (Fin 3) ℝ)
    volume (volume : Measure (Fin 3 → ℝ)) := by
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable,?_⟩
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume,Module.Basis.map_addHaar]
  have hb : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv =
      Pi.basisFun ℝ (Fin 3) := by
    apply Module.Basis.eq_of_apply_eq
    intro i; ext j; simp [Pi.single_apply]
  rw [hb, Module.Basis.addHaar_def,Module.Basis.parallelepiped_basisFun,addHaarMeasure_eq_volume_pi]

theorem base_continuous : Continuous base := by
  apply continuous_quot_lift
  exact ((AddCircle.continuous_mk' (1:ℝ)).comp (PiLp.continuous_apply 2 _ 0)).prodMk
    ((AddCircle.continuous_mk' (1:ℝ)).comp (PiLp.continuous_apply 2 _ 1))

private def periodPart (A : Set T) : Set ℝ := (fun x : ℝ => (x:T)) ⁻¹' A ∩ Ico 0 1

private theorem period_measurable {A : Set T} (h : MeasurableSet A) :
    MeasurableSet (periodPart A) := (AddCircle.measurable_mk' h).inter measurableSet_Ico

private theorem period_volume {A : Set T} (h : MeasurableSet A) :
    volume (periodPart A) = volume A := by
  have m := (AddCircle.measurePreserving_mk 1 0).map_eq
  rw [zero_add,← restrict_Ico_eq_restrict_Ioc] at m
  simpa only [periodPart,Measure.map_apply AddCircle.measurable_mk' h,Measure.restrict_apply (AddCircle.measurable_mk' h)] using congrArg (fun μ : Measure T => μ A) m

/-- The complete vertical period lies over each pair of chosen horizontal coordinates. -/
theorem initial_base_rectangle (A B : Set T) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    riemannianVolumeMeasure J₀ Q (bundleFlow 0) (base ⁻¹' (A ×ˢ B)) = volume A * volume B := by
  let parts : Fin 3 → Set ℝ := ![periodPart A,periodPart B,Ico 0 1]
  let C := univ.pi parts
  let K := (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' C
  have hmC : MeasurableSet C := MeasurableSet.univ_pi fun i => by
    fin_cases i
    exacts [period_measurable hA,period_measurable hB,measurableSet_Ico]
  have hpK (p : E) : p ∈ K ↔ p 0 ∈ periodPart A ∧ p 1 ∈ periodPart B ∧ p 2 ∈ Ico (0:ℝ) 1 := by
    simp [K,C,parts,Fin.forall_fin_succ]
  have sub : K ⊆ cell := by
    intro p hp i
    obtain ⟨a,b,c⟩ := (hpK p).mp hp
    fin_cases i; exacts [a.2,b.2,c]
  have im : project '' K = base ⁻¹' (A ×ˢ B) := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,b,_⟩ := (hpK p).mp hp
      exact ⟨a.1,b.1⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ : q ∈ project '' cell := by rw [cell_covers]; trivial
      exact ⟨p,(hpK p).mpr ⟨⟨h.1,hp 0⟩,⟨h.2,hp 1⟩,hp 2⟩,rfl⟩
  rw [← im,quotient_image_volume (coordinates_preserve_volume.measurable hmC) sub]
  change volume ((EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' C) = _
  rw [coordinates_preserve_volume.measure_preimage hmC.nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => volume) (univ.pi parts) = _
  rw [Measure.pi_pi,Fin.prod_univ_three]
  change volume (periodPart A)*volume (periodPart B)*volume (Ico (0:ℝ) 1) = _
  rw [period_volume hA,period_volume hB,Real.volume_Ico]; simp

theorem initial_base_area : Measure.map base (riemannianVolumeMeasure J₀ Q (bundleFlow 0)) =
    (volume : Measure T).prod volume := by
  symm
  apply Measure.prod_eq; intro A B hA hB
  rw [Measure.map_apply base_continuous.measurable (hA.prod hB)]
  exact initial_base_rectangle A B hA hB

theorem base_area (t : ℝ) : Measure.map base (riemannianVolumeMeasure J₀ Q (bundleFlow t)) =
    ENNReal.ofReal (Real.sqrt (size t)) • (volume : Measure T).prod volume := by
  rw [bundle_volume_measure,Measure.map_smul _ base_continuous.measurable.aemeasurable,initial_base_area]

theorem initial_volume_one : initialVolume = 1 := by
  have h := initial_base_rectangle univ univ MeasurableSet.univ MeasurableSet.univ
  simp at h
  simp [initialVolume,h]

/-- Dividing by total volume gives the same probability area for every time, on every Borel subset of the torus. -/
theorem normalized_base_area (t : ℝ) :
    Measure.map base (((riemannianVolumeMeasure J₀ Q (bundleFlow t)) univ)⁻¹ •
      riemannianVolumeMeasure J₀ Q (bundleFlow t)) = (volume : Measure T).prod volume := by
  have mass := initial_base_rectangle univ univ MeasurableSet.univ MeasurableSet.univ
  simp at mass
  have tot : (riemannianVolumeMeasure J₀ Q (bundleFlow t)) univ = ENNReal.ofReal (Real.sqrt (size t)) := by
    rw [bundle_volume_measure,Measure.smul_apply,smul_eq_mul,mass,mul_one]
  rw [tot,Measure.map_smul _ base_continuous.measurable.aemeasurable,base_area,smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (size_pos t))) ENNReal.ofReal_ne_top,one_smul]

end RicciFlowStacksProject.NilExample
end

/-! # One projection witnesses the limiting metric and the limiting probability measure -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.Measure GC.Geometry Manifold Set Filter MeasureTheory
open scoped Manifold ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local notation "J₀" => (𝓡 3)
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩
local instance : MeasurableSpace FlatBase := borel FlatBase
local instance : BorelSpace FlatBase := ⟨rfl⟩
local instance : CompactSpace Q := compact_quotient

def asFlat (z : T × T) : FlatBase := WithLp.toLp 2 ![z.1,z.2]
theorem continuous_asFlat : Continuous asFlat := by
  refine (PiLp.homeomorph 2 (fun _ : Fin 2 => T)).symm.continuous.comp ?_
  apply continuous_pi; intro i; fin_cases i; exacts [continuous_fst,continuous_snd]

/-- Product Haar measure, transported to the square torus with its product Euclidean distance. -/
def flatArea : Measure FlatBase := Measure.map asFlat ((volume : Measure T).prod volume)

theorem flatArea_univ : flatArea univ = 1 := by
  rw [flatArea,Measure.map_apply continuous_asFlat.measurable MeasurableSet.univ,preimage_univ,← univ_prod_univ,Measure.prod_prod]
  simp

def probabilityOn (g : SmoothRiemannianMetric J₀ Q) : Measure Q :=
  ((riemannianVolumeMeasure J₀ Q g) univ)⁻¹ • riemannianVolumeMeasure J₀ Q g

theorem probability_scaling (g : SmoothRiemannianMetric J₀ Q) {c : ℝ} (hc : 0 < c) :
    probabilityOn (scaleMetric c hc g) = probabilityOn g := by
  let k := ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ ModelCoordinates
  have hk : k ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hc))
  have hk' : k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  unfold probabilityOn
  rw [volume_scaleMetric]
  change (((k • riemannianVolumeMeasure J₀ Q g) univ)⁻¹ • k • riemannianVolumeMeasure J₀ Q g) = _
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.mul_inv (Or.inl hk) (Or.inl hk'),smul_smul]
  congr 1
  rw [mul_comm k⁻¹, mul_assoc, ENNReal.inv_mul_cancel hk hk',mul_one]

theorem base_probability_at_horizontal_scale (t : ℝ) :
    Measure.map floorProjection (probabilityOn (horizontalScale t)) = flatArea := by
  rw [horizontalScale,probability_scaling]
  change Measure.map (asFlat ∘ base) (probabilityOn (bundleFlow t)) = _
  rw [← Measure.map_map continuous_asFlat.measurable base_continuous.measurable]
  exact congrArg (Measure.map asFlat) (normalized_base_area t)

/-- The same surjection gives vanishing uniform distance error and exactly uniform flat area. -/
theorem measured_base_limit :
    Function.Surjective floorProjection ∧
    (∀ t, Measure.map floorProjection (probabilityOn (horizontalScale t)) = flatArea) ∧
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ x y : Q,
      |(riemannianEDistOf (horizontalScale t) x y).toReal - dist (floorProjection x) (floorProjection y)| < ε := by
  refine ⟨floor_onto,base_probability_at_horizontal_scale,?_⟩
  intro ε hε
  have h : Tendsto (fun t => 1/(2*size t)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (size_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [h.eventually_lt_const hε] with t ht x y
  exact (horizontal_distortion t x y).trans_lt ht

end RicciFlowStacksProject.NilExample
end

/-! # The mass seen by a ball on the horizontally rescaled Nil manifold -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.Measure GC.Geometry Set Filter MeasureTheory
open scoped Manifold ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local instance : CompactSpace Q := compact_quotient
local instance : MeasurableSpace FlatBase := borel FlatBase
local instance : BorelSpace FlatBase := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩

theorem projection_preimage_area (t : ℝ) {A : Set FlatBase} (hA : MeasurableSet A) :
    probabilityOn (horizontalScale t) (floorProjection ⁻¹' A) = flatArea A := by
  have hc : Continuous floorProjection := continuous_asFlat.comp base_continuous
  rw [← Measure.map_apply hc.measurable hA,base_probability_at_horizontal_scale]

theorem ball_area_bounds (t : ℝ) (q : Q) (r : ℝ) :
    flatArea (Metric.ball (floorProjection q) (r-1/(2*size t))) ≤
      probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) q r) ∧
    probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) q r) ≤
      flatArea (Metric.ball (floorProjection q) r) := by
  let := inducedMetricSpace (horizontalScale t)
  rw [← inducedMetricSpace_ball]
  constructor
  · rw [← projection_preimage_area t Metric.isOpen_ball.measurableSet]
    apply measure_mono; intro y hy
    have h := (abs_le.mp (horizontal_distortion t y q)).2
    change dist y q - dist (floorProjection y) (floorProjection q) ≤ _ at h
    change dist (floorProjection y) (floorProjection q) < _ at hy
    change dist y q < r
    linarith
  · rw [← projection_preimage_area t Metric.isOpen_ball.measurableSet]
    apply measure_mono; intro y hy
    have h := base_distance_lower t y q
    have hfinite : riemannianEDistOf (horizontalScale t) y q ≠ ⊤ := edist_ne_top y q
    have hreal := ENNReal.toReal_mono hfinite h
    rw [ENNReal.toReal_ofReal dist_nonneg] at hreal
    exact hreal.trans_lt hy

/-- Open balls of every fixed radius converge in probability mass to their flat base disks. -/
theorem ball_mass_to_area (q : Q) (r : ℝ) :
    Tendsto (fun t => probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) q r))
      atTop (𝓝 (flatArea (Metric.ball (floorProjection q) r))) := by
  let c := floorProjection q
  let gap (n : ℕ) := 1 / ((n:ℝ)+1)
  let disks (n : ℕ) := Metric.ball c (r-gap n)
  have dec : Antitone gap := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have mono : Monotone disks := fun i j h => Metric.ball_subset_ball (sub_le_sub_left (dec h) _)
  have small : Tendsto gap atTop (𝓝 0) := by
    simpa [gap,one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have cover : ⋃ n, disks n = Metric.ball c r := by
    apply Subset.antisymm
    · apply iUnion_subset; intro n
      apply Metric.ball_subset_ball
      have : 0 ≤ gap n := by dsimp [gap]; positivity
      linarith
    · intro y hy
      have hl := Metric.mem_ball.mp hy
      obtain ⟨n,hn⟩ := (small.eventually_lt_const (sub_pos.mpr hl)).exists
      exact mem_iUnion.mpr ⟨n,Metric.mem_ball.mpr (by linarith)⟩
  have limit := tendsto_measure_iUnion_atTop (μ := flatArea) mono
  rw [cover] at limit
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have above : ∀ᶠ n : ℕ in atTop, a < flatArea (disks n) := limit (Ioi_mem_nhds ha)
    obtain ⟨n,hn⟩ := above.exists
    have hgap : 0 < gap n := by dsimp [gap]; positivity
    have err : Tendsto (fun t => 1/(2*size t)) atTop (𝓝 0) := by
      simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (size_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    filter_upwards [err.eventually_lt_const hgap] with t ht
    exact hn.trans_le ((measure_mono (Metric.ball_subset_ball (sub_le_sub_left ht.le r))).trans (ball_area_bounds t q r).1)
  · intro b hb
    exact Eventually.of_forall fun t => (ball_area_bounds t q r).2.trans_lt hb

end RicciFlowStacksProject.NilExample
end

/-! # The exact disk visible from the marked origin -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter MeasureTheory
open scoped Manifold ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local instance : MeasurableSpace FlatBase := borel FlatBase
local instance : BorelSpace FlatBase := ⟨rfl⟩

/-- In the fundamental square the torus norm is ordinary Euclidean distance to its central mark. -/
theorem marked_disk_area (r : ℝ) (hr : r ≤ 1/2) :
    flatArea (Metric.ball 0 r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  let I := Ioc (-(1/2):ℝ) (1/2)
  let circle (x : ℝ) := (x : T)
  let square := I ×ˢ I
  let π := Prod.map circle circle
  let e := Complex.measurableEquivRealProd
  have hm : MeasurePreserving circle (volume.restrict I) (volume : Measure T) := by
    convert! AddCircle.measurePreserving_mk 1 (-(1/2)) using 2
    norm_num [I]
  have hprod := hm.prod hm
  have hsource : ((volume : Measure ℝ).prod volume).restrict square =
      (volume.restrict I).prod (volume.restrict I) := (Measure.prod_restrict _ _).symm
  have hpush : Measure.map (asFlat ∘ π) (((volume : Measure ℝ).prod volume).restrict square) = flatArea := by
    rw [hsource,← Measure.map_map continuous_asFlat.measurable hprod.measurable]
    exact congrArg (Measure.map asFlat) hprod.map_eq
  let B := Metric.ball (0 : FlatBase) r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have calc_norm (z : ℂ) (hz : e z ∈ square) : dist ((asFlat ∘ π) (e z)) 0 = ‖z‖ := by
    have sc (x : ℝ) (h : x ∈ I) : dist (circle x) 0 = |x| := by
      rw [dist_zero_right]
      apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      simp only [abs_one]
      exact abs_le.mpr ⟨h.1.le,h.2⟩
    rw [PiLp.dist_eq_of_L2,Fin.sum_univ_two]
    change Real.sqrt (dist (circle z.re) 0 ^2 + dist (circle z.im) 0 ^2) = ‖z‖
    rw [sc z.re hz.1,sc z.im hz.2,sq_abs,sq_abs,Complex.norm_def,Complex.normSq_apply]
    ring_nf
  have pre : e ⁻¹' ((asFlat ∘ π) ⁻¹' B ∩ square) = Metric.ball (0:ℂ) r := by
    ext z; constructor
    · rintro ⟨h,hz⟩
      change dist ((asFlat ∘ π) (e z)) 0 < r at h
      simpa only [Metric.mem_ball,dist_zero_right] using (calc_norm z hz) ▸ h
    · intro h
      have bound : ‖z‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using h
      have H (x : ℝ) (hx : |x| ≤ ‖z‖) : x ∈ I := by
        have := abs_lt.mp (hx.trans_lt (bound.trans_le hr))
        exact ⟨this.1,this.2.le⟩
      have hz : e z ∈ square := ⟨H _ (Complex.abs_re_le_norm _),H _ (Complex.abs_im_le_norm _)⟩
      exact ⟨show dist ((asFlat ∘ π) (e z)) 0 < r from (calc_norm z hz).trans_lt bound,hz⟩
  have hs : MeasurableSet square := measurableSet_Ioc.prod measurableSet_Ioc
  have hmeas := continuous_asFlat.measurable.comp hprod.measurable
  change flatArea B = _
  rw [← hpush,Measure.map_apply hmeas hB,Measure.restrict_apply (hmeas hB),← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.measure_preimage (((hmeas hB).inter hs).nullMeasurableSet)]
  change volume (e ⁻¹' ((asFlat ∘ π) ⁻¹' B ∩ square)) = _
  rw [pre,Complex.volume_ball]

/-- A physical ball in the horizontal metric sees this precise fraction of the total volume. -/
theorem limit_disk_fraction (r : ℝ) (hr : r ≤ 1/2) :
    Tendsto (fun t => probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) (project 0) r))
      atTop (𝓝 (ENNReal.ofReal r ^ 2 * NNReal.pi)) := by
  have mark : floorProjection (project 0) = 0 := by ext i; fin_cases i <;> simp [floorProjection,base_project]
  simpa only [mark,marked_disk_area r hr] using ball_mass_to_area (project 0) r

end RicciFlowStacksProject.NilExample
end

/-! # A finite-time area error of at most π/(4s²) -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter MeasureTheory
open scoped Manifold ENNReal Topology
namespace RicciFlowStacksProject.NilExample
local instance : MeasurableSpace FlatBase := borel FlatBase
local instance : BorelSpace FlatBase := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩
local instance : CompactSpace Q := compact_quotient

/-- Keep the squared speed of the lifted shortest segment. -/
theorem full_fibers_over_inner_disk (t : ℝ) (q : Q) {r : ℝ} (hr : 0 < r) :
    floorProjection ⁻¹' Metric.ball (floorProjection q) (Real.sqrt (r^2-(1/(2*size t))^2)) ⊆
      riemannianBallOf (horizontalScale t) q r := by
  obtain ⟨p,rfl⟩ : ∃ p, project p = q := Quotient.mk''_surjective q
  intro y hy
  obtain ⟨z,rfl⟩ : ∃ z, project z = y := Quotient.mk''_surjective y
  have h := Metric.mem_ball.mp hy
  rw [dist_comm] at h
  have positive := Real.sqrt_pos.mp ((dist_nonneg).trans_lt h)
  have sq_lt := (sq_lt_sq₀ (dist_nonneg) (Real.sqrt_nonneg _)).mpr h
  rw [Real.sq_sqrt positive.le] at sq_lt
  have small : Real.sqrt ((dist (floorProjection (project p)) (floorProjection (project z)))^2+
      (1/(2*size t))^2) < r := (Real.sqrt_lt (by positivity) hr.le).mpr (by linarith)
  exact (base_distance_quadratic t p z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr small)

/-- An exact, finite-time bracket for the volume fraction in a true three-dimensional ball. -/
theorem finite_disk_bounds (t r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    ENNReal.ofReal (r^2-(1/(2*size t))^2) * NNReal.pi ≤
      probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) (project 0) r) ∧
    probabilityOn (horizontalScale t) (riemannianBallOf (horizontalScale t) (project 0) r) ≤
      ENNReal.ofReal r ^ 2 * NNReal.pi := by
  have mark : floorProjection (project 0) = 0 := by ext i; fin_cases i <;> simp [floorProjection,base_project]
  constructor
  · have h := measure_mono (μ := probabilityOn (horizontalScale t)) (full_fibers_over_inner_disk t (project 0) hr)
    rw [projection_preimage_area _ Metric.isOpen_ball.measurableSet,mark] at h
    have hsmall : Real.sqrt (r^2-(1/(2*size t))^2) ≤ r :=
      (Real.sqrt_le_iff.mpr ⟨hr.le,sub_le_self _ (sq_nonneg _)⟩)
    rw [marked_disk_area _ (hsmall.trans hr')] at h
    by_cases hpos : 0 ≤ r^2-(1/(2*size t))^2
    · rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _, Real.sq_sqrt hpos] at h
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos),zero_mul]; exact zero_le
  · simpa only [mark,marked_disk_area r hr'] using (ball_area_bounds t (project 0) r).2

end RicciFlowStacksProject.NilExample
end

#print axioms RicciFlowStacksProject.NilExample.cell_covers
#print axioms RicciFlowStacksProject.NilExample.cell_injective
#print axioms RicciFlowStacksProject.NilExample.cell_density
#print axioms RicciFlowStacksProject.NilExample.quotient_image_volume
#print axioms RicciFlowStacksProject.NilExample.initial_base_rectangle
#print axioms RicciFlowStacksProject.NilExample.initial_base_area
#print axioms RicciFlowStacksProject.NilExample.initial_volume_one
#print axioms RicciFlowStacksProject.NilExample.probability_scaling
#print axioms RicciFlowStacksProject.NilExample.base_probability_at_horizontal_scale
#print axioms RicciFlowStacksProject.NilExample.measured_base_limit
#print axioms RicciFlowStacksProject.NilExample.ball_area_bounds
#print axioms RicciFlowStacksProject.NilExample.ball_mass_to_area
#print axioms RicciFlowStacksProject.NilExample.marked_disk_area
#print axioms RicciFlowStacksProject.NilExample.limit_disk_fraction
#print axioms RicciFlowStacksProject.NilExample.base_distance_quadratic
#print axioms RicciFlowStacksProject.NilExample.finite_disk_bounds
