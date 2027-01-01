import IndexTheory.Donaldson.ComplexProjectiveLink
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Tactic.Linter

/-!
# Complex projective space is obtained by attaching one top disk

For a complex normed space `E`, the map `v ↦ [v : 1 - ‖v‖]` from the closed unit
ball of `E` to `ℙ(E × ℂ)` restricts on the unit sphere to the actual weight-one
Hopf projection followed by the hyperplane inclusion `[v] ↦ [v : 0]`. In finite
dimensions the resulting square is a pushout of topological spaces.

The weight-one circle acts properly on the unit sphere, so complex
projectivization is Hausdorff; this is what makes the compact characteristic map
a quotient map. No homology computation or fundamental class is asserted here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveDiskAttachment
open Metric Topology Filter CategoryTheory CategoryTheory.Limits
open IndexTheory.Donaldson.ComplexProjectiveLink
open DifferentialGeometry.ProjectiveSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The compact circle acts properly on the unit sphere. -/
instance circleSphereProperSMul : ProperSMul Circle (UnitSphere E) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 _ _ _ => ?_⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst) (by simp)
  exact ⟨g, hg⟩

/-- Complex projectivization is Hausdorff, as the quotient of the unit sphere by
the proper weight-one circle action. -/
instance t2Space_projectivization : T2Space (Projectivization ℂ E) :=
  T2Space.of_injective_continuous (quotientHomeomorph (E := E)).symm.injective
    (quotientHomeomorph (E := E)).symm.continuous

/-- The hyperplane at infinity `[v] ↦ [v : 0]`. -/
def hyperplaneInclusion : Projectivization ℂ E → Projectivization ℂ (E × ℂ) :=
  Projectivization.map (LinearMap.inl ℂ E ℂ) (fun _ _ h => congrArg Prod.fst h)

@[simp] theorem hyperplaneInclusion_mk (v : E) (hv : v ≠ 0) :
    hyperplaneInclusion (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (v, (0 : ℂ)) (fun h => hv (congrArg Prod.fst h)) := rfl

@[fun_prop] theorem continuous_hyperplaneInclusion :
    Continuous (hyperplaneInclusion (E := E)) :=
  continuous_map _ _ (ContinuousLinearMap.inl ℂ E ℂ).continuous

theorem hyperplaneInclusion_injective : Function.Injective (hyperplaneInclusion (E := E)) :=
  Projectivization.map_injective _ _

omit [NormedSpace ℂ E] in
private theorem diskVector_ne_zero (v : E) :
    ((v, ((1 - ‖v‖ : ℝ) : ℂ)) : E × ℂ) ≠ 0 := by
  intro h
  have hv : v = 0 := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  simp [hv] at ht

/-- The characteristic map of the top cell, `v ↦ [v : 1 - ‖v‖]`. -/
def diskCharacteristicMap (v : closedBall (0 : E) 1) : Projectivization ℂ (E × ℂ) :=
  Projectivization.mk ℂ ((v : E), ((1 - ‖(v : E)‖ : ℝ) : ℂ)) (diskVector_ne_zero (v : E))

@[fun_prop] theorem continuous_diskCharacteristicMap :
    Continuous (diskCharacteristicMap (E := E)) :=
  (continuous_mk' ℂ (E × ℂ)).comp
    ((continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_subtype_val.norm))).subtype_mk _)

/-- On the unit sphere the characteristic map is the Hopf projection followed by
the hyperplane inclusion. -/
theorem diskCharacteristicMap_sphere (x : UnitSphere E) :
    diskCharacteristicMap ⟨(x : E), sphere_subset_closedBall x.prop⟩ =
      hyperplaneInclusion (projection x) := by
  change Projectivization.mk ℂ ((x : E), ((1 - ‖(x : E)‖ : ℝ) : ℂ)) _ =
    Projectivization.mk ℂ ((x : E), (0 : ℂ)) _
  congr 1
  exact Prod.ext rfl (by simp [mem_sphere_zero_iff_norm.mp x.prop])

/-- The characteristic map identifies two ball points exactly when they are equal,
or both lie on the unit sphere in one weight-one circle orbit. -/
theorem diskCharacteristicMap_eq_iff (x y : closedBall (0 : E) 1) :
    diskCharacteristicMap x = diskCharacteristicMap y ↔
      x = y ∨ ‖(x : E)‖ = 1 ∧ ∃ z : Circle, (x : E) = (z : ℂ) • (y : E) := by
  rw [diskCharacteristicMap, diskCharacteristicMap, Projectivization.mk_eq_mk_iff']
  have hx := mem_closedBall_zero_iff.mp x.prop
  have hy := mem_closedBall_zero_iff.mp y.prop
  constructor
  · rintro ⟨a, ha⟩
    have hv : a • (y : E) = (x : E) := congrArg Prod.fst ha
    have ht : a * ((1 - ‖(y : E)‖ : ℝ) : ℂ) = ((1 - ‖(x : E)‖ : ℝ) : ℂ) :=
      congrArg Prod.snd ha
    have hn : ‖(x : E)‖ = ‖a‖ * ‖(y : E)‖ := by rw [← hv, norm_smul]
    rcases eq_or_lt_of_le hy with hy1 | hy1
    · have hx1 : ‖(x : E)‖ = 1 := by
        rw [hy1, sub_self, Complex.ofReal_zero, mul_zero] at ht
        have := (Complex.ofReal_eq_zero.mp ht.symm)
        linarith
      have ha1 : ‖a‖ = 1 := by rw [hx1, hy1, mul_one] at hn; exact hn.symm
      exact Or.inr ⟨hx1, ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩, hv.symm⟩
    · have hr : (1 - ‖(y : E)‖ : ℝ) ≠ 0 := by linarith
      have haeq : a = (((1 - ‖(x : E)‖) / (1 - ‖(y : E)‖) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hr) ht
      have hnorm : ‖a‖ = (1 - ‖(x : E)‖) / (1 - ‖(y : E)‖) := by
        rw [haeq, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (by linarith) (by linarith))]
      have hsr : 1 - ‖(x : E)‖ = 1 - ‖(y : E)‖ := by
        rw [hnorm] at hn
        field_simp at hn
        linarith
      have ha1 : a = 1 := by rw [haeq, hsr, div_self hr, Complex.ofReal_one]
      exact Or.inl (Subtype.ext (by rw [← hv, ha1, one_smul]))
  · rintro (rfl | ⟨hx1, z, hxz⟩)
    · exact ⟨1, by simp⟩
    · have hy1 : ‖(y : E)‖ = 1 := by
        rw [hxz, norm_smul, Circle.norm_coe, one_mul] at hx1
        exact hx1
      exact ⟨(z : ℂ), Prod.ext hxz.symm (by simp [hx1, hy1])⟩

/-- Every point of `ℙ(E × ℂ)` is in the image of the closed ball. -/
theorem diskCharacteristicMap_surjective :
    Function.Surjective (diskCharacteristicMap (E := E)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨w, t⟩ := v
    obtain ⟨c, hc1, hct⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * t = ((‖t‖ : ℝ) : ℂ) := by
      by_cases ht0 : t = 0
      · exact ⟨1, by simp, by simp [ht0]⟩
      · have hn : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht0)
        refine ⟨(starRingEnd ℂ t) / (‖t‖ : ℂ), ?_, ?_⟩
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
            (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ht0)]
        · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn, pow_two]
    have hs : 0 < ‖w‖ + ‖t‖ := by
      rcases (norm_nonneg w).lt_or_eq with h | h
      · linarith [norm_nonneg t]
      · rcases (norm_nonneg t).lt_or_eq with h' | h'
        · linarith
        · exact absurd (Prod.ext (norm_eq_zero.mp h.symm) (norm_eq_zero.mp h'.symm)) hv
    set s := ‖w‖ + ‖t‖ with hsdef
    have hxn : ‖(((s⁻¹ : ℝ) : ℂ) * c) • w‖ = s⁻¹ * ‖w‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        hc1, mul_one]
    have hxb : (((s⁻¹ : ℝ) : ℂ) * c) • w ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hxn, inv_mul_le_iff₀ hs, mul_one]
      linarith [norm_nonneg t]
    refine ⟨⟨_, hxb⟩, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨((s⁻¹ : ℝ) : ℂ) * c, Prod.ext rfl ?_⟩⟩
    change ((s⁻¹ : ℝ) : ℂ) * c * t = ((1 - ‖(((s⁻¹ : ℝ) : ℂ) * c) • w‖ : ℝ) : ℂ)
    rw [hxn, mul_assoc, hct, ← Complex.ofReal_mul]
    congr 1
    field_simp
    linarith

/-- A point of the ball lands on the hyperplane at infinity exactly on the sphere. -/
theorem diskCharacteristicMap_mem_range_hyperplaneInclusion_iff (x : closedBall (0 : E) 1) :
    diskCharacteristicMap x ∈ Set.range hyperplaneInclusion ↔ ‖(x : E)‖ = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h v hv =>
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hp.symm
      have ht : a * (0 : ℂ) = ((1 - ‖(x : E)‖ : ℝ) : ℂ) := congrArg Prod.snd ha
      rw [mul_zero] at ht
      have := Complex.ofReal_eq_zero.mp ht.symm
      linarith
  · intro hx
    exact ⟨projection ⟨(x : E), mem_sphere_zero_iff_norm.mpr hx⟩,
      (diskCharacteristicMap_sphere ⟨(x : E), mem_sphere_zero_iff_norm.mpr hx⟩).symm⟩

variable [FiniteDimensional ℂ E]

theorem isQuotientMap_diskCharacteristicMap :
    IsQuotientMap (diskCharacteristicMap (E := E)) :=
  continuous_diskCharacteristicMap.isClosedMap.isQuotientMap
    continuous_diskCharacteristicMap diskCharacteristicMap_surjective

end IndexTheory.Index.ComplexProjectiveDiskAttachment

namespace IndexTheory.Index.ComplexProjectiveDiskAttachment
open Metric Topology CategoryTheory CategoryTheory.Limits
open IndexTheory.Donaldson.ComplexProjectiveLink
open DifferentialGeometry.ProjectiveSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inclusion of the unit sphere as the boundary of the closed unit ball. -/
def sphereInclusion : TopCat.of (sphere (0 : E) 1) ⟶ TopCat.of (closedBall (0 : E) 1) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, sphere_subset_closedBall x.prop⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The attaching map of the top cell: the actual weight-one Hopf projection. -/
def attachingMap : TopCat.of (sphere (0 : E) 1) ⟶ TopCat.of (Projectivization ℂ E) :=
  TopCat.ofHom ⟨projection, continuous_projection⟩

/-- The characteristic map of the top cell as a morphism of spaces. -/
def cellMap : TopCat.of (closedBall (0 : E) 1) ⟶ TopCat.of (Projectivization ℂ (E × ℂ)) :=
  TopCat.ofHom ⟨diskCharacteristicMap, continuous_diskCharacteristicMap⟩

/-- The hyperplane inclusion as a morphism of spaces. -/
def hyperplaneMap :
    TopCat.of (Projectivization ℂ E) ⟶ TopCat.of (Projectivization ℂ (E × ℂ)) :=
  TopCat.ofHom ⟨hyperplaneInclusion, continuous_hyperplaneInclusion⟩

@[reassoc (attr := simp)]
theorem attachingMap_comm :
    sphereInclusion E ≫ cellMap E = attachingMap E ≫ hyperplaneMap E := by
  ext x
  exact diskCharacteristicMap_sphere x

/-- `ℙ(E × ℂ)` is the pushout of the closed ball along its boundary sphere and the
Hopf projection onto the hyperplane `ℙ(E)`. -/
theorem diskAttachment_isPushout [FiniteDimensional ℂ E] :
    IsPushout (sphereInclusion E) (attachingMap E) (cellMap E) (hyperplaneMap E) := by
  refine ⟨⟨attachingMap_comm E⟩, ⟨?_⟩⟩
  apply PushoutCocone.isColimitAux'
  intro s
  have hfactor : Function.FactorsThrough s.inl.hom (cellMap E).hom := by
    intro x y hxy
    rcases (diskCharacteristicMap_eq_iff x y).mp hxy with h | ⟨hx, z, hxz⟩
    · exact congrArg s.inl h
    · have hy : ‖(y : E)‖ = 1 := by
        rw [hxz, norm_smul, Circle.norm_coe, one_mul] at hx
        exact hx
      let sx : sphere (0 : E) 1 := ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩
      let sy : sphere (0 : E) 1 := ⟨y.val, mem_sphere_zero_iff_norm.mpr hy⟩
      have he : projection sx = projection sy :=
        (projection_eq_iff_orbitRel sx sy).mpr ⟨z, Subtype.ext hxz.symm⟩
      have hsx := ConcreteCategory.congr_hom s.condition sx
      have hsy := ConcreteCategory.congr_hom s.condition sy
      change s.inl x = s.inr (projection sx) at hsx
      change s.inl y = s.inr (projection sy) at hsy
      exact hsx.trans ((congrArg s.inr he).trans hsy.symm)
  let q : IsQuotientMap (cellMap E).hom := isQuotientMap_diskCharacteristicMap
  let l := TopCat.ofHom (q.lift s.inl.hom hfactor)
  have hl : cellMap E ≫ l = s.inl := by
    ext x
    exact ContinuousMap.congr_fun (q.lift_comp s.inl.hom hfactor) x
  refine ⟨l, hl, ?_, ?_⟩
  · ext p
    obtain ⟨x, rfl⟩ := isQuotientMap_projection.surjective p
    have h := ConcreteCategory.congr_hom hl (sphereInclusion E x)
    have hs := ConcreteCategory.congr_hom s.condition x
    change l (diskCharacteristicMap (sphereInclusion E x)) =
      s.inl (sphereInclusion E x) at h
    change s.inl (sphereInclusion E x) = s.inr (projection x) at hs
    exact (congrArg l (diskCharacteristicMap_sphere x).symm).trans (h.trans hs)
  · intro m hm _
    ext p
    obtain ⟨x, rfl⟩ := diskCharacteristicMap_surjective p
    exact (ConcreteCategory.congr_hom hm x).trans (ConcreteCategory.congr_hom hl x).symm

end IndexTheory.Index.ComplexProjectiveDiskAttachment
#lint- only unusedArguments simpNF checkType synTaut
