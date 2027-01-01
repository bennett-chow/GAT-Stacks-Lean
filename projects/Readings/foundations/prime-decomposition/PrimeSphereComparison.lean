import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Comparing sphere systems in a prime decomposition

The two spheres in the figure are graphs in an actual sphere times a
metric circle. A concrete homeomorphism identifies the region between
their northern disks with a Euclidean closed three-ball. Finite characters
of the fundamental groups detect the number of product handles.
-/

set_option autoImplicit false
noncomputable section
open Metric Set
open scoped Monoid.Coprod ContDiff

namespace RicciFlow.Geometrization.PrimeSphereComparison

abbrev Sphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Period := AddCircle (4 : ℝ)

def height (p : Sphere) : ℝ := p.1 2

private lemma abs_height_le (p : Sphere) : |height p| ≤ 1 := by
  have h := PiLp.norm_apply_le p.1 2
  simpa [height, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.property] using h

def graph (f : Sphere → ℝ) (p : Sphere) : Sphere × Period := (p, f p)

private theorem circle_lift_injective {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (u : Period) = (v : Period) ↔ u = v := by
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  apply AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (-2 : ℝ))
  · have := abs_le.mp hu
    constructor <;> linarith
  · have := abs_le.mp hv
    constructor <;> linarith

/-- The flat and tilted graphs in the sphere times the metric circle
meet at precisely the equator, even after imposing the circle period. -/
-- BEGIN READER graph_intersection
theorem graph_intersection {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) (p q : Sphere) :
    graph (fun _ => 0) p = graph (fun n => a * height n) q ↔ p = q ∧ height p = 0 := by
  have hu (n : Sphere) : |a * height n| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left (abs_height_le n) ha.le]
  constructor
  · intro h
    have hp := congrArg Prod.fst h
    change p = q at hp
    subst q
    have hh := congrArg Prod.snd h
    have hr := (circle_lift_injective (u := 0) (by norm_num) (hu p)).mp hh
    exact ⟨rfl, (mul_eq_zero.mp hr.symm).resolve_left ha.ne'⟩
  · rintro ⟨rfl, h⟩
    simp [graph, h]
-- END READER graph_intersection

/-- The entire sphere graph is a topological embedding by projection to
the first factor. This applies to both smooth graphs in the picture. -/
-- BEGIN READER sphere_graph_embedding
theorem sphere_graph_embedding (f : Sphere → ℝ) (hf : Continuous f) :
    Topology.IsEmbedding (graph f) := by
  have hc : Continuous (graph f) :=
    continuous_id.prodMk ((AddCircle.continuous_mk' (4 : ℝ)).comp hf)
  exact (show Function.LeftInverse Prod.fst (graph f) from fun _ => rfl).isEmbedding
    continuous_fst hc
-- END READER sphere_graph_embedding

def upperHeight (u ε : ℝ) := (u + Real.sqrt (u ^ 2 + 4 * ε ^ 2)) / 2

/-- The rounded essential sphere stays above the other graph at every
latitude. Its separation persists in the actual period-four circle. -/
-- BEGIN READER upper_replacement_disjoint
theorem upper_replacement_disjoint {a ε : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    (he : 0 < ε) (he' : ε ≤ 1 / 4) (p q : Sphere) :
    graph (fun n => upperHeight (a * height n) ε) p ≠ graph (fun n => a * height n) q := by
  let u := a * height p
  have hu : |u| ≤ 1 / 2 := by
    dsimp [u]
    rw [abs_mul, abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left (abs_height_le p) ha.le]
  have hroot := Real.sq_sqrt (show 0 ≤ u ^ 2 + 4 * ε ^ 2 by positivity)
  have hr := Real.sqrt_nonneg (u ^ 2 + 4 * ε ^ 2)
  have hg : |u| < Real.sqrt (u ^ 2 + 4 * ε ^ 2) := by
    nlinarith [sq_abs u, abs_nonneg u, sq_pos_of_pos he]
  have hup : Real.sqrt (u ^ 2 + 4 * ε ^ 2) ≤ 1 := by
    nlinarith [sq_abs u, abs_nonneg u, mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hu),
      mul_nonneg he.le (sub_nonneg.mpr he')]
  have htop : u < upperHeight u ε := by
    dsimp [upperHeight]
    linarith [le_abs_self u]
  have hnorm : |upperHeight u ε| ≤ 1 := by
    rw [abs_le]
    dsimp [upperHeight]
    constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
  intro hh
  have hq := congrArg Prod.fst hh
  change p = q at hq
  subst q
  have hv := (circle_lift_injective hnorm (hu.trans (by norm_num))).mp (congrArg Prod.snd hh)
  exact htop.ne' hv
-- END READER upper_replacement_disjoint

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev ThreeSpace := WithLp 2 (Plane × ℝ)

/-- A northern stereographic coordinate q has height
(1-|q|²)/(1+|q|²). The two graph disks bound this closed region. -/
def northernRegion (a : ℝ) : Set (Plane × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ a * (1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2)}

private def root (t : ℝ) := Real.sqrt t - Real.sqrt (-t)

private lemma signed_square_root (t : ℝ) : root (t * |t|) = t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, ← sq]
    simp [root, Real.sqrt_sq h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg t))]
  · rw [abs_of_nonpos h, mul_neg, ← sq]
    simp [root, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg t)),
      Real.sqrt_sq_eq_abs, abs_of_nonpos h]

private lemma root_signed_square (t : ℝ) : root t * |root t| = t := by
  rcases le_total 0 t with h | h
  · simp [root, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),
      abs_of_nonneg (Real.sqrt_nonneg t), ← sq, Real.sq_sqrt h]
  · simp [root, Real.sqrt_eq_zero_of_nonpos h, abs_of_nonneg (Real.sqrt_nonneg (-t)),
      ← sq, Real.sq_sqrt (neg_nonneg.mpr h)]

private def flatten (a : ℝ) (ha : 0 < a) : (Plane × ℝ) ≃ₜ (Plane × ℝ) where
  toFun p := (p.1, a * (p.2 * |p.2| + 1 - ‖p.1‖ ^ 2) / (2 * (1 + ‖p.1‖ ^ 2)))
  invFun p := (p.1, root (2 * (1 + ‖p.1‖ ^ 2) * p.2 / a - (1 - ‖p.1‖ ^ 2)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    dsimp only
    rw [show 2 * (1 + ‖p.1‖ ^ 2) *
      (a * (p.2 * |p.2| + 1 - ‖p.1‖ ^ 2) / (2 * (1 + ‖p.1‖ ^ 2))) / a -
        (1 - ‖p.1‖ ^ 2) = p.2 * |p.2| by field_simp [ha.ne']; ring]
    exact signed_square_root _
  right_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    dsimp only
    rw [root_signed_square]
    field_simp [ha.ne']
    ring
  continuous_toFun := by
    apply continuous_fst.prodMk
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro p
    positivity
  continuous_invFun := by unfold root; fun_prop (disch := positivity)

/-- The actual region between the two hemispheres is homeomorphic to
a closed ball for the Euclidean ℓ² norm in three dimensions. The sign
of the vertical coordinate distinguishes its two boundary disks. -/
-- BEGIN READER northern_ball
theorem northern_ball (a : ℝ) (ha : 0 < a) :
    Nonempty ((closedBall (0 : ThreeSpace) 1) ≃ₜ northernRegion a) := by
  let e := (WithLp.homeomorphProd 2 Plane ℝ).trans (flatten a ha)
  refine ⟨e.subtype (fun p => ?_)⟩
  change p ∈ closedBall (0 : ThreeSpace) 1 ↔
    0 ≤ a * (p.snd * |p.snd| + 1 - ‖p.fst‖ ^ 2) / (2 * (1 + ‖p.fst‖ ^ 2)) ∧
      a * (p.snd * |p.snd| + 1 - ‖p.fst‖ ^ 2) / (2 * (1 + ‖p.fst‖ ^ 2)) ≤
        a * (1 - ‖p.fst‖ ^ 2) / (1 + ‖p.fst‖ ^ 2)
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_pow]
  have hp : 0 < 1 + ‖p.fst‖ ^ 2 := by positivity
  have h2 : 0 < 2 * (1 + ‖p.fst‖ ^ 2) := by positivity
  rw [le_div_iff₀ h2, div_le_div_iff₀ h2 hp, zero_mul]
  have hh : 0 < a * (1 + ‖p.fst‖ ^ 2) := mul_pos ha hp
  rcases le_total 0 p.snd with hs | hs
  · rw [abs_of_nonneg hs]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg p.snd,
        mul_nonneg ha.le (sub_nonneg.mpr h), mul_nonneg hh.le (sub_nonneg.mpr h)]
    · rintro ⟨_, h⟩
      by_contra! hfail
      nlinarith [mul_pos hh (sub_pos.mpr hfail)]
  · rw [abs_of_nonpos hs]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg p.snd,
        mul_nonneg ha.le (sub_nonneg.mpr h), mul_nonneg hh.le (sub_nonneg.mpr h)]
    · rintro ⟨h, _⟩
      by_contra! hfail
      nlinarith [mul_pos ha (sub_pos.mpr hfail)]
-- END READER northern_ball

def roundedLift (δ v : ℝ) := v * Real.sqrt (v ^ 2 + 2 * δ)

def roundedInverse (δ w : ℝ) := w / Real.sqrt (Real.sqrt (w ^ 2 + δ ^ 2) + δ)

private theorem lifted_height (δ : ℝ) (hd : 0 < δ) (v : ℝ) :
    Real.sqrt ((roundedLift δ v) ^ 2 + δ ^ 2) = v ^ 2 + δ := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  dsimp [roundedLift]
  nlinarith [Real.sq_sqrt (show 0 ≤ v ^ 2 + 2 * δ by positivity)]

/-- The rounded northern region has smooth inverse vertical coordinates.
In those coordinates its boundary is an ordinary round sphere. -/
-- BEGIN READER smooth_rounding
theorem smooth_rounding (δ : ℝ) (hd : 0 < δ) :
    ContDiff ℝ ∞ (roundedLift δ) ∧ ContDiff ℝ ∞ (roundedInverse δ) ∧
      Function.LeftInverse (roundedInverse δ) (roundedLift δ) ∧
      Function.RightInverse (roundedInverse δ) (roundedLift δ) ∧
      ∀ (q : Plane) (v : ℝ),
        ‖q‖ ^ 2 + Real.sqrt ((roundedLift δ v) ^ 2 + δ ^ 2) ≤ 1 ↔
          ‖q‖ ^ 2 + v ^ 2 ≤ 1 - δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold roundedLift
    fun_prop (disch := intro x; positivity)
  · unfold roundedInverse
    fun_prop (disch := intro x; positivity)
  · intro v
    unfold roundedInverse
    rw [lifted_height δ hd]
    dsimp [roundedLift]
    rw [show v ^ 2 + δ + δ = v ^ 2 + 2 * δ by ring]
    field_simp
  · intro w
    let s := Real.sqrt (w ^ 2 + δ ^ 2)
    have hs : s ^ 2 = w ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < s + δ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hd
    have hi : (roundedInverse δ w) ^ 2 = s - δ := by
      dsimp only [roundedInverse]
      change (w / Real.sqrt (s + δ)) ^ 2 = s - δ
      rw [div_pow, Real.sq_sqrt hpos.le, div_eq_iff hpos.ne']
      nlinarith
    unfold roundedLift
    rw [hi, show s - δ + 2 * δ = s + δ by ring]
    change w / Real.sqrt (s + δ) * Real.sqrt (s + δ) = w
    field_simp
  · intro q v
    rw [lifted_height δ hd]
    constructor <;> intro h <;> linarith
-- END READER smooth_rounding

abbrev Character (G : Type*) [Group G] := G →* Multiplicative (ZMod 2)

/-- A homomorphism from a finitely generated group to the two-element
group is determined by its values on a finite generating family. -/
-- BEGIN READER finite_characters
theorem finite_characters (G : Type*) [Group G] [Group.FG G] : Finite (Character G) := by
  obtain ⟨I, hI, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let : Finite I := hI
  let e : (I → Multiplicative (ZMod 2)) ≃ (FreeGroup I →* Multiplicative (ZMod 2)) :=
    FreeGroup.lift
  let : Finite (FreeGroup I →* Multiplicative (ZMod 2)) := Finite.of_equiv _ e
  apply Finite.of_injective (fun h : Character G => h.comp f)
  intro h k he
  ext x
  obtain ⟨y, rfl⟩ := hf x
  exact DFunLike.congr_fun he y
-- END READER finite_characters

/-- The genuine universal properties of free products and free groups
count all two-valued characters of the group with n handle generators. -/
-- BEGIN READER handle_characters
theorem handle_characters (G : Type*) [Group G] (n : ℕ) :
    Nat.card (Character (G ∗ FreeGroup (Fin n))) = Nat.card (Character G) * 2 ^ n := by
  let e : ((Character G) × (Fin n → Multiplicative (ZMod 2))) ≃
      Character (G ∗ FreeGroup (Fin n)) :=
    (Equiv.prodCongr (Equiv.refl _) FreeGroup.lift).trans Monoid.Coprod.liftEquiv
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, ZMod.card]
-- END READER handle_characters

/-- After the same irreducible factors have been identified, an actual
isomorphism of the fundamental free products forces equal handle counts. -/
-- BEGIN READER handle_number_unique
theorem handle_number_unique (G : Type*) [Group G] [Group.FG G] (k l : ℕ)
    (e : (G ∗ FreeGroup (Fin k)) ≃* (G ∗ FreeGroup (Fin l))) : k = l := by
  let := finite_characters G
  have hpos : 0 < Nat.card (Character G) := Nat.card_pos
  have hh := Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e :
    Character (G ∗ FreeGroup (Fin k)) ≃ Character (G ∗ FreeGroup (Fin l)))
  rw [handle_characters, handle_characters] at hh
  exact (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide)) (Nat.mul_left_cancel hpos hh)
-- END READER handle_number_unique

end RicciFlow.Geometrization.PrimeSphereComparison

#print axioms RicciFlow.Geometrization.PrimeSphereComparison.graph_intersection
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.sphere_graph_embedding
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.upper_replacement_disjoint
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.northern_ball
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.smooth_rounding
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.finite_characters
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.handle_characters
#print axioms RicciFlow.Geometrization.PrimeSphereComparison.handle_number_unique
