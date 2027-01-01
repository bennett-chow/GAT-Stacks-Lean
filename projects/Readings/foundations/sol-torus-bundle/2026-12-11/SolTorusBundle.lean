/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Ring.Real
import DifferentialGeometry.Topology.Covering.FundamentalGroup.CoveringSquareInjective
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.Transport
import DifferentialGeometry.Topology.Handle.Manifold

/-!
# The cut fiber and complete Sol metric on the torus bundle with monodromy [[2,1],[1,1]]

Checked with Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e,
and differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The sources after the imports are self-contained. The metric descent, homogeneous Sol model,
and path lifting for the covering square come from the pinned libraries.
-/

/-!
# A Sol torus bundle with a specified monodromy

The positive return map identifies the top of the cut cylinder with the bottom
by the matrix with rows (2,1) and (1,1). The torus is the actual pair of real
coordinates modulo integers. Removing the glued fiber recovers its open cylinder.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace RicciFlow.Geometrization.SolTorusBundle

/-- The matrix with rows (2,1) and (1,1), on any pair of additive coordinates. -/
def monodromy (G : Type*) [AddCommGroup G] : G × G ≃+ G × G where
  toFun p := (p.1 + p.1 + p.2, p.1 + p.2)
  invFun p := (p.1 - p.2, -p.1 + p.2 + p.2)
  left_inv p := by ext <;> dsimp <;> abel
  right_inv p := by ext <;> dsimp <;> abel
  map_add' p q := by ext <;> dsimp <;> abel

/-- Golden ratio, the first coefficient of the expanding eigencovector. -/
def golden : ℝ := (1 + Real.sqrt 5) / 2

/-- The other real root of the characteristic equation for the golden ratio. -/
def conjugate : ℝ := (1 - Real.sqrt 5) / 2

private theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem golden_sq : golden ^ 2 = golden + 1 := by
  dsimp [golden]
  nlinarith [sqrt_five_sq]

theorem conjugate_sq : conjugate ^ 2 = conjugate + 1 := by
  dsimp [conjugate]
  nlinarith [sqrt_five_sq]

/-- The expanding eigenvalue (3 + √5)/2. -/
def stretch : ℝ := golden + 1

theorem one_lt_stretch : 1 < stretch := by
  dsimp [stretch, golden]
  linarith [Real.sqrt_nonneg (5 : ℝ)]

theorem eigenvalue_product : stretch * (conjugate + 1) = 1 := by
  dsimp [stretch, golden, conjugate]
  nlinarith [sqrt_five_sq]

theorem contracting_eigenvalue : conjugate + 1 = stretch⁻¹ := by
  apply (mul_right_injective₀ (ne_of_gt (lt_trans zero_lt_one one_lt_stretch)))
  change stretch * (conjugate + 1) = stretch * stretch⁻¹
  rw [eigenvalue_product, mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one one_lt_stretch))]

theorem eigenbasis_nonsingular : 0 < golden - conjugate := by
  dsimp [golden, conjugate]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

/-- Physical horizontal coordinates written in the two eigendirections. -/
def eigenCoordinates (p : ℝ × ℝ) : ℝ × ℝ :=
  (golden * p.1 + p.2, conjugate * p.1 + p.2)

/-- The image of the integer lattice is stretched and contracted by the period map. -/
theorem eigenCoordinates_monodromy (p : ℝ × ℝ) :
    eigenCoordinates (monodromy ℝ p) =
      (stretch * (eigenCoordinates p).1, stretch⁻¹ * (eigenCoordinates p).2) := by
  rw [← contracting_eigenvalue]
  ext
  · change golden * (p.1 + p.1 + p.2) + (p.1 + p.2) =
      (golden + 1) * (golden * p.1 + p.2)
    linear_combination -p.1 * golden_sq
  · change conjugate * (p.1 + p.1 + p.2) + (p.1 + p.2) =
      (conjugate + 1) * (conjugate * p.1 + p.2)
    linear_combination -p.1 * conjugate_sq

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The lift to the plane intertwines with the map on the two circles. -/
theorem reduce_mod_lattice_monodromy (p : ℝ × ℝ) :
    (((monodromy ℝ p).1 : AddCircle (1 : ℝ)), ((monodromy ℝ p).2 : AddCircle (1 : ℝ))) =
      monodromy (AddCircle (1 : ℝ)) ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ))) := by
  change ((↑(p.1 + p.1 + p.2), ↑(p.1 + p.2)) : Torus) = _
  simp [monodromy]

/-- The homeomorphism used to identify the top fiber with the bottom fiber. -/
def torusReturn : Torus ≃ₜ Torus where
  toEquiv := (monodromy (AddCircle (1 : ℝ))).toEquiv
  continuous_toFun := by
    change Continuous (fun p : Torus => (p.1 + p.1 + p.2, p.1 + p.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : Torus => (p.1 - p.2, -p.1 + p.2 + p.2))
    fun_prop

abbrev CutCylinder := Torus × unitInterval

/-- Each seam class has a unique bottom representative, each interior class its own point. -/
def seamRepresentative (p : CutCylinder) : CutCylinder :=
  if p.2 = 1 then (torusReturn p.1, 0) else p

/-- The compact mapping torus, with its quotient topology. -/
abbrev BundleSpace := Quotient (Setoid.ker seamRepresentative)

/-- The quotient of the cylinder that has been cut open along its fiber. -/
def sew : CutCylinder → BundleSpace := Quotient.mk _

theorem sew_continuous : Continuous sew := continuous_quotient_mk'

theorem sew_eq_iff (p q : CutCylinder) :
    sew p = sew q ↔ seamRepresentative p = seamRepresentative q := Quotient.eq

theorem sew_top (v : Torus) : sew (v, 1) = sew (torusReturn v, 0) := by
  rw [sew_eq_iff]
  simp [seamRepresentative]

theorem fiber_injective : Injective (fun p : Torus => sew (p, 0)) := by
  intro p q h
  simpa [sew_eq_iff, seamRepresentative] using h

theorem compact_bundle : CompactSpace BundleSpace := inferInstance


/-- The open cylinder with both ends removed. -/
abbrev OpenCylinder := Torus × Ioo (0 : unitInterval) 1

/-- Inclusion of the slit cylinder before the seam is glued. -/
def includeInterior (p : OpenCylinder) : CutCylinder := (p.1, p.2.1)

/-- Points of the open cylinder give singleton equivalence classes. -/
theorem sew_eq_interior_iff (p : CutCylinder) (q : OpenCylinder) :
    sew p = sew (includeInterior q) ↔ p = includeInterior q := by
  constructor
  · intro h
    rw [sew_eq_iff] at h
    have hq : (includeInterior q).2 ≠ 1 := q.2.2.2.ne
    by_cases hp : p.2 = 1
    · have hz := congrArg Prod.snd h
      simp only [seamRepresentative, ite_eq_left hp, ite_eq_right hq] at hz
      exact (q.2.2.1.ne hz).elim
    · simpa only [seamRepresentative, ite_eq_right hp, ite_eq_right hq] using h
  · rintro rfl
    rfl

/-- Image of the interior, with exactly its product topology. -/
theorem interior_openEmbedding : Topology.IsOpenEmbedding (sew ∘ includeInterior) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact sew_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro p q h
    have hpq := (sew_eq_interior_iff (includeInterior p) q).mp h
    exact Prod.ext (congrArg (fun z : CutCylinder => z.1) hpq)
      (Subtype.ext (congrArg (fun z : CutCylinder => z.2) hpq))
  · intro U hU
    have hopen : IsOpenMap includeInterior :=
      IsOpenMap.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap
    change IsOpen ((sew ∘ includeInterior) '' U)
    apply (isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage).mp
    have hsat : sew ⁻¹' ((sew ∘ includeInterior) '' U) = includeInterior '' U := by
      ext p
      constructor
      · rintro ⟨q, hq, heq⟩
        exact ⟨q, hq, ((sew_eq_interior_iff p q).mp heq.symm).symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
    change IsOpen (sew ⁻¹' _)
    rw [hsat]
    exact hopen _ hU

/-- Removing the glued torus leaves the entire interior of the cut cylinder. -/
theorem range_interior :
    range (sew ∘ includeInterior) = (range fun v : Torus => sew (v, 0))ᶜ := by
  ext x
  obtain ⟨⟨v, s⟩, rfl⟩ := Quotient.mk_surjective x
  constructor
  · rintro ⟨p, hp⟩ ⟨w, hw⟩
    have heq : sew (w, 0) = sew (includeInterior p) := hw.trans hp.symm
    exact p.2.2.1.ne (congrArg Prod.snd ((sew_eq_interior_iff _ _).mp heq))
  · intro hx
    by_cases h₀ : s = 0
    · subst s
      exact (hx ⟨v, rfl⟩).elim
    by_cases h₁ : s = 1
    · subst s
      exact (hx ⟨torusReturn v, (sew_top v).symm⟩).elim
    exact ⟨(v, ⟨s, lt_of_le_of_ne bot_le (Ne.symm h₀), lt_of_le_of_ne le_top h₁⟩), rfl⟩

/-- The product homeomorphism, induced by the original quotient map on every interior point. -/
def cutOpen : OpenCylinder ≃ₜ ↥((range fun v : Torus => sew (v, 0))ᶜ : Set BundleSpace) :=
  interior_openEmbedding.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_interior)

@[simp] theorem cutOpen_apply (p : OpenCylinder) :
    (cutOpen p : BundleSpace) = sew (p.1, p.2.1) := rfl

end RicciFlow.Geometrization.SolTorusBundle

end

/-!
# The lattice acting on the universal Sol model

The abstract group is the semidirect product of the two integer translations
with the specified return map. Its action below is in the actual eigenbasis
of that return map, with physical height measured in units of log λ.
-/

noncomputable section

open Set Function
open scoped Pointwise

namespace RicciFlow.Geometrization.SolTorusBundle

abbrev Lattice := Multiplicative (ℤ × ℤ)

def latticePeriod : MulAut Lattice := AddEquiv.toMultiplicative (monodromy ℤ)

def periodAction : Multiplicative ℤ →* MulAut Lattice :=
  zpowersHom (MulAut Lattice) latticePeriod

/-- The two translation coordinates and the integer number of periods. -/
abbrev Deck := Lattice ⋊[periodAction] Multiplicative ℤ

def latticeCoordinates (p : Lattice) : ℝ × ℝ :=
  eigenCoordinates ((Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2)

theorem latticeCoordinates_mul (p q : Lattice) :
    latticeCoordinates (p * q) = latticeCoordinates p + latticeCoordinates q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change eigenCoordinates (((a+c : ℤ) : ℝ), ((b+d : ℤ) : ℝ)) =
    eigenCoordinates ((a : ℝ), (b : ℝ)) + eigenCoordinates ((c : ℝ), (d : ℝ))
  push_cast
  ext <;> simp [eigenCoordinates] <;> ring

theorem latticeCoordinates_period (p : Lattice) :
    latticeCoordinates (latticePeriod p) =
      (stretch * (latticeCoordinates p).1, stretch⁻¹ * (latticeCoordinates p).2) := by
  rcases p with ⟨a,b⟩
  change eigenCoordinates (((a+a+b : ℤ) : ℝ), ((a+b : ℤ) : ℝ)) = _
  push_cast
  exact eigenCoordinates_monodromy ((a : ℝ), (b : ℝ))

private theorem iterate_covector {G : Type*} [Group G] (f : MulAut G) (χ : G → ℝ)
    {c : ℝ} (hc : c ≠ 0) (h : ∀ v, χ (f v) = c * χ v) (k : ℤ) (v : G) :
    χ ((f ^ k) v) = c ^ k * χ v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, h, ih, zpow_add₀ hc, zpow_one]
    ring
  | pred n ih =>
    have hinv (w : G) : χ (f⁻¹ w) = c⁻¹ * χ w := by
      have hw := h (f.symm w)
      rw [f.apply_symm_apply] at hw
      change χ (f.symm w) = _
      rw [hw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply, hinv,
      ih, zpow_add₀ hc, zpow_neg_one]
    ring

theorem latticeCoordinates_periodAction (k : Multiplicative ℤ) (p : Lattice) :
    latticeCoordinates (periodAction k p) =
      (stretch ^ k.toAdd * (latticeCoordinates p).1,
        stretch⁻¹ ^ k.toAdd * (latticeCoordinates p).2) := by
  have hc := ne_of_gt (lt_trans zero_lt_one one_lt_stretch)
  apply Prod.ext
  · exact iterate_covector latticePeriod (fun v => (latticeCoordinates v).1) hc
      (fun v => congrArg Prod.fst (latticeCoordinates_period v)) k.toAdd p
  · exact iterate_covector latticePeriod (fun v => (latticeCoordinates v).2) (inv_ne_zero hc)
      (fun v => congrArg Prod.snd (latticeCoordinates_period v)) k.toAdd p

abbrev Model := EuclideanSpace ℝ (Fin 3)

/-- Cartesian coordinates in the expanding, contracting and height directions. -/
def xyz (x y z : ℝ) : Model := WithLp.toLp 2 ![x,y,z]

@[simp] theorem xyz_zero (x y z : ℝ) : xyz x y z 0 = x := rfl
@[simp] theorem xyz_one (x y z : ℝ) : xyz x y z 1 = y := rfl
@[simp] theorem xyz_two (x y z : ℝ) : xyz x y z 2 = z := rfl

theorem xyz_ext {p q : Model} (hx : p 0 = q 0) (hy : p 1 = q 1) (hz : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

def periodLength : ℝ := Real.log stretch

theorem periodLength_pos : 0 < periodLength := Real.log_pos one_lt_stretch

def deckMap (γ : Deck) (p : Model) : Model :=
  xyz ((latticeCoordinates γ.left).1 + stretch ^ γ.right.toAdd * p 0)
    ((latticeCoordinates γ.left).2 + stretch⁻¹ ^ γ.right.toAdd * p 1)
    (p 2 - γ.right.toAdd * periodLength)

theorem deckMap_one (p : Model) : deckMap 1 p = p := by
  apply xyz_ext <;> simp [deckMap, latticeCoordinates, eigenCoordinates]

theorem deckMap_mul (γ δ : Deck) (p : Model) :
    deckMap (γ * δ) p = deckMap γ (deckMap δ p) := by
  have hc := ne_of_gt (lt_trans zero_lt_one one_lt_stretch)
  apply xyz_ext <;>
    simp [deckMap, latticeCoordinates_mul, latticeCoordinates_periodAction, zpow_add₀ hc,
      zpow_add₀ (inv_ne_zero hc)] <;> ring

instance : MulAction Deck Model where
  smul := deckMap
  one_smul := deckMap_one
  mul_smul := deckMap_mul

end RicciFlow.Geometrization.SolTorusBundle

end

/-!
# Properness and a compact fundamental region of the Sol lattice

Two points related by a deck transformation determine its three integers
continuously as real numbers. This simultaneously proves freeness and proper
discontinuity. A closed parallelogram times one height interval meets every orbit.
-/

noncomputable section

open Set Function
open scoped Pointwise

namespace RicciFlow.Geometrization.SolTorusBundle

/-- Invert the two covectors to recover the original lattice coordinates. -/
def physicalCoordinates (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 - p.2) / (golden - conjugate)
  (m, p.1 - golden * m)

theorem physical_eigen (p : ℝ × ℝ) : physicalCoordinates (eigenCoordinates p) = p := by
  have hd := ne_of_gt eigenbasis_nonsingular
  ext
  all_goals simp [physicalCoordinates, eigenCoordinates]
  all_goals field_simp [hd]
  all_goals ring

theorem eigen_physical (p : ℝ × ℝ) : eigenCoordinates (physicalCoordinates p) = p := by
  have hd := ne_of_gt eigenbasis_nonsingular
  ext
  all_goals simp [physicalCoordinates, eigenCoordinates]
  all_goals field_simp [hd]
  all_goals ring

/-- The three integer parameters, prior to casting into the marking space. -/
def deckIndex (γ : Deck) : (ℤ × ℤ) × ℤ := (γ.left.toAdd, γ.right.toAdd)

theorem deckIndex_injective : Injective deckIndex := fun _ _ h => by
  apply SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def indexCast : (ℤ × ℤ) × ℤ → (ℝ × ℝ) × ℝ :=
  Prod.map (Prod.map Int.cast Int.cast) Int.cast

theorem indexCast_closedEmbedding : Topology.IsClosedEmbedding indexCast :=
  (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).prodMap
    Int.isClosedEmbedding_coe_real

/-- Recover the unique possible deck transformation carrying p to q. -/
def displacement (p q : Model) : (ℝ × ℝ) × ℝ :=
  let d := p 2 - q 2
  (physicalCoordinates (q 0 - Real.exp d * p 0, q 1 - Real.exp (-d) * p 1),
    d / periodLength)

theorem displacement_continuous : Continuous (fun p : Model × Model => displacement p.1 p.2) := by
  unfold displacement physicalCoordinates
  fun_prop

private theorem exp_multiple (k : ℤ) : Real.exp (k * periodLength) = stretch ^ k := by
  rw [periodLength, mul_comm, ← Real.rpow_def_of_pos (lt_trans zero_lt_one one_lt_stretch),
    Real.rpow_intCast]

theorem displacement_smul (p : Model) (γ : Deck) :
    displacement p (γ • p) = indexCast (deckIndex γ) := by
  change displacement p (deckMap γ p) = _
  have hd : p 2 - (deckMap γ p) 2 = γ.right.toAdd * periodLength := by simp [deckMap]
  simp only [displacement]
  rw [hd, Real.exp_neg, exp_multiple, ← inv_zpow, mul_div_cancel_right₀ _ periodLength_pos.ne']
  change (physicalCoordinates
    ((latticeCoordinates γ.left).1 + _ - _, (latticeCoordinates γ.left).2 + _ - _), _) = _
  simp only [add_sub_cancel_right, Prod.mk.eta]
  rw [latticeCoordinates, physical_eigen]
  rfl

instance : IsCancelSMul Deck Model where
  right_cancel' γ δ p h := by
    apply deckIndex_injective
    apply indexCast_closedEmbedding.injective
    rw [← displacement_smul p γ, ← displacement_smul p δ, h]

instance : ProperlyDiscontinuousSMul Deck Model where
  finite_disjoint_inter_image {K L} hK hL := by
    let candidates := (fun p : Model × Model => displacement p.1 p.2) '' (K ×ˢ L)
    have hc : IsCompact candidates := (hK.prod hL).image displacement_continuous
    have hf := (indexCast_closedEmbedding.isCompact_preimage hc).finite_of_discrete
    refine (hf.preimage deckIndex_injective.injOn).subset ?_
    rintro γ ⟨_, ⟨p, hp, rfl⟩, hq⟩
    exact ⟨(p, γ • p), ⟨hp, hq⟩, displacement_smul p γ⟩

theorem continuous_xyz {X : Type*} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => xyz (x p) (y p) (z p)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

instance : ContinuousConstSMul Deck Model where
  continuous_const_smul γ := by
    change Continuous (deckMap γ)
    apply continuous_xyz <;> fun_prop

/-- The actual orbit quotient of the Sol coordinate space. -/
abbrev OrbitSpace := MulAction.orbitRel.Quotient Deck Model

theorem orbit_isCoveringMap : IsCoveringMap (Quotient.mk'' : Model → OrbitSpace) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

end RicciFlow.Geometrization.SolTorusBundle

end

/-!
# The Sol quotient is the mapping torus of the integer matrix

The identification is constructed from the plane and the height coordinate.
It carries the cut cylinder's actual fiber into the lattice quotient.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace RicciFlow.Geometrization.SolTorusBundle

/-- The universal-cover point over the specified physical horizontal coordinate and height.
The height argument runs from zero to one per period. -/
def modelPoint (u : ℝ × ℝ) (h : ℝ) : Model :=
  xyz (eigenCoordinates u).1 (eigenCoordinates u).2 (h * periodLength)

theorem modelPoint_decode (p : Model) :
    modelPoint (physicalCoordinates (p 0, p 1)) (p 2 / periodLength) = p := by
  apply xyz_ext <;> simp [modelPoint, eigen_physical, periodLength_pos.ne']

/-- Apply a lattice translation in the original two integer directions. -/
def translation (a b : ℤ) : Deck := ⟨Multiplicative.ofAdd (a,b), 1⟩

def shift (k : ℤ) : Deck := ⟨1, Multiplicative.ofAdd k⟩

theorem translation_modelPoint (a b : ℤ) (u : ℝ × ℝ) (h : ℝ) :
    translation a b • modelPoint u h = modelPoint ((a : ℝ) + u.1, (b : ℝ) + u.2) h := by
  change deckMap (translation a b) (modelPoint u h) = _
  apply xyz_ext <;>
    simp [deckMap, translation, modelPoint, latticeCoordinates, eigenCoordinates] <;> ring

theorem shift_top (u : ℝ × ℝ) :
    shift 1 • modelPoint u 1 = modelPoint (monodromy ℝ u) 0 := by
  change deckMap (shift 1) (modelPoint u 1) = _
  apply xyz_ext <;> simp [deckMap, shift, modelPoint, latticeCoordinates,
    eigenCoordinates_monodromy]
  all_goals simp [eigenCoordinates]

/-- The smooth-model orbit projection. -/
def orbitProjection : Model → OrbitSpace := Quotient.mk''

theorem orbit_smul (γ : Deck) (p : Model) : orbitProjection (γ • p) = orbitProjection p :=
  Quotient.sound ⟨γ, rfl⟩

def reducePoint (p : ℝ × ℝ) : Torus := (p.1, p.2)

private abbrev PlaneSlab := (ℝ × ℝ) × unitInterval

private def torusSlab : C(PlaneSlab, CutCylinder) where
  toFun p := (reducePoint p.1, p.2)
  continuous_toFun := ((AddCircle.continuous_mk' (1 : ℝ)).prodMap
    (AddCircle.continuous_mk' (1 : ℝ))).prodMap continuous_id

private theorem slabQuotient : Topology.IsQuotientMap torusSlab := by
  have h : IsOpenQuotientMap (fun a : ℝ => (a : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact ((h.prodMap h).prodMap IsOpenQuotientMap.id).isQuotientMap

private def planeOrbit : C(PlaneSlab, OrbitSpace) where
  toFun p := orbitProjection (modelPoint p.1 p.2)
  continuous_toFun := by
    apply continuous_quotient_mk'.comp
    apply continuous_xyz
    all_goals try dsimp only [eigenCoordinates]
    all_goals fun_prop

private theorem integer_difference {x y : ℝ}
    (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    ∃ n : ℤ, x = n + y := by
  have hz : ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp [h]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  exact ⟨n, by simpa using (eq_sub_iff_add_eq.mp hn).symm⟩

private theorem planeOrbit_factors : Function.FactorsThrough planeOrbit torusSlab := by
  rintro ⟨⟨a,b⟩, s⟩ ⟨⟨c,d⟩, t⟩ h
  have ha := congrArg (fun p : CutCylinder => p.1.1) h
  have hb := congrArg (fun p : CutCylinder => p.1.2) h
  have ht : s = t := congrArg Prod.snd h
  subst t
  obtain ⟨m, rfl⟩ := integer_difference (x := a) (y := c) ha
  obtain ⟨n, rfl⟩ := integer_difference (x := b) (y := d) hb
  exact (congrArg orbitProjection (translation_modelPoint m n (c,d) s)).symm.trans
    (orbit_smul _ _)

/-- Map the actual compact torus cylinder into the quotient by the three lattice generators. -/
def cutToOrbit : C(CutCylinder, OrbitSpace) := slabQuotient.lift planeOrbit planeOrbit_factors

theorem cutToOrbit_on_plane (u : ℝ × ℝ) (h : unitInterval) :
    cutToOrbit (reducePoint u, h) = orbitProjection (modelPoint u h) :=
  DFunLike.congr_fun (slabQuotient.lift_comp planeOrbit planeOrbit_factors) (u,h)

theorem reducePoint_surjective : Surjective reducePoint := by
  rintro ⟨x,y⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(a,b), Prod.ext ha hb⟩

theorem cutToOrbit_top (p : Torus) : cutToOrbit (p, 1) = cutToOrbit (torusReturn p, 0) := by
  obtain ⟨u, rfl⟩ := reducePoint_surjective p
  change cutToOrbit (reducePoint u, 1) = cutToOrbit (monodromy _ (reducePoint u), 0)
  rw [show monodromy _ (reducePoint u) = reducePoint (monodromy ℝ u) from
    (reduce_mod_lattice_monodromy u).symm, cutToOrbit_on_plane, cutToOrbit_on_plane]
  exact (orbit_smul (shift 1) _).symm.trans (congrArg orbitProjection (shift_top u))

private theorem cutToOrbit_rep (p : CutCylinder) :
    cutToOrbit p = cutToOrbit (seamRepresentative p) := by
  rcases p with ⟨v,t⟩
  by_cases ht : t = 1
  · subst t
    simpa [seamRepresentative] using cutToOrbit_top v
  · simp [seamRepresentative, ht]

/-- The natural map from the mapping torus to the orbit of the explicit Sol coordinates. -/
def bundleToOrbit : C(BundleSpace, OrbitSpace) where
  toFun := Quotient.lift cutToOrbit fun p q h =>
    (cutToOrbit_rep p).trans ((congrArg cutToOrbit h).trans (cutToOrbit_rep q).symm)
  continuous_toFun := continuous_quot_lift _ cutToOrbit.continuous

@[simp] theorem bundleToOrbit_sew (p : CutCylinder) : bundleToOrbit (sew p) = cutToOrbit p := rfl


theorem bundleToOrbit_surjective : Surjective bundleToOrbit := by
  intro y
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
  let h := p 2 / periodLength
  let k : ℤ := ⌊h⌋
  let q : Model := shift k • p
  let s : unitInterval := ⟨h - k, by constructor
                                     · linarith [Int.floor_le h]
                                     · linarith [Int.lt_floor_add_one h]⟩
  let v := physicalCoordinates (q 0, q 1)
  refine ⟨sew (reducePoint v, s), ?_⟩
  rw [bundleToOrbit_sew, cutToOrbit_on_plane]
  have hs : q 2 / periodLength = s := by
    change (p 2 - k * periodLength) / periodLength = p 2 / periodLength - k
    rw [sub_div, mul_div_cancel_right₀ _ periodLength_pos.ne']
  rw [← hs, modelPoint_decode]
  exact orbit_smul _ _

private theorem reduced_translate (m n : ℤ) (v : ℝ × ℝ) :
    reducePoint ((m : ℝ) + v.1, (n : ℝ) + v.2) = reducePoint v := by
  have hz (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp⟩
  ext <;> simp [reducePoint, hz]

private theorem hor_coords (u : ℝ × ℝ) (h : ℝ) :
    physicalCoordinates (modelPoint u h 0, modelPoint u h 1) = u :=
  physical_eigen u

/-- Inside one half-open height interval only horizontal lattice translations remain. -/
theorem orbit_eq_on_period {u v : ℝ × ℝ} {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (heq : orbitProjection (modelPoint u s) = orbitProjection (modelPoint v t)) :
    reducePoint u = reducePoint v ∧ s = t := by
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  change γ • modelPoint v t = modelPoint u s at hγ
  have hz := congrArg (fun p : Model => p 2) hγ
  change t * periodLength - (γ.right.toAdd : ℝ) * periodLength = s * periodLength at hz
  have hh : (γ.right.toAdd : ℝ) = t - s := by
    apply (mul_right_cancel₀ periodLength_pos.ne')
    linarith only [hz, sub_mul t s periodLength]
  have hlo : (-1 : ℝ) < γ.right.toAdd := by linarith [hs.2, ht.1]
  have hhi : (γ.right.toAdd : ℝ) < 1 := by linarith [ht.2, hs.1]
  have hlow : (-1 : ℤ) < γ.right.toAdd := by exact_mod_cast hlo
  have hhigh : γ.right.toAdd < (1 : ℤ) := by exact_mod_cast hhi
  have hk : γ.right.toAdd = 0 := by omega
  have htrans : γ = translation γ.left.toAdd.1 γ.left.toAdd.2 :=
    SemidirectProduct.ext (by rfl) hk
  rw [htrans, translation_modelPoint] at hγ
  have hu := congrArg (fun p : Model => physicalCoordinates (p 0, p 1)) hγ
  dsimp only at hu
  rw [hor_coords, hor_coords] at hu
  refine ⟨(congrArg reducePoint hu).symm.trans (reduced_translate _ _ _), ?_⟩
  rw [hk, Int.cast_zero] at hh
  linarith

private theorem injective_before_seam {p q : CutCylinder} (hp : p.2 ≠ 1) (hq : q.2 ≠ 1)
    (heq : cutToOrbit p = cutToOrbit q) : p = q := by
  obtain ⟨u, hu⟩ := reducePoint_surjective p.1
  obtain ⟨v, hv⟩ := reducePoint_surjective q.1
  have hep : cutToOrbit (reducePoint u, p.2) = cutToOrbit (reducePoint v, q.2) := by
    simpa only [hu, hv, Prod.mk.eta] using heq
  rw [cutToOrbit_on_plane, cutToOrbit_on_plane] at hep
  have hps : (p.2 : ℝ) ≠ 1 := fun h => hp (Subtype.ext h)
  have hqs : (q.2 : ℝ) ≠ 1 := fun h => hq (Subtype.ext h)
  obtain ⟨hx, ht⟩ := orbit_eq_on_period
    ⟨p.2.2.1, lt_of_le_of_ne p.2.2.2 hps⟩ ⟨q.2.2.1, lt_of_le_of_ne q.2.2.2 hqs⟩ hep
  exact Prod.ext (hu ▸ hv ▸ hx) (Subtype.ext ht)

private theorem rep_lt_top (p : CutCylinder) : (seamRepresentative p).2 ≠ 1 := by
  by_cases h : p.2 = 1 <;> simp [seamRepresentative, h]

theorem bundleToOrbit_injective : Injective bundleToOrbit := by
  intro p q
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective q
  intro h
  apply Quotient.sound
  exact injective_before_seam (rep_lt_top p) (rep_lt_top q)
    ((cutToOrbit_rep p).symm.trans (h.trans (cutToOrbit_rep q)))

/-- Identification of the glued compact cylinder with the explicit lattice quotient. -/
def bundleOrbitHomeomorph : BundleSpace ≃ₜ OrbitSpace :=
  (Equiv.ofBijective bundleToOrbit ⟨bundleToOrbit_injective, bundleToOrbit_surjective⟩)
    |>.toHomeomorphOfContinuousClosed bundleToOrbit.continuous bundleToOrbit.continuous.isClosedMap

theorem compact_orbit : CompactSpace OrbitSpace := bundleOrbitHomeomorph.compactSpace

/-- The identification commutes with the actual quotient projections on the whole cut cylinder. -/
theorem bundleOrbitHomeomorph_apply (u : ℝ × ℝ) (s : unitInterval) :
    bundleOrbitHomeomorph (sew (reducePoint u, s)) = orbitProjection (modelPoint u s) :=
  cutToOrbit_on_plane u s

end RicciFlow.Geometrization.SolTorusBundle

end

/-! # Incompressibility of the seam torus in the explicit mapping torus -/

noncomputable section

open Function Set

namespace RicciFlow.Geometrization.SolTorusBundle

/-- The universal covering of the fiber in its original lattice coordinates. -/
theorem reducePoint_isCoveringMap : IsCoveringMap reducePoint := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  let F := f.prodMap f
  have hopen : IsOpenQuotientMap f := QuotientAddGroup.isOpenQuotientMap_mk
  have hquot : Topology.IsQuotientMap F := (hopen.prodMap hopen).isQuotientMap
  have hker : (F.ker : Set (ℝ × ℝ)) =
      Set.range (Prod.map (fun m : ℤ => (m : ℝ)) (fun n : ℤ => (n : ℝ))) := by
    ext ⟨x, y⟩
    simp only [F, AddMonoidHom.ker_prodMap, f, QuotientAddGroup.ker_mk',
      SetLike.mem_coe, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff,
      Set.mem_range, Prod.exists, Prod.map_apply, Prod.mk.injEq, zsmul_eq_mul, mul_one]
    tauto
  have hdisc : IsDiscrete (F.ker : Set (ℝ × ℝ)) := by
    rw [hker]
    exact (Int.isClosedEmbedding_coe_real.prodMap
      Int.isClosedEmbedding_coe_real).isEmbedding.isInducing.isDiscrete_range
  exact (hquot.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hdisc).isCoveringMap

def fiberInclusion : C(Torus, BundleSpace) :=
  ⟨fun v => sew (v, 0), sew_continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The torus along which the cylinder was cut is incompressible at every basepoint. -/
theorem fiber_incompressible (v : Torus) :
    Function.Injective (FundamentalGroup.map fiberInclusion v) := by
  obtain ⟨u, hu⟩ := reducePoint_surjective v
  rw [← hu]
  let q : C(ℝ × ℝ, Torus) := ⟨reducePoint,
    (AddCircle.continuous_mk' (1 : ℝ)).prodMap (AddCircle.continuous_mk' (1 : ℝ))⟩
  let p : C(Model, BundleSpace) := ⟨bundleOrbitHomeomorph.symm ∘ orbitProjection,
    bundleOrbitHomeomorph.symm.continuous.comp continuous_quotient_mk'⟩
  let j : C(ℝ × ℝ, Model) := ⟨fun w => modelPoint w 0, by
    apply continuous_xyz
    all_goals try dsimp only [eigenCoordinates]
    all_goals fun_prop⟩
  have hj : Injective j := by
    intro a b e
    have he : eigenCoordinates a = eigenCoordinates b :=
      Prod.ext (congrArg (fun x : Model => x 0) e) (congrArg (fun x : Model => x 1) e)
    simpa only [physical_eigen] using congrArg physicalCoordinates he
  have : SimplyConnectedSpace (connectedComponent u) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact (Homeomorph.Set.univ (ℝ × ℝ)).toHomotopyEquiv.simplyConnectedSpace
  apply DifferentialGeometry.Topology.fundamentalGroup_map_injective_of_covering_square
    q p fiberInclusion j reducePoint_isCoveringMap
    (orbit_isCoveringMap.homeomorph_comp bundleOrbitHomeomorph.symm) _ hj u
  intro w
  apply bundleOrbitHomeomorph.injective
  exact (bundleOrbitHomeomorph.apply_symm_apply _).trans (bundleOrbitHomeomorph_apply w 0).symm

end RicciFlow.Geometrization.SolTorusBundle

end

noncomputable section

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open GC.Geometry Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometrization.SolTorusBundle

/-- The horizontal coordinate vectors in the actual Sol metric have reciprocal lengths. -/
theorem horizontal_metric (x y h a b c d : ℝ) :
    (coordinateModelMetric .sol).inner (xyz x y (h * periodLength)) (xyz a b 0) (xyz c d 0) =
      (stretch ^ h * a) * (stretch ^ h * c) +
      ((stretch ^ h)⁻¹ * b) * ((stretch ^ h)⁻¹ * d) := by
  change coordinateBilinear .sol _ _ _ = _
  rw [coordinateBilinear_apply]
  simp [coordinateInner, coordinateCoframe, Fin.sum_univ_three, Real.exp_neg, periodLength,
    Real.rpow_def_of_pos (lt_trans zero_lt_one one_lt_stretch), mul_comm h]

end RicciFlow.Geometrization.SolTorusBundle

end

noncomputable section

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open GC.Geometry Set
open scoped Manifold ContDiff unitInterval

namespace RicciFlow.Geometrization.SolTorusBundle

private theorem exp_period (k : ℤ) : Real.exp (k * periodLength) = stretch ^ k := by
  rw [periodLength, mul_comm, ← Real.rpow_def_of_pos (lt_trans zero_lt_one one_lt_stretch),
    Real.rpow_intCast]

/-- Each deck transformation is precisely a standard left translation of the Sol model. -/
theorem deck_as_coordinateShift (γ : Deck) :
    deckMap γ = coordinateShift .sol 0 (deckMap γ 0) := by
  funext p
  apply xyz_ext
  · change (latticeCoordinates γ.left).1 + stretch ^ γ.right.toAdd * p 0 =
      (deckMap γ 0) 0 + Real.exp ((0 : Model) 2 - (deckMap γ 0) 2) * (p - 0) 0
    simp [deckMap, exp_period]
  · change (latticeCoordinates γ.left).2 + stretch⁻¹ ^ γ.right.toAdd * p 1 =
      (deckMap γ 0) 1 + Real.exp ((deckMap γ 0) 2 - (0 : Model) 2) * (p - 0) 1
    simp [deckMap, Real.exp_neg, exp_period]
  · change p 2 - γ.right.toAdd * periodLength = (deckMap γ 0) 2 + (p - 0) 2
    simp [deckMap]
    ring

instance : ContMDiffConstSMul (𝓡 3) ∞ Deck Model where
  contMDiff_const_smul γ := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (deckMap γ)
    rw [deck_as_coordinateShift]
    exact (coordinateShift_contDiff .sol _ _).contMDiff

/-- The deck group preserves the smooth metric, as an equality of pulled-back tensor fields. -/
theorem deck_preserves_solMetric (γ : Deck) :
    Diffeomorph.pullbackMetric (coordinateModelMetric .sol)
      (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) γ) = coordinateModelMetric .sol := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetric_inner]
  change (coordinateModelMetric .sol).inner (deckMap γ p) (mfderiv (𝓡 3) (𝓡 3) (deckMap γ) p v)
    (mfderiv (𝓡 3) (𝓡 3) (deckMap γ) p w) = _
  rw [deck_as_coordinateShift γ, mfderiv_eq_fderiv, (coordinateShift_hasFDerivAt .sol _ _ p).fderiv]
  exact (coordinateBilinear_apply .sol _ _ _).trans
    ((coordinateShift_preserves_inner .sol _ _ p v w).trans (coordinateBilinear_apply .sol p v w).symm)

/-- The quotient of the complete Sol metric by this specific lattice. -/
def bundleSolGeometry : GeometricStructure (𝓡 3) OrbitSpace :=
  letI : CompactSpace OrbitSpace := compact_orbit
  (coordinateGeometricStructure .sol (by decide)).quotientOfCompact Deck deck_preserves_solMetric

/-- The concrete compact mapping torus carries a complete Sol metric on its orbit realization.
The identification agrees with both quotient maps on every point of the original cylinder. -/
theorem complete_sol_torus_bundle :
    CompactSpace OrbitSpace ∧ bundleSolGeometry.model = .sol ∧
    RiemannianMetricComplete bundleSolGeometry.metric ∧ HasThurstonAtlas bundleSolGeometry.metric .sol ∧
    localPullMetric bundleSolGeometry.metric orbitProjection (isLocalDiffeomorph_orbitMk (𝓡 3) Deck Model) =
      coordinateModelMetric .sol ∧
    ∀ (u : ℝ × ℝ) (s : unitInterval), bundleOrbitHomeomorph (sew (reducePoint u, s)) =
      orbitProjection (modelPoint u s) := by
  refine ⟨compact_orbit, rfl, bundleSolGeometry.complete, bundleSolGeometry.atlas, ?_,
    bundleOrbitHomeomorph_apply⟩
  exact GC.Geometry.localPullMetric_quotientMetric (Γ := Deck) (coordinateModelMetric .sol) deck_preserves_solMetric

instance : ChartedSpace Model BundleSpace :=
  DifferentialGeometry.Topology.Handle.chartedSpaceOfHomeomorph bundleOrbitHomeomorph

instance : IsManifold (𝓡 3) ∞ BundleSpace :=
  DifferentialGeometry.Topology.Handle.isManifoldOfHomeomorph (𝓡 3) bundleOrbitHomeomorph

instance : T2Space BundleSpace := bundleOrbitHomeomorph.isEmbedding.t2Space

/-- The mapping torus is given the smooth structure induced by the Sol quotient charts. -/
def bundleOrbitDiffeomorph : BundleSpace ≃ₘ⟮𝓡 3, 𝓡 3⟯ OrbitSpace where
  toEquiv := bundleOrbitHomeomorph.toEquiv
  contMDiff_toFun :=
    DifferentialGeometry.Topology.Handle.contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
      bundleOrbitHomeomorph (𝓡 3) ∞
  contMDiff_invFun :=
    DifferentialGeometry.Topology.Handle.contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
      bundleOrbitHomeomorph (𝓡 3) ∞

/-- The complete Sol structure directly on the quotient of the original cut cylinder. -/
def mappingTorusGeometry : GeometricStructure (𝓡 3) BundleSpace :=
  bundleSolGeometry.pullback bundleOrbitDiffeomorph

/-- The total Riemannian measure of the mapping torus is finite. -/
theorem mapping_torus_volume_lt_top :
    Integral.Measure.riemannianVolumeMeasure (𝓡 3) BundleSpace mappingTorusGeometry.metric
      Set.univ < ⊤ := by
  have := Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    mappingTorusGeometry.metric
  exact MeasureTheory.measure_lt_top _ _

/-- A complete Sol metric on the actual compact mapping torus of the matrix with rows (2,1),
(1,1), with the geometric comparison map prescribed on the entire original cylinder. -/
theorem complete_metric_on_mapping_torus :
    CompactSpace BundleSpace ∧ mappingTorusGeometry.model = .sol ∧
    RiemannianMetricComplete mappingTorusGeometry.metric ∧
    HasThurstonAtlas mappingTorusGeometry.metric .sol ∧
    Integral.Measure.riemannianVolumeMeasure (𝓡 3) BundleSpace mappingTorusGeometry.metric
      Set.univ < ⊤ ∧
    mappingTorusGeometry.metric =
      Diffeomorph.pullbackMetricCross bundleSolGeometry.metric bundleOrbitDiffeomorph ∧
    ∀ (u : ℝ × ℝ) (s : unitInterval), bundleOrbitDiffeomorph (sew (reducePoint u, s)) =
      orbitProjection (modelPoint u s) := by
  exact ⟨compact_bundle, rfl, mappingTorusGeometry.complete, mappingTorusGeometry.atlas,
    mapping_torus_volume_lt_top, rfl,
    bundleOrbitHomeomorph_apply⟩


end RicciFlow.Geometrization.SolTorusBundle

end

#print axioms RicciFlow.Geometrization.SolTorusBundle.eigenCoordinates_monodromy
#print axioms RicciFlow.Geometrization.SolTorusBundle.cutOpen_apply
#print axioms RicciFlow.Geometrization.SolTorusBundle.horizontal_metric
#print axioms RicciFlow.Geometrization.SolTorusBundle.fiber_incompressible
#print axioms RicciFlow.Geometrization.SolTorusBundle.orbit_isCoveringMap
#print axioms RicciFlow.Geometrization.SolTorusBundle.bundleOrbitHomeomorph_apply
#print axioms RicciFlow.Geometrization.SolTorusBundle.deck_preserves_solMetric
#print axioms RicciFlow.Geometrization.SolTorusBundle.complete_sol_torus_bundle
#print axioms RicciFlow.Geometrization.SolTorusBundle.complete_metric_on_mapping_torus
