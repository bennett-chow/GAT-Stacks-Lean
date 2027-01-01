import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.ComplexProjectiveLink
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.Normed.Module.HahnBanach
import DifferentialGeometry.Bundle.Associated.VectorBundle

/-!
# Continuous phase slices for the weight-one complex Hopf projection

The charts below use the actual sphere projection to `Projectivization ℂ E`.
A nonzero continuous linear coordinate fixes a unique unit representative with
positive real coordinate. No finite-dimensional lower bound or Chern-class
normalization is part of this construction.
-/

noncomputable section
namespace IndexTheory.Donaldson.ComplexHopfAtlas

open Metric Topology Set
open ComplexProjectiveLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The phase of a nonzero complex number, with the harmless value one at zero. -/
def phase (a : ℂ) : Circle :=
  if ha : a = 0 then 1 else
    ⟨a / (‖a‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr ha))⟩

theorem phase_coe {a : ℂ} (ha : a ≠ 0) :
    (phase a : ℂ) = a / (‖a‖ : ℂ) := by simp [phase, ha]

theorem continuousOn_phase : ContinuousOn phase ({0}ᶜ : Set ℂ) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun a : ({0}ᶜ : Set ℂ) => (phase a : ℂ))
  have h : (fun a : ({0}ᶜ : Set ℂ) => (phase a : ℂ)) =
      fun a : ({0}ᶜ : Set ℂ) => (a : ℂ) / (‖(a : ℂ)‖ : ℂ) := by
    funext a
    exact phase_coe a.property
  rw [h]
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.property))

theorem phase_mul (z : Circle) {a : ℂ} (ha : a ≠ 0) :
    phase ((z : ℂ) * a) = z * phase a := by
  apply Circle.ext
  rw [phase_coe (mul_ne_zero z.coe_ne_zero ha), Circle.coe_mul, phase_coe ha]
  simp only [norm_mul, Circle.norm_coe, one_mul]
  ring

@[simp] theorem phase_one : phase 1 = 1 := by
  apply Circle.ext
  simp [phase_coe one_ne_zero]

@[simp] theorem projection_smul (z : Circle) (x : UnitSphere E) :
    projection (z • x) = projection x := by
  apply (projection_eq_iff_orbitRel _ _).mpr
  exact ⟨z, rfl⟩

/-- A choice of unit representative used only to define total chart functions. -/
def sphereRep (p : Projectivization ℂ E) : UnitSphere E :=
  normalize ⟨p.rep, p.rep_nonzero⟩

@[simp] theorem projection_sphereRep (p : Projectivization ℂ E) :
    projection (sphereRep p) = p := by simp [sphereRep]

/-- The affine projective open set on which a continuous linear coordinate is nonzero. -/
def chartDomain (ell : E →L[ℂ] ℂ) : Set (Projectivization ℂ E) :=
  {p | ell (sphereRep p) ≠ 0}

theorem projection_mem_chartDomain (ell : E →L[ℂ] ℂ) (x : UnitSphere E) :
    projection x ∈ chartDomain ell ↔ ell x ≠ 0 := by
  obtain ⟨z, hz⟩ := (projection_eq_iff_orbitRel (sphereRep (projection x)) x).mp
    (projection_sphereRep _)
  change ell (sphereRep (projection x)) ≠ 0 ↔ ell x ≠ 0
  rw [← hz, circle_smul_coe, map_smul]
  simp [smul_eq_mul, z.coe_ne_zero]

theorem isOpen_chartDomain (ell : E →L[ℂ] ℂ) : IsOpen (chartDomain ell) := by
  apply isQuotientMap_projection.isOpen_preimage.mp
  have h : projection ⁻¹' chartDomain ell = {x : UnitSphere E | ell x ≠ 0} := by
    ext x
    exact projection_mem_chartDomain ell x
  rw [h]
  exact isOpen_ne.preimage (ell.continuous.comp continuous_subtype_val)

/-- Fix the phase of a unit vector using a chosen nonzero coordinate. -/
def phaseSlice (ell : E →L[ℂ] ℂ) (x : UnitSphere E) : UnitSphere E :=
  (phase (ell x))⁻¹ • x

@[simp] theorem projection_phaseSlice (ell : E →L[ℂ] ℂ) (x : UnitSphere E) :
    projection (phaseSlice ell x) = projection x := projection_smul _ _

theorem phaseSlice_smul (ell : E →L[ℂ] ℂ) (z : Circle) (x : UnitSphere E)
    (hx : ell x ≠ 0) : phaseSlice ell (z • x) = phaseSlice ell x := by
  unfold phaseSlice
  simp only [circle_smul_coe, map_smul, smul_eq_mul, phase_mul z hx,
    mul_inv_rev, smul_smul, inv_mul_cancel_right]

theorem phaseSlice_coordinate (ell : E →L[ℂ] ℂ) (x : UnitSphere E)
    (hx : ell x ≠ 0) : ell (phaseSlice ell x) = (‖ell x‖ : ℂ) := by
  rw [phaseSlice, circle_smul_coe, map_smul, smul_eq_mul, Circle.coe_inv, phase_coe hx]
  simp [div_eq_mul_inv, mul_inv_rev, hx]

/-- The unit phase-fixed section; only its restriction to `chartDomain ell` is continuous. -/
def localSection (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E) : UnitSphere E :=
  phaseSlice ell (sphereRep p)

@[simp] theorem projection_localSection (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E) :
    projection (localSection ell p) = p := by simp [localSection]

theorem localSection_projection (ell : E →L[ℂ] ℂ) (x : UnitSphere E)
    (hx : ell x ≠ 0) : localSection ell (projection x) = phaseSlice ell x := by
  obtain ⟨z, hz⟩ := (projection_eq_iff_orbitRel (sphereRep (projection x)) x).mp
    (projection_sphereRep _)
  rw [localSection, ← hz]
  exact phaseSlice_smul ell z x hx

theorem continuousOn_phaseSlice (ell : E →L[ℂ] ℂ) :
    ContinuousOn (phaseSlice ell) (projection ⁻¹' chartDomain ell) := by
  change ContinuousOn (fun x : UnitSphere E => (phase (ell x))⁻¹ • x) _
  have h : ContinuousOn (fun x : UnitSphere E => phase (ell x))
      (projection ⁻¹' chartDomain ell) :=
    continuousOn_phase.comp (ell.continuous.comp continuous_subtype_val).continuousOn
      (fun x hx => (projection_mem_chartDomain ell x).mp hx)
  exact h.inv.smul continuousOn_id

theorem continuousOn_localSection (ell : E →L[ℂ] ℂ) :
    ContinuousOn (localSection ell) (chartDomain ell) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (isQuotientMap_projection.restrictPreimage_isOpen (isOpen_chartDomain ell)).continuous_iff.mpr
  have h : (chartDomain ell).domRestrict (localSection ell) ∘
      (chartDomain ell).restrictPreimage projection =
      (projection ⁻¹' chartDomain ell).domRestrict (phaseSlice ell) := by
    funext x
    exact localSection_projection ell x ((projection_mem_chartDomain ell x).mp x.property)
  rw [h]
  exact (continuousOn_phaseSlice ell).domRestrict

theorem phase_localSection (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) : phase (ell (localSection ell p)) = 1 := by
  change phase (ell ((phase (ell (sphereRep p)))⁻¹ • sphereRep p : UnitSphere E)) = 1
  rw [circle_smul_coe, map_smul]
  exact (phase_mul _ hp).trans (inv_mul_cancel _)

/-- The section has strictly positive real coordinate, fixing the phase uniquely. -/
theorem localSection_coordinate_pos (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) :
    ell (localSection ell p) = (‖ell (sphereRep p)‖ : ℂ) ∧
      0 < ‖ell (sphereRep p)‖ :=
  ⟨phaseSlice_coordinate ell (sphereRep p) hp, norm_pos_iff.mpr hp⟩

theorem phase_smul_localSection (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) (z : Circle) :
    phase (ell (z • localSection ell p : UnitSphere E)) = z := by
  rw [circle_smul_coe, map_smul]
  have hn : ell (localSection ell p) ≠ 0 :=
    (projection_mem_chartDomain ell _).mp (by simpa using hp)
  simpa [phase_localSection ell p hp] using phase_mul z hn

theorem localSection_unique (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) (x : UnitSphere E) (hx : projection x = p)
    (hphase : phase (ell x) = 1) : x = localSection ell p := by
  have hn : ell x ≠ 0 := (projection_mem_chartDomain ell x).mp (hx ▸ hp)
  have h := localSection_projection ell x hn
  simpa [hx, phaseSlice, hphase] using h.symm

/-- Actual product coordinates on the full inverse image of one projective open set. -/
def chartHomeomorph (ell : E →L[ℂ] ℂ) :
    (projection ⁻¹' chartDomain ell) ≃ₜ (chartDomain ell × Circle) where
  toFun x := (⟨projection x, x.property⟩, phase (ell (x : UnitSphere E)))
  invFun pz := ⟨pz.2 • localSection ell pz.1, by simp⟩
  left_inv x := by
    apply Subtype.ext
    change phase (ell (x : UnitSphere E)) • localSection ell (projection x) = x
    rw [localSection_projection ell x ((projection_mem_chartDomain ell x).mp x.property)]
    exact smul_inv_smul _ _
  right_inv pz := by
    apply Prod.ext
    · exact Subtype.ext (projection_smul _ _ |>.trans (projection_localSection ell _))
    · exact phase_smul_localSection ell pz.1 pz.1.property pz.2
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_projection.comp continuous_subtype_val).subtype_mk _
    · exact continuousOn_phase.comp_continuous
        (ell.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun x => (projection_mem_chartDomain ell x.val).mp x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.smul
      ((continuousOn_localSection ell).domRestrict.comp continuous_fst)

/-- The local chart as the standard bundle trivialization of the actual projection. -/
def trivialization (ell : E →L[ℂ] ℂ) :
    Bundle.Trivialization Circle (projection (E := E)) where
  toFun x := (projection x, phase (ell x))
  invFun pz := pz.2 • localSection ell pz.1
  source := projection ⁻¹' chartDomain ell
  target := chartDomain ell ×ˢ univ
  map_source' x hx := ⟨hx, mem_univ _⟩
  map_target' pz hpz := by simpa using hpz.1
  left_inv' x hx := by
    rw [localSection_projection ell x ((projection_mem_chartDomain ell x).mp hx)]
    exact smul_inv_smul _ _
  right_inv' pz hpz := by
    exact Prod.ext (by simp) (phase_smul_localSection ell pz.1 hpz.1 pz.2)
  open_source := (isOpen_chartDomain ell).preimage continuous_projection
  open_target := (isOpen_chartDomain ell).prod isOpen_univ
  continuousOn_toFun := continuous_projection.continuousOn.prodMk
    (continuousOn_phase.comp (ell.continuous.comp continuous_subtype_val).continuousOn
      (fun x hx => (projection_mem_chartDomain ell x).mp hx))
  continuousOn_invFun := continuousOn_snd.smul
    ((continuousOn_localSection ell).comp continuousOn_fst (fun _ hx => hx.1))
  baseSet := chartDomain ell
  open_baseSet := isOpen_chartDomain ell
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp] theorem trivialization_apply (ell : E →L[ℂ] ℂ) (x : UnitSphere E) :
    trivialization ell x = (projection x, phase (ell x)) := rfl

@[simp] theorem trivialization_symm_apply (ell : E →L[ℂ] ℂ)
    (p : Projectivization ℂ E) (z : Circle) :
    (trivialization ell).toOpenPartialHomeomorph.symm (p, z) =
      z • localSection ell p := rfl

theorem trivialization_equivariant (ell : E →L[ℂ] ℂ) (x : UnitSphere E)
    (hx : projection x ∈ chartDomain ell) (z : Circle) :
    trivialization ell (z • x) = (projection x, z * (trivialization ell x).2) := by
  rw [trivialization_apply, projection_smul, circle_smul_coe, map_smul]
  exact Prod.ext rfl (phase_mul z ((projection_mem_chartDomain ell x).mp hx))

/-- The change from the `m` section to the `ell` section, with column convention
`section_m = transition ell m • section_ell`. -/
def transition (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E) : Circle :=
  phase (ell (localSection m p))

theorem localSection_transition (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) :
    transition ell m p • localSection ell p = localSection m p := by
  have hn : ell (localSection m p) ≠ 0 :=
    (projection_mem_chartDomain ell _).mp (by simpa using hp)
  have h := localSection_projection ell (localSection m p) hn
  rw [projection_localSection] at h
  rw [h, transition, phaseSlice]
  exact smul_inv_smul _ _

theorem continuousOn_transition (ell m : E →L[ℂ] ℂ) :
    ContinuousOn (transition ell m) (chartDomain ell ∩ chartDomain m) := by
  apply continuousOn_phase.comp
    (ell.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn
        ((continuousOn_localSection m).mono inter_subset_right)))
  intro p hp
  exact (projection_mem_chartDomain ell _).mp (by simpa using hp.1)

theorem transition_self (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) : transition ell ell p = 1 :=
  phase_localSection ell p hp

theorem transition_cocycle (ell m n : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hl : p ∈ chartDomain ell) (hm : p ∈ chartDomain m) :
    transition ell m p * transition m n p = transition ell n p := by
  have hn : ell (localSection m p) ≠ 0 :=
    (projection_mem_chartDomain ell _).mp (by simpa using hl)
  change _ = phase (ell (localSection n p))
  rw [← localSection_transition m n p hm, circle_smul_coe, map_smul, smul_eq_mul,
    phase_mul _ hn]
  exact mul_comm _ _

theorem transition_inverse (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hl : p ∈ chartDomain ell) (hm : p ∈ chartDomain m) :
    transition m ell p = (transition ell m p)⁻¹ := by
  have h := transition_cocycle ell m ell p hl hm
  rw [transition_self ell p hl] at h
  exact eq_inv_of_mul_eq_one_right h

theorem trivialization_coordChange (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain m) (z : Circle) :
    (trivialization ell).coordChange (trivialization m) p z =
      transition m ell p * z := by
  change phase (m (z • localSection ell p : UnitSphere E)) = _
  rw [circle_smul_coe, map_smul]
  have hn : m (localSection ell p) ≠ 0 :=
    (projection_mem_chartDomain m _).mp (by simpa using hp)
  exact (phase_mul z hn).trans (mul_comm _ _)

/-- The phase charts cover projective space, including complex dimension one.
Separation by the continuous dual works even without finite dimensionality. -/
theorem exists_chartDomain (p : Projectivization ℂ E) :
    ∃ ell : E →L[ℂ] ℂ, p ∈ chartDomain ell := by
  have hn : ‖(sphereRep p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereRep p).property
  obtain ⟨ell, _, hell⟩ := exists_dual_vector ℂ (sphereRep p : E) (by simp [hn])
  refine ⟨ell, ?_⟩
  change ell (sphereRep p) ≠ 0
  rw [hell, hn]
  simp

/-- Genuine continuous, circle-equivariant bundle charts at every projective point. -/
theorem exists_equivariant_trivialization (p : Projectivization ℂ E) :
    ∃ t : Bundle.Trivialization Circle (projection (E := E)), p ∈ t.baseSet ∧
      ∀ (x : UnitSphere E), projection x ∈ t.baseSet →
        ∀ z : Circle, t (z • x) = (projection x, z * (t x).2) := by
  obtain ⟨ell, hp⟩ := exists_chartDomain p
  exact ⟨trivialization ell, hp, trivialization_equivariant ell⟩

/-- In complex dimension one the identity coordinate is a single global chart. -/
theorem chartDomain_complex_id :
    chartDomain (ContinuousLinearMap.id ℂ ℂ) = univ := by
  apply eq_univ_of_forall
  intro p
  change (sphereRep p : ℂ) ≠ 0
  intro h
  have hn := mem_sphere_zero_iff_norm.mp (sphereRep p).property
  simp [h] at hn

/-- Literal fibers of the actual sphere projection. -/
abbrev Fiber (p : Projectivization ℂ E) := {x : UnitSphere E // projection x = p}

instance fiberNonempty (p : Projectivization ℂ E) : Nonempty (Fiber p) :=
  ⟨⟨sphereRep p, projection_sphereRep p⟩⟩

instance fiberMulAction (p : Projectivization ℂ E) : MulAction Circle (Fiber p) where
  smul z x := ⟨z • x.val, (projection_smul z x.val).trans x.property⟩
  one_smul x := Subtype.ext (one_smul Circle x.val)
  mul_smul z w x := Subtype.ext (mul_smul z w x.val)

@[simp] theorem fiber_smul_coe (p : Projectivization ℂ E) (z : Circle) (x : Fiber p) :
    ((z • x : Fiber p) : UnitSphere E) = z • (x : UnitSphere E) := rfl

instance fiberContinuousSMul (p : Projectivization ℂ E) :
    ContinuousSMul Circle (Fiber p) where
  continuous_smul := by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

theorem exists_fiber_smul_eq {p : Projectivization ℂ E} (x y : Fiber p) :
    ∃ z : Circle, z • y = x := by
  obtain ⟨z, hz⟩ := (projection_eq_iff_orbitRel x.val y.val).mp
    (x.property.trans y.property.symm)
  exact ⟨z, Subtype.ext hz⟩

theorem fiber_smul_injective {p : Projectivization ℂ E} (x : Fiber p) :
    Function.Injective (fun z : Circle => z • x) := by
  intro z w h
  have h' : z • x.val = w • x.val := congrArg Subtype.val h
  have hfree : w⁻¹ * z = 1 := weightOne_free _ x.val (by
    rw [mul_smul, h', inv_smul_smul])
  have := congrArg (fun a : Circle => w * a) hfree
  simpa [mul_assoc] using this

instance fiberTorsor (p : Projectivization ℂ E) : Torsor Circle (Fiber p) where
  __ := fiberMulAction p
  sdiv x y := Classical.choose (exists_fiber_smul_eq x y)
  sdiv_smul' x y := Classical.choose_spec (exists_fiber_smul_eq x y)
  smul_sdiv' z x := fiber_smul_injective x
    (Classical.choose_spec (exists_fiber_smul_eq (z • x) x))

abbrev Total := Bundle.TotalSpace Circle (Fiber (E := E))

/-- The actual fiber total space is canonically equivalent to the original sphere. -/
def totalEquiv : Total (E := E) ≃ UnitSphere E where
  toFun x := x.snd.val
  invFun x := ⟨projection x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨p, x, hx⟩
    cases hx
    rfl
  right_inv _ := rfl

/-- Transport precisely the topology of the original sphere. -/
instance totalTopology : TopologicalSpace (Total (E := E)) :=
  TopologicalSpace.induced totalEquiv inferInstance

def totalHomeomorph : Total (E := E) ≃ₜ UnitSphere E :=
  totalEquiv.toHomeomorphOfIsInducing (IsInducing.induced totalEquiv)

@[simp] theorem totalHomeomorph_apply (x : Total (E := E)) :
    totalHomeomorph x = x.snd.val := rfl

theorem totalHomeomorph_proj (x : Total (E := E)) :
    projection (totalHomeomorph x) = x.proj := x.snd.property

/-- Transport the already constructed phase chart, preserving its actual projection. -/
def bundleTrivialization (ell : E →L[ℂ] ℂ) :
    Bundle.Trivialization Circle
      (Bundle.TotalSpace.proj (F := Circle) (E := Fiber (E := E))) :=
  let t := (trivialization ell).compHomeomorph totalHomeomorph
  { t with
    source_eq := by
      rw [t.source_eq]
      ext x
      simp only [mem_preimage, Function.comp_apply, totalHomeomorph_proj]
    proj_toFun := by
      intro x hx
      exact (t.proj_toFun x hx).trans (totalHomeomorph_proj x) }

@[simp] theorem bundleTrivialization_baseSet (ell : E →L[ℂ] ℂ) :
    (bundleTrivialization ell).baseSet = chartDomain ell := rfl

@[simp] theorem bundleTrivialization_apply (ell : E →L[ℂ] ℂ) (x : Total (E := E)) :
    bundleTrivialization ell x = (projection x.snd.val, phase (ell x.snd.val)) := rfl

def coordinateAt (p : Projectivization ℂ E) : E →L[ℂ] ℂ :=
  Classical.choose (exists_chartDomain p)

theorem mem_coordinateAt (p : Projectivization ℂ E) :
    p ∈ chartDomain (coordinateAt p) := Classical.choose_spec (exists_chartDomain p)

instance fiberBundle : FiberBundle Circle (Fiber (E := E)) where
  totalSpaceMk_isInducing' _ :=
    (IsInducing.induced totalEquiv).of_comp_iff.mp IsInducing.subtypeVal
  trivializationAtlas' := Set.range bundleTrivialization
  trivializationAt' p := bundleTrivialization (coordinateAt p)
  mem_baseSet_trivializationAt' p := mem_coordinateAt p
  trivialization_mem_atlas' p := ⟨coordinateAt p, rfl⟩

instance principalBundle : Bundle.IsPrincipalBundle (Fiber (E := E)) where
  trivialization_smul' e he p hp z x := by
    obtain ⟨ell, rfl⟩ := he.out
    change phase (ell ((z • x : Fiber p) : UnitSphere E)) =
      z * phase (ell (x : UnitSphere E))
    rw [fiber_smul_coe, circle_smul_coe, map_smul, smul_eq_mul]
    exact phase_mul z ((projection_mem_chartDomain ell x.val).mp
      (x.property.symm ▸ hp))

instance bundleTrivialization_memAtlas (ell : E →L[ℂ] ℂ) :
    MemTrivializationAtlas (bundleTrivialization ell) where
  out := ⟨ell, rfl⟩

theorem totalHomeomorph_bundleTrivialization_symm (ell : E →L[ℂ] ℂ)
    (p : Projectivization ℂ E) (z : Circle) :
    totalHomeomorph ((bundleTrivialization ell).toOpenPartialHomeomorph.symm (p, z)) =
      z • localSection ell p := rfl

theorem principalSection_eq (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain ell) :
    (bundleTrivialization ell).principalSection p =
      ⟨localSection ell p, projection_localSection ell p⟩ := by
  apply Subtype.ext
  have h := congrArg totalHomeomorph ((bundleTrivialization ell).mk_symm hp (1 : Circle))
  rw [totalHomeomorph_bundleTrivialization_symm, one_smul] at h
  simpa [Bundle.Trivialization.principalSection] using h

theorem principalSection_sdiv (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hl : p ∈ chartDomain ell) (hm : p ∈ chartDomain m) :
    (bundleTrivialization m).principalSection p /ₛ
      (bundleTrivialization ell).principalSection p = transition ell m p := by
  rw [(bundleTrivialization ell).sdiv_principalSection hl]
  rw [principalSection_eq m p hm]
  rfl


/-- The weight-`n` character as continuous complex-linear scalar operators.
For the upstream associated fibers of equivariant functions, weight `-1`
corresponds to the tautological convention and weight `1` to its dual. -/
def circleCharacter (n : ℤ) : ContRepresentation ℂ Circle ℂ where
  toMonoidHom :=
    { toFun := fun z => ((z : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        apply ContinuousLinearMap.ext
        intro w
        simp
      map_mul' := by
        intro z w
        apply ContinuousLinearMap.ext
        intro a
        simp [mul_zpow, mul_assoc] }

@[simp] theorem circleCharacter_apply (n : ℤ) (z : Circle) (a : ℂ) :
    circleCharacter n z a = ((z : ℂ) ^ n) * a := rfl

theorem continuous_circleCharacter (n : ℤ) : Continuous (circleCharacter n) := by
  exact ((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).zpow₀ n
    (fun z => Or.inl z.coe_ne_zero)).smul continuous_const

/-- The actual associated complex line: equivariant functions on each Hopf fiber.
The integer records the character used in the equivariance law. -/
abbrev AssociatedLine (n : ℤ) (p : Projectivization ℂ E) :=
  Fiber p →ₑ[(circleCharacter n).toRepresentation] ℂ

def associatedLinePrebundle (n : ℤ) :
    VectorPrebundle ℂ ℂ (AssociatedLine (E := E) n) :=
  (circleCharacter n).associatedVectorPrebundle (P := Fiber (E := E))
    (continuous_circleCharacter n)

instance associatedLineTotalTopology (n : ℤ) :
    TopologicalSpace (Bundle.TotalSpace ℂ (AssociatedLine (E := E) n)) :=
  (associatedLinePrebundle n).totalSpaceTopology

instance associatedLineFiberBundle (n : ℤ) : FiberBundle ℂ (AssociatedLine (E := E) n) :=
  (associatedLinePrebundle n).toFiberBundle

instance associatedLineVectorBundle (n : ℤ) : VectorBundle ℂ ℂ (AssociatedLine (E := E) n) :=
  (associatedLinePrebundle n).toVectorBundle

/-- Evaluation at any unit vector identifies its associated fiber with the actual complex line. -/
def associatedLineEval (n : ℤ) (p : Projectivization ℂ E) (x : Fiber p) :
    AssociatedLine n p ≃L[ℂ] ℂ :=
  (circleCharacter n).toRepresentation.evalContinuousLinearEquiv
    (fun z => (circleCharacter n z).continuous) x

@[simp] theorem associatedLineEval_apply (n : ℤ) (p : Projectivization ℂ E)
    (x : Fiber p) (f : AssociatedLine n p) : associatedLineEval n p x f = f x := rfl

theorem associatedLine_finrank (n : ℤ) (p : Projectivization ℂ E) :
    Module.finrank ℂ (AssociatedLine n p) = 1 := by
  rw [(associatedLineEval n p ⟨sphereRep p, projection_sphereRep p⟩).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

theorem continuous_character_action (n : ℤ) :
    Continuous (fun za : Circle × ℂ =>
      ((circleCharacter n).toRepresentation : Representation ℂ Circle ℂ) za.1 za.2) :=
  ((continuous_circleCharacter n).comp continuous_fst).clm_apply continuous_snd

/-- A linear local chart of the associated line, inherited from the genuine Hopf chart. -/
def associatedLineTrivialization (n : ℤ) (ell : E →L[ℂ] ℂ) :
    Bundle.Trivialization ℂ
      (Bundle.TotalSpace.proj (F := ℂ) (E := AssociatedLine (E := E) n)) :=
  (circleCharacter n).toRepresentation.associatedTrivialization
    (continuous_character_action n) (bundleTrivialization ell)

instance associatedLineTrivialization_isLinear (n : ℤ) (ell : E →L[ℂ] ℂ) :
    (associatedLineTrivialization n ell).IsLinear ℂ :=
  Representation.associatedTrivialization.isLinear _ _ _

/-- In the equivariant-function convention, coordinates from `ell` to `m`
multiply by `transition ell m ^ n`. In particular the inverse character gives
the ordinary tautological coordinate changes. -/
theorem associatedLine_coordChange (n : ℤ) (ell m : E →L[ℂ] ℂ)
    (p : Projectivization ℂ E) (hp : p ∈ chartDomain ell ∩ chartDomain m) (a : ℂ) :
    (Bundle.Trivialization.coordChangeL ℂ (associatedLineTrivialization n ell)
      (associatedLineTrivialization n m) p) a =
      ((transition ell m p : ℂ) ^ n) * a := by
  have h := Representation.associatedTrivialization_coordChangeL_apply
    (circleCharacter n).toRepresentation (continuous_character_action n)
    (bundleTrivialization ell) (bundleTrivialization m) hp a
  rw [principalSection_sdiv ell m p hp.1 hp.2] at h
  exact h

/-- For the inverse character, multiplying the scalar value by the unit vector
is independent of the chosen vector in the Hopf fiber. This fixes the
tautological, rather than dual, convention without making a Chern-class claim. -/
theorem inverseCharacter_evaluation_independent (p : Projectivization ℂ E)
    (f : AssociatedLine (-1) p) (x y : Fiber p) :
    (f x) • ((x : UnitSphere E) : E) = (f y) • ((y : UnitSphere E) : E) := by
  obtain ⟨z, rfl⟩ := exists_fiber_smul_eq x y
  have hf := map_smulₛₗ f z y
  change f (z • y) = ((z : ℂ) ^ (-1 : ℤ)) * f y at hf
  rw [hf, fiber_smul_coe, circle_smul_coe, smul_smul]
  congr 1
  simp [mul_comm, z.coe_ne_zero]

end IndexTheory.Donaldson.ComplexHopfAtlas
