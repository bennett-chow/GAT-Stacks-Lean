/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.ProjectiveSpace.Topology
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Real and complex projective topology on the native projectivization

The existing quotient topology is retained. Normalization identifies it with
unit-sphere orbits by unit-norm scalars. The compact scalar sphere supplies
Hausdorff separation; finite-dimensional vector spaces give compactness.
-/

noncomputable section

open Metric Topology

namespace Projectivization

variable (K : Type*) [RCLike K]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]

private theorem unitSphere_ne_zero (x : sphere (0 : V) 1) : (x : V) ≠ 0 := by
  intro hx
  have h := mem_sphere_zero_iff_norm.mp x.prop
  simp [hx] at h

/-- The actual projective class of a unit vector. -/
def unitSphereProjection (x : sphere (0 : V) 1) : Projectivization K V :=
  mk K x (unitSphere_ne_zero x)

/-- The unit-sphere projection is continuous for the existing quotient topology. -/
theorem continuous_unitSphereProjection :
    Continuous (unitSphereProjection K (V := V)) :=
  (DifferentialGeometry.ProjectiveSpace.continuous_mk' K V).comp
    (continuous_subtype_val.subtype_mk unitSphere_ne_zero)

private def normalizeUnitSphere (v : {v : V // v ≠ 0}) : sphere (0 : V) 1 :=
  ⟨(RCLike.ofReal ‖(v : V)‖⁻¹ : K) • (v : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.prop)]⟩

private theorem continuous_normalizeUnitSphere :
    Continuous (normalizeUnitSphere K (V := V)) := by
  apply Continuous.subtype_mk
  exact (RCLike.continuous_ofReal.comp
    (continuous_subtype_val.norm.inv₀ (fun v ↦ norm_ne_zero_iff.mpr v.prop))).smul
      continuous_subtype_val

private theorem projection_normalize (v : {v : V // v ≠ 0}) :
    unitSphereProjection K (normalizeUnitSphere K v) = mk' K v := by
  apply (mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨RCLike.ofReal ‖(v : V)‖⁻¹, rfl⟩

private theorem quotient_unitSphereProjection :
    IsQuotientMap (unitSphereProjection K (V := V)) := by
  apply IsQuotientMap.of_comp (continuous_normalizeUnitSphere K)
    (continuous_unitSphereProjection K)
  have h : unitSphereProjection K (V := V) ∘ normalizeUnitSphere K = mk' K := by
    funext v
    exact projection_normalize K v
  rw [h]
  exact DifferentialGeometry.ProjectiveSpace.isQuotientMap_mk' K V

/-- Every projective point has a unit representative, including the empty-space case. -/
theorem unitSphereProjection_surjective :
    Function.Surjective (unitSphereProjection K (V := V)) :=
  (quotient_unitSphereProjection K).surjective

/-- Equality of unit representatives is exactly the unit-scalar orbit relation. -/
theorem unitSphereProjection_eq_iff (x y : sphere (0 : V) 1) :
    unitSphereProjection K x = unitSphereProjection K y ↔
      ∃ a : sphere (0 : K) 1, a • y = x := by
  rw [unitSphereProjection, unitSphereProjection, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have hn := congrArg norm ha
    rw [norm_smul, mem_sphere_zero_iff_norm.mp x.prop,
      mem_sphere_zero_iff_norm.mp y.prop, mul_one] at hn
    exact ⟨⟨a, mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩

private def unitOrbitMap : MulAction.orbitRel.Quotient (sphere (0 : K) 1)
    (sphere (0 : V) 1) → Projectivization K V :=
  Quotient.lift (unitSphereProjection K)
    (fun x y h ↦ (unitSphereProjection_eq_iff K x y).mpr h)

private theorem unitOrbitMap_bijective : Function.Bijective (unitOrbitMap K (V := V)) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact Quotient.sound ((unitSphereProjection_eq_iff K x y).mp h)
  · intro p
    obtain ⟨x, rfl⟩ := unitSphereProjection_surjective K p
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The native projectivization with its existing topology is the unit-sphere orbit space. -/
def unitSphereQuotientHomeomorph :
    MulAction.orbitRel.Quotient (sphere (0 : K) 1) (sphere (0 : V) 1) ≃ₜ
      Projectivization K V :=
  (Equiv.ofBijective (unitOrbitMap K) (unitOrbitMap_bijective K)).toHomeomorph (fun U ↦ by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage,
      ← (quotient_unitSphereProjection K).isOpen_preimage]
    rfl)

/-- The homeomorphism takes the orbit of a vector to that same vector's projective class. -/
theorem unitSphereQuotientHomeomorph_mk (x : sphere (0 : V) 1) :
    unitSphereQuotientHomeomorph K (Quotient.mk _ x) = unitSphereProjection K x := rfl

/-- Projecting unit vectors is an open quotient map. -/
theorem isOpenQuotientMap_unitSphereProjection :
    IsOpenQuotientMap (unitSphereProjection K (V := V)) :=
  (unitSphereQuotientHomeomorph K (V := V)).isOpenQuotientMap.comp
    (MulAction.isOpenQuotientMap_quotientMk
      (Γ := sphere (0 : K) 1) (T := sphere (0 : V) 1))

/-- Compactness of the unit scalar group makes the native projectivization Hausdorff. -/
scoped instance rclikeT2Space : T2Space (Projectivization K V) := by
  have : ProperSpace K := FiniteDimensional.proper_rclike K K
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_unitSphereProjection K)).mpr
  let C : Set (sphere (0 : K) 1 × (sphere (0 : V) 1 × sphere (0 : V) 1)) :=
    {z | z.1 • z.2.2 = z.2.1}
  have hc : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
  have he : Prod.snd '' C =
      {p : sphere (0 : V) 1 × sphere (0 : V) 1 |
        unitSphereProjection K p.1 = unitSphereProjection K p.2} := by
    ext p
    constructor
    · rintro ⟨⟨a, q⟩, h, rfl⟩
      exact (unitSphereProjection_eq_iff K q.1 q.2).mpr ⟨a, h⟩
    · intro h
      obtain ⟨a, ha⟩ := (unitSphereProjection_eq_iff K p.1 p.2).mp h
      exact ⟨⟨a, p⟩, ha, rfl⟩
  rw [← he]
  exact isProperMap_snd_of_compactSpace.isClosedMap C hc

/-- Finite-dimensional real or complex projective space is compact. -/
scoped instance rclikeCompactSpace [FiniteDimensional K V] :
    CompactSpace (Projectivization K V) := by
  have : ProperSpace V := FiniteDimensional.proper_rclike K V
  exact (unitSphereProjection_surjective K).compactSpace (continuous_unitSphereProjection K)

/-- The open quotient preserves a countable base. -/
scoped instance rclikeSecondCountableTopology [SecondCountableTopology V] :
    SecondCountableTopology (Projectivization K V) :=
  (isOpenQuotientMap_unitSphereProjection K).secondCountableTopology

/-- The finite-dimensional projective quotient is metrizable, without choosing a metric. -/
scoped instance rclikeMetrizableSpace [FiniteDimensional K V] :
    TopologicalSpace.MetrizableSpace (Projectivization K V) := by
  have : ProperSpace V := FiniteDimensional.proper_rclike K V
  have := rclikeT2Space K (V := V)
  have := rclikeCompactSpace K (V := V)
  have := rclikeSecondCountableTopology K (V := V)
  infer_instance

end Projectivization
