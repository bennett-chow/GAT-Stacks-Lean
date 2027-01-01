/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import GraphPrincipal

/-! # The projective inverse row on every affine prime -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}

variable [IsIntegral M] [IsIntegral X] {ι : Type*} {p : M ⟶ X}
    {V : ι → M.Opens} {z : ∀ k, ι → Γ(M, V k)} {x : ι → X.functionField}

/-- A single nonvanishing cleared entry both selects the chart and
clears every generator of its graph ring over the base. -/
theorem chart_principal_iso (charts : GraphCharts p V z) (row : ChartRow p V z x)
    (U : X.Opens) [Nonempty U] (hu : IsAffineOpen U)
    (a : Γ(X, U)) (b : ι → Γ(X, U))
    (eq : ∀ k, algebraMap Γ(X, U) X.functionField (b k) = a • x k) (j : ι)
    (ne : Nonempty (X.basicOpen (b j))) : IsIso (p ∣_ X.basicOpen (b j)) := by
  let Y := V j ⊓ p ⁻¹ᵁ U
  have sub := chart_containment charts row U hu a b eq j
  have : Nonempty Y := ⟨⟨genericPoint M, sub (chart_generic row (X.basicOpen (b j)))⟩⟩
  let r := M.presheaf.map (homOfLE (show Y ≤ V j from inf_le_left)).op
  obtain ⟨hy, gen⟩ := charts.2 U hu j
  refine native_disc_scheme_restriction p U Y inf_le_right (b j) hu hy sub ?_
  let := (p.appLE U Y inf_le_right).hom.toAlgebra
  refine native_disc_inverse_patch Γ(X, U) (fun k => r (z j k)) (b j) ?_ gen ?_
  · intro u v he
    obtain ⟨_, _, F, base, _⟩ := row
    apply X.germToFunctionField_injective U
    rw [← base U Y inf_le_right u, ← base U Y inf_le_right v]
    change p.appLE U Y inf_le_right u = p.appLE U Y inf_le_right v at he
    rw [he]
  · intro k
    refine ⟨b k, ?_⟩
    rw [mul_comm]
    exact (chart_cleared row U j k Y inf_le_right inf_le_left a b eq).symm

/-- Pull a point back along the actual restricted isomorphism.
Its stalk recovers every ratio as a regular fraction downstairs. -/
theorem chart_at_iso (charts : GraphCharts p V z) (row : ChartRow p V z x)
    (U : X.Opens) [Nonempty U] (hu : IsAffineOpen U) (t : U)
    (W : X.Opens) (hw : t.val ∈ W) [IsIso (p ∣_ W)] :
    nativeDiscInverseGerm Γ(X, U) x (hu.primeIdealOf t).asIdeal := by
  obtain ⟨y, he⟩ := (ConcreteCategory.bijective_of_isIso (p ∣_ W).base).surjective
    (show ↥W from ⟨t.val, hw⟩)
  have hy : p y.val = t.val := by
    rw [← morphismRestrict_base_coe]
    exact congrArg Subtype.val he
  have : IsOpenImmersion (p ∣_ W) := IsOpenImmersion.of_isIso _
  have : IsIso (p.stalkMap y.val) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap p W y).hom).mp inferInstance
  obtain ⟨i, hi⟩ := charts.1.1 y.val
  let Y := V i ⊓ p ⁻¹ᵁ U
  let m : Y := ⟨y.val, hi, show p y.val ∈ U by rw [hy]; exact t.property⟩
  have : Nonempty Y := ⟨m⟩
  let r := M.presheaf.map (homOfLE (show Y ≤ V i from inf_le_left)).op
  refine ⟨i, (row.2.1 i).mpr ⟨⟨_, hi⟩⟩, ?_⟩
  intro j
  obtain ⟨s, hs, b, hb⟩ := native_disc_stalk_ratios p U hu Y inf_le_right
    (charts.2 U hu i).1 m (ConcreteCategory.bijective_of_isIso (p.stalkMap y.val)).surjective
    (r (z i j))
  have et : (⟨p m.val, m.property.2⟩ : U) = t := Subtype.ext hy
  exact ⟨s, by rwa [et] at hs, b, (chart_ratio_iff row U i j Y inf_le_right inf_le_left s b).mp hb⟩

/-- Agreement at every scheme prime, before any complex evaluation. -/
theorem chart_inverse [Finite ι] (p : M ⟶ X) (V : ι → M.Opens)
    (z : ∀ k, ι → Γ(M, V k)) (x : ι → X.functionField) : ChartInverse p V z x := by
  intro charts row
  refine ⟨row.1, ?_⟩
  intro U hu _ t
  let : Nonempty U := ⟨t⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hu
  constructor
  · intro germ
    obtain ⟨_, a, b, _, eq, _, test⟩ := native_disc_local_ratios Γ(X, U) x row.1
    obtain ⟨k, j, hj⟩ := (test _ (hu.primeIdealOf t).isPrime).mp germ
    have ht := ((native_disc_scheme_graph p).1 U hu t _).mpr hj
    exact ⟨_, ht, chart_principal_iso charts row U hu (a k) (b k) (eq k) j ⟨⟨_, ht⟩⟩⟩
  rintro ⟨W, hw, hi⟩
  exact chart_at_iso charts row U hu t W hw

end MMPCheck.Projective
end
