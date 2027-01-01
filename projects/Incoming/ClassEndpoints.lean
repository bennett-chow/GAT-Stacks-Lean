/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming reference classes.
-/
import ClassAmbient

/-! # Comparison modulo smooth ambient ddᶜ

Only the equality relation on the given forms is used. The functions defining
exact differences must extend as smooth ambient germs at the singular points.
The larger space of all two-forms is convenient for comparing representatives.
-/

noncomputable section
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {Y Z F V : Type*} [TopologicalSpace Y] {n : ℕ}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)

variable (p : Y → Z) (f : Y → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) (r : V → Z)

/-- The differences allowed in comparing smooth Bott–Chern representatives.
Here p and r include the complex points and their regular locus into the same
set of scheme arrows. No bound is imposed on an arbitrary smooth function
defined only on the regular locus, as such a function is not a witness. -/
def ambientDdc : Submodule ℝ (Form F V 2) where
  carrier := {A | ∃ (a₀ : Z → ℝ) (a : C^∞⟮II, V; ℝ⟯),
    (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ p)) ∧
    ⇑a = a₀ ∘ r ∧ A = manifoldDdc J a a.contMDiff}
  zero_mem' := by
    let a : C^∞⟮II, V; ℝ⟯ := 0
    exact ⟨fun _ => 0, a, ambient_zero (ratio_patches_of_embedding f hf)
      (fun y => Function.ne_iff.mp (f y).rep_nonzero), rfl,
      (manifoldDdc_const J 0 a.contMDiff).symm⟩
  add_mem' := by
    rintro A B ⟨a₀, a, ha, ea, rfl⟩ ⟨b₀, b, hb, eb, rfl⟩
    refine ⟨fun z => a₀ z + b₀ z, a + b, fun y => ambient_add (ha y) (hb y), ?_,
      (manifoldDdc_add J a.contMDiff b.contMDiff (a + b).contMDiff).symm⟩
    funext v
    exact congrArg₂ (· + ·) (congrFun ea v) (congrFun eb v)
  smul_mem' := by
    rintro t A ⟨a₀, a, ha, ea, rfl⟩
    refine ⟨fun z => t * a₀ z, t • a, fun y => ambient_smul t (ha y), ?_,
      (manifoldDdc_smul J t a.contMDiff (t • a).contMDiff).symm⟩
    funext v
    exact congrArg (t * ·) (congrFun ea v)

/-- Equality in the quotient is exactly equality up to the restriction of
a single globally defined, locally ambient smooth primitive. -/
theorem class_primitive (A A' : Form F V 2) :
    let D := ambientDdc (F := F) p f hf r
    D.mkQ A = D.mkQ A' ↔ ∃ (a₀ : Z → ℝ) (a : C^∞⟮II, V; ℝ⟯),
      (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ p)) ∧
      ⇑a = a₀ ∘ r ∧ A = A' + manifoldDdc J a a.contMDiff := by
  intro D
  change Submodule.Quotient.mk (p := D) A = Submodule.Quotient.mk A' ↔ _
  rw [Submodule.Quotient.eq D]
  constructor
  · rintro ⟨a₀, a, ha, ea, he⟩
    exact ⟨a₀, a, ha, ea, (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩
  rintro ⟨a₀, a, ha, ea, he⟩
  exact ⟨a₀, a, ha, ea, sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))⟩

/-- The two class equalities determine the correction to the affine slope
before any flow potential is used. -/
theorem class_endpoints (A B A' χ' : Form F V 2) {T : ℝ} (hT : 0 < T) :
    let D := ambientDdc (F := F) p f hf r
    D.mkQ A = D.mkQ A' → D.mkQ B = D.mkQ A' + T • D.mkQ χ' →
    ∃ (a₀ b₀ : Z → ℝ) (a b : C^∞⟮II, V; ℝ⟯),
      (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ p)) ∧
      (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (b₀ ∘ p)) ∧
      ⇑a = a₀ ∘ r ∧ ⇑b = b₀ ∘ r ∧
      A = A' + manifoldDdc J a a.contMDiff ∧
      B = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff := by
  intro D hA hB
  have hs : D.mkQ (T⁻¹ • (B - A)) = D.mkQ χ' := by
    rw [map_smul, map_sub, hB, hA, add_sub_cancel_left, inv_smul_smul₀ hT.ne']
  obtain ⟨a₀, a, ha, ea, eA⟩ := (class_primitive p f hf r A A').mp hA
  obtain ⟨b₀, b, hb, eb, es⟩ := (class_primitive p f hf r _ χ').mp hs
  refine ⟨a₀, b₀, a, b, ha, hb, ea, eb, eA, ?_⟩
  have eq := congrArg (fun W : Form F V 2 => T • W) es
  rw [smul_inv_smul₀ hT.ne', smul_add] at eq
  have hd : manifoldDdc J (a + T • b) (a + T • b).contMDiff =
      manifoldDdc J a a.contMDiff + manifoldDdc J (T • b) (T • b).contMDiff :=
    manifoldDdc_add J a.contMDiff (T • b).contMDiff (a + T • b).contMDiff
  have hb' : manifoldDdc J (T • b) (T • b).contMDiff = T • manifoldDdc J b b.contMDiff :=
    manifoldDdc_smul J T b.contMDiff (T • b).contMDiff
  rw [hd, hb', sub_eq_iff_eq_add.mp eq, eA]
  abel

end MMPCheck
end
