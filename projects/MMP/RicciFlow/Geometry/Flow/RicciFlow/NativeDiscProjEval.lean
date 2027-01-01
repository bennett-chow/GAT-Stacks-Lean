/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjCover

/-! # Finite cleared entries at scheme points -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- On any given nonempty affine open, choose a finite list of
cleared rows before testing points. Detect the entire isomorphism
locus and identify the test for arbitrary evaluation kernels. -/
def nativeDiscProjEvalContract [IsIntegral X] (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsNoetherianRing Γ(X, U)]
    {l : ℕ} (x : Fin l → X.functionField), (∃ j, x j = 1) →
    (∀ t : U, nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal ↔
      ∃ O : X.Opens, t.val ∈ O ∧ IsIso (p ∣_ O)) →
    (∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Fin l → Γ(X, U)),
      Ideal.span (Set.range a) = nativeDiscDenominators Γ(X, U) x ∧
      (∀ k j, algebraMap Γ(X, U) X.functionField (b k j) = a k • x j) ∧
      ∀ t : X, (t ∈ U ∧ ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
        ∃ k j, t ∈ X.basicOpen (b k j)) ∧
    ∀ q : PrimeSpectrum Γ(X, U), nativeDiscInverseGerm Γ(X, U) x q.asIdeal ↔
      ∃ O : X.Opens, hU.fromSpec q ∈ O ∧ IsIso (p ∣_ O)

/-- Use the affine chart isomorphism in both directions. The
clearing is independent of the prime, including nonclosed points. -/
theorem native_disc_proj_eval [IsIntegral X] (p : M ⟶ X) :
    nativeDiscProjEvalContract p := by
  intro U hU _ _ l x hx ho
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨n, a, b, ha, hb, _, ht⟩ := native_disc_local_ratios Γ(X, U) x hx
  constructor
  · refine ⟨n, a, b, ha, hb, fun t => ?_⟩
    constructor
    · rintro ⟨hu, h⟩
      let y : U := ⟨t, hu⟩
      obtain ⟨k, j, hj⟩ := (ht _ (hU.primeIdealOf y).isPrime).mp ((ho y).mpr h)
      exact ⟨k, j, ((native_disc_scheme_graph p).1 U hU y _).mpr hj⟩
    rintro ⟨k, j, hj⟩
    have hu := X.basicOpen_le _ hj
    let y : U := ⟨t, hu⟩
    refine ⟨hu, (ho y).mp ((ht _ (hU.primeIdealOf y).isPrime).mpr ⟨k, j, ?_⟩)⟩
    exact ((native_disc_scheme_graph p).1 U hU y _).mp hj
  intro q
  have he : hU.primeIdealOf (hU.isoSpec.inv q) = q := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q
    rw [Iso.inv_hom_id]
    rfl
  have hh := ho (hU.isoSpec.inv q)
  rw [he] at hh
  exact hh

end DifferentialGeometry.PDE.RicciFlow
end
