/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscStalkRatios
import OriginalDiscSchemeGraphSources

/-! # The exact isomorphism locus of the projective graph -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- The ratio locus is exactly the isomorphism locus. Allow an
arbitrary open isomorphism neighborhood in the reverse direction. -/
def nativeDiscGraphLocusContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)]
    {K : Type*} [Field K] [Algebra Γ(X, U) K] [IsFractionRing Γ(X, U) K]
    {ι : Type*} [Finite ι] (x : ι → K), (∃ j, x j = 1) → nativeDiscGraphCharts p U x →
    ∀ t : U, nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal ↔
      ∃ W : X.Opens, t.val ∈ W ∧ IsIso (p ∣_ W)

private lemma lift_over_iso (p : M ⟶ X) {W : X.Opens} (t : W)
    [IsIso (p ∣_ W)] : ∃ m : M, p m = t.val ∧ Function.Surjective (p.stalkMap m) := by
  obtain ⟨m, hm⟩ := (ConcreteCategory.bijective_of_isIso (p ∣_ W).base).surjective t
  have he : p m.val = t.val := (morphismRestrict_base_coe p W m).symm.trans
    (congrArg Subtype.val hm)
  have : IsIso (p.stalkMap m.val) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap p W m).hom).mp inferInstance
  exact ⟨m.val, he, (ConcreteCategory.bijective_of_isIso _).surjective⟩

/-- The full scheme isomorphism locus on the affine base is
exactly the locus of extension of the projective ratios. -/
theorem native_disc_graph_locus (p : M ⟶ X) : nativeDiscGraphLocusContract p := by
  intro U hU _ K _ _ _ ι _ x hx hc t
  constructor
  · intro hg
    obtain ⟨d, hd, hi⟩ := native_disc_graph_iso p U hU x hx hc t hg
    exact ⟨X.basicOpen d, hd, hi⟩
  rintro ⟨W, hw, hi⟩
  obtain ⟨m, hm, hs⟩ := lift_over_iso p (W := W) ⟨t.val, hw⟩
  obtain ⟨V, cover, charts⟩ := hc
  have hmU : p m ∈ U := hm.symm ▸ t.property
  obtain ⟨k, hk, hmk⟩ := cover m hmU
  obtain ⟨e, hV, z, f, hf, hz, _, _⟩ := charts k hk
  let : Algebra Γ(X, U) Γ(M, V k) := (p.appLE U (V k) e).hom.toAlgebra
  have : IsDomain Γ(M, V k) := hf.isDomain f.toRingHom
  have ht : (⟨p m, e hmk⟩ : U) = t := Subtype.ext hm
  refine ⟨k, hk, fun j => ?_⟩
  obtain ⟨s, hs', b, hb⟩ :=
    native_disc_stalk_ratios p U hU (V k) e hV ⟨m, hmk⟩ hs (z j)
  refine ⟨s, ht ▸ hs', b, ?_⟩
  change algebraMap Γ(X, U) Γ(M, V k) b =
    algebraMap Γ(X, U) Γ(M, V k) s * z j at hb
  rw [Algebra.smul_def, ← f.commutes, hb, map_mul, f.commutes, hz]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_locus))

end DifferentialGeometry.PDE.RicciFlow
end
