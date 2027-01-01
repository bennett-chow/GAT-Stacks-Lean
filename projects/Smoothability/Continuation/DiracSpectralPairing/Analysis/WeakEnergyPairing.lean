import Continuation.DiracHeat.Analysis.WeakEnergyEigenspace

/-! The original donor weak-eigenspace pairing from faithful actual domain pairs.
Selected proof bodies are literal from fixed donor 1e3d52b. No higher Sobolev domain is assumed. -/

noncomputable section
open ContinuousLinearMap
namespace IndexTheory.SpinCIndex.ProWeakEnergyPairingConsumer

variable {V W H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Green pairing transfers the exact first-order pair to the opposite
weak squared-operator eigen-equation, including rate zero. -/
theorem mem_opposite_weakEnergy_of_dirac_pair
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    {r : ℝ} {u : V} {v : W} (hvj : j v = D u) (hvD : D' v = (r : ℂ) • i u) :
    v ∈ weakEnergyEigenspace j D' r := by
  change ∀ w, inner ℂ (D' v) (D' w) = (r : ℂ) * inner ℂ (j v) (j w)
  intro w
  rw [hvD, inner_smul_left, Complex.conj_ofReal, ← hgreen u w, ← hvj]

end IndexTheory.SpinCIndex.ProWeakEnergyPairingConsumer

namespace IndexTheory.SpinCIndex.ProWeakPairingFromDomainsConsumer

variable {V W H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Faithful opposite domain representatives induce the original complex
Dirac map on the weak eigenspaces. -/
theorem exists_weakEnergyDirac_linearMap_of_domain_pairs
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (r : ℝ)
    (hpair : ∀ u : weakEnergyEigenspace i D r,
      ∃ v : W, j v = D u.val ∧ D' v = (r : ℂ) • i u.val)
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    (hj : Function.Injective j) :
    ∃ P : weakEnergyEigenspace i D r →ₗ[ℂ] weakEnergyEigenspace j D' r,
      ∀ u, j (P u).val = D u.val ∧ D' (P u).val = (r : ℂ) • i u.val := by
  have hp (u : weakEnergyEigenspace i D r) :
      ∃ v : weakEnergyEigenspace j D' r,
        j v.val = D u.val ∧ D' v.val = (r : ℂ) • i u.val := by
    obtain ⟨v, hvj, hvD⟩ := hpair u
    exact ⟨⟨v, ProWeakEnergyPairingConsumer.mem_opposite_weakEnergy_of_dirac_pair
      i j D D' hgreen hvj hvD⟩, hvj, hvD⟩
  choose v hvj hvD using hp
  let P : weakEnergyEigenspace i D r →ₗ[ℂ] weakEnergyEigenspace j D' r :=
    { toFun := v
      map_add' := by
        intro u w
        apply Subtype.ext
        apply hj
        simp only [hvj, Submodule.coe_add, map_add]
      map_smul' := by
        intro z u
        apply Subtype.ext
        apply hj
        simp only [hvj, Submodule.coe_smul, map_smul, RingHom.id_apply] }
  exact ⟨P, fun u => ⟨hvj u, hvD u⟩⟩

/-- At a nonzero rate, opposite maximal-domain representatives give the
original Dirac equivalence with inverse equal to the opposite map divided
by that same rate. -/
theorem exists_weakEnergyDirac_linearEquiv_of_domain_pairs
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (r : ℝ) (hr : r ≠ 0)
    (hpairp : ∀ u : weakEnergyEigenspace i D r,
      ∃ v : W, j v = D u.val ∧ D' v = (r : ℂ) • i u.val)
    (hpairn : ∀ v : weakEnergyEigenspace j D' r,
      ∃ u : V, i u = D' v.val ∧ D u = (r : ℂ) • j v.val)
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ e : weakEnergyEigenspace i D r ≃ₗ[ℂ] weakEnergyEigenspace j D' r,
      ∀ u, j (e u).val = D u.val ∧ D' (e u).val = (r : ℂ) • i u.val := by
  have hgreen' (v : W) (u : V) : inner ℂ (D' v) (i u) = inner ℂ (j v) (D u) := by
    have h := congrArg (starRingEnd ℂ) (hgreen u v)
    simpa only [inner_conj_symm] using h.symm
  obtain ⟨P, hP⟩ := exists_weakEnergyDirac_linearMap_of_domain_pairs i j D D' r hpairp hgreen hj
  obtain ⟨N, hN⟩ := exists_weakEnergyDirac_linearMap_of_domain_pairs j i D' D r hpairn hgreen' hi
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let e : weakEnergyEigenspace i D r ≃ₗ[ℂ] weakEnergyEigenspace j D' r :=
    { P with
      invFun := fun v => (r : ℂ)⁻¹ • N v
      left_inv := by
        intro u
        apply Subtype.ext
        apply hi
        change i (((r : ℂ)⁻¹ • N (P u)).val) = i u.val
        simp only [Submodule.coe_smul, map_smul]
        rw [(hN (P u)).1, (hP u).2, smul_smul, inv_mul_cancel₀ hr', one_smul]
      right_inv := by
        intro v
        apply Subtype.ext
        apply hj
        change j ((P ((r : ℂ)⁻¹ • N v)).val) = j v.val
        simp only [map_smul, Submodule.coe_smul]
        rw [(hP (N v)).1, (hN v).2, smul_smul, inv_mul_cancel₀ hr', one_smul] }
  exact ⟨e, hP⟩

end IndexTheory.SpinCIndex.ProWeakPairingFromDomainsConsumer
