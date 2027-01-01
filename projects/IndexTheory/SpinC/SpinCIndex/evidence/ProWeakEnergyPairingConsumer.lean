import IndexTheory.SpinCIndex.WeakEnergyEigenspace

/-! First-order pairing of the original weak energy eigenspaces. The
opposite form-domain representative is derived from the actual resolvent
pair, without a smooth-eigenvector or higher-order regularity assumption. -/

noncomputable section
open ContinuousLinearMap
namespace IndexTheory.SpinCIndex.ProWeakEnergyPairingConsumer

variable {V W H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The SAME resolvent pair puts the first Dirac derivative of a weak
eigenvector in the opposite ORIGINAL form domain, with the exact equation. -/
theorem exists_weakEnergy_dirac_pair
    [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hpair : ∀ f, ∃ v : W, j v = D (energySolution i D h f) ∧
      D' v = f - i (energySolution i D h f))
    {r : ℝ} (hr : 0 ≤ r) {u : V} (hu : u ∈ weakEnergyEigenspace i D r) :
    ∃ v : W, j v = D u ∧ D' v = (r : ℂ) • i u := by
  obtain ⟨v, hvj, hvD⟩ := hpair (i u)
  have hr1 : r + 1 ≠ 0 := ne_of_gt (by linarith)
  have hc : ((r + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1
  have hs : energySolution (𝕜 := ℂ) i D h (i u) = ((r + 1 : ℝ) : ℂ)⁻¹ • u :=
    energySolution_of_mem_weakEnergyEigenspace i D h hr1 hu
  rw [hs, map_smul] at hvj hvD
  refine ⟨((r + 1 : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [map_smul, hvj, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rw [map_smul, hvD, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
    calc
      _ = ((((r + 1 : ℝ) : ℂ) - 1)) • i u := by rw [sub_smul, one_smul]
      _ = (r : ℂ) • i u := by congr 1; push_cast; ring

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

/-- The actual resolvent pair and Green identity supply an opposite weak
energy eigenvector, preserving both original first-order equations. -/
theorem exists_opposite_weakEnergy_pair
    [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hpair : ∀ f, ∃ v : W, j v = D (energySolution i D h f) ∧
      D' v = f - i (energySolution i D h f))
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    {r : ℝ} (hr : 0 ≤ r) (u : weakEnergyEigenspace i D r) :
    ∃ v : weakEnergyEigenspace j D' r,
      j v.val = D u.val ∧ D' v.val = (r : ℂ) • i u.val := by
  obtain ⟨v, hvj, hvD⟩ := exists_weakEnergy_dirac_pair i j D D' h hpair hr u.property
  exact ⟨⟨v, mem_opposite_weakEnergy_of_dirac_pair i j D D' hgreen hvj hvD⟩, hvj, hvD⟩

/-- Faithfulness makes the opposite representatives into the complex-linear
map induced by the ORIGINAL first-order differential. -/
theorem exists_weakEnergyDirac_linearMap
    [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hpair : ∀ f, ∃ v : W, j v = D (energySolution i D h f) ∧
      D' v = f - i (energySolution i D h f))
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    (hj : Function.Injective j) {r : ℝ} (hr : 0 ≤ r) :
    ∃ P : weakEnergyEigenspace i D r →ₗ[ℂ] weakEnergyEigenspace j D' r,
      ∀ u, j (P u).val = D u.val ∧ D' (P u).val = (r : ℂ) • i u.val := by
  choose v hvj hvD using exists_opposite_weakEnergy_pair i j D D' h hpair hgreen hr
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

/-- Positive weak energy eigenspaces are paired by the actual differential.
The inverse is the opposite differential divided by the SAME positive rate. -/
theorem exists_weakEnergyDirac_linearEquiv
    [CompleteSpace V] [CompleteSpace W] [CompleteSpace H] [CompleteSpace F]
    (i : V →L[ℂ] H) (j : W →L[ℂ] F) (D : V →L[ℂ] F) (D' : W →L[ℂ] H)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hn : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖j v‖ ^ 2 + ‖D' v‖ ^ 2)
    (hpairp : ∀ f, ∃ v : W, j v = D (energySolution i D hp f) ∧
      D' v = f - i (energySolution i D hp f))
    (hpairn : ∀ f, ∃ u : V, i u = D' (energySolution j D' hn f) ∧
      D u = f - j (energySolution j D' hn f))
    (hgreen : ∀ u v, inner ℂ (D u) (j v) = inner ℂ (i u) (D' v))
    (hi : Function.Injective i) (hj : Function.Injective j) {r : ℝ} (hr : 0 < r) :
    ∃ e : weakEnergyEigenspace i D r ≃ₗ[ℂ] weakEnergyEigenspace j D' r,
      ∀ u, j (e u).val = D u.val ∧ D' (e u).val = (r : ℂ) • i u.val := by
  have hgreen' (v : W) (u : V) : inner ℂ (D' v) (i u) = inner ℂ (j v) (D u) := by
    have h := congrArg (starRingEnd ℂ) (hgreen u v)
    simpa only [inner_conj_symm] using h.symm
  obtain ⟨P, hP⟩ := exists_weakEnergyDirac_linearMap i j D D' hp hpairp hgreen hj hr.le
  obtain ⟨N, hN⟩ := exists_weakEnergyDirac_linearMap j i D' D hn hpairn hgreen' hi hr.le
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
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

#check @exists_weakEnergy_dirac_pair
#print axioms exists_weakEnergy_dirac_pair
#check @mem_opposite_weakEnergy_of_dirac_pair
#print axioms mem_opposite_weakEnergy_of_dirac_pair
#check @exists_opposite_weakEnergy_pair
#print axioms exists_opposite_weakEnergy_pair

#check @exists_weakEnergyDirac_linearMap
#print axioms exists_weakEnergyDirac_linearMap

#check @exists_weakEnergyDirac_linearEquiv
#print axioms exists_weakEnergyDirac_linearEquiv

end IndexTheory.SpinCIndex.ProWeakEnergyPairingConsumer
