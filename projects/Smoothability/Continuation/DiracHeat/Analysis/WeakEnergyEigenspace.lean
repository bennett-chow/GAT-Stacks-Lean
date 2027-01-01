import Continuation.DiracHeat.Analysis.EnergyResolventSpectrum

/-!
# Weak energy eigenspaces and the constructed resolvent

The weak equation is stated on the original form domain:
`⟪D u, D v⟫ = r * ⟪i u, i v⟫` for every test vector `v`.
It is not defined in terms of a chosen diagonal operator. The original inclusion
identifies this space with the eigenspace of the constructed energy resolvent at
`(r + 1)⁻¹`. The inverse is the actual solution map multiplied by `r + 1`.

Weak-to-smooth elliptic regularity is a separate geometric input. These results
do not assert that the weak eigenspaces already coincide with smooth spinors.
-/

noncomputable section

open RCLike InnerProductSpace Module.End
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The original weak energy eigen-equation, with real squared-operator rate. -/
def weakEnergyEigenspace (i : V →L[𝕜] H) (D : V →L[𝕜] F) (r : ℝ) : Submodule 𝕜 V where
  carrier := {u | ∀ v, inner 𝕜 (D u) (D v) = (r : 𝕜) * inner 𝕜 (i u) (i v)}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw v
    simp only [map_add, inner_add_left, hu v, hw v, mul_add]
  smul_mem' := by
    intro a u hu v
    simp only [map_smul, inner_smul_left, hu v]
    ring

@[simp]
theorem mem_weakEnergyEigenspace (i : V →L[𝕜] H) (D : V →L[𝕜] F) (r : ℝ) (u : V) :
    u ∈ weakEnergyEigenspace i D r ↔
      ∀ v, inner 𝕜 (D u) (D v) = (r : 𝕜) * inner 𝕜 (i u) (i v) := Iff.rfl

/-- Zero weak energy is the genuine kernel of the original differential. -/
theorem weakEnergyEigenspace_zero (i : V →L[𝕜] H) (D : V →L[𝕜] F) :
    weakEnergyEigenspace i D 0 = D.ker := by
  ext u
  constructor
  · intro hu
    have hself := hu u
    change D u = 0
    exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (by simpa using hself)
  · intro hu v
    change D u = 0 at hu
    simp [hu]

/-- Testing the weak equation against the vector gives the exact energy. -/
theorem norm_sq_differential_of_mem_weakEnergyEigenspace
    (i : V →L[𝕜] H) (D : V →L[𝕜] F) {r : ℝ} {u : V}
    (hu : u ∈ weakEnergyEigenspace i D r) : ‖D u‖ ^ 2 = r * ‖i u‖ ^ 2 := by
  have he := congrArg re (hu u)
  simpa only [inner_self_eq_norm_sq_to_K, ← ofReal_pow, ← ofReal_mul, ofReal_re] using he

/-- The supplied coercivity constant yields the first form-domain spectral estimate. -/
theorem weakEnergyEigenspace_norm_bound (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    {c : ℝ} (hc : ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} {u : V} (hu : u ∈ weakEnergyEigenspace i D r) :
    c * ‖u‖ ^ 2 ≤ (r + 1) * ‖i u‖ ^ 2 := by
  have he := norm_sq_differential_of_mem_weakEnergyEigenspace i D hu
  calc
    _ ≤ ‖i u‖ ^ 2 + ‖D u‖ ^ 2 := hc u
    _ = _ := by rw [he]; ring

/-- Negative rates have no nonzero weak eigenvectors for a coercive energy form. -/
theorem weakEnergyEigenspace_eq_bot_of_neg (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : r < 0) : weakEnergyEigenspace i D r = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨c, hc, hbound⟩ := h
  have he := norm_sq_differential_of_mem_weakEnergyEigenspace i D hu
  have hi : ‖i u‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    by_contra hn
    have hpos : 0 < ‖i u‖ ^ 2 := lt_of_not_ge hn
    have hneg := mul_neg_of_neg_of_pos hr hpos
    nlinarith [sq_nonneg ‖D u‖]
  have hb := hbound u
  rw [he, hi, mul_zero, zero_add] at hb
  have hsq : ‖u‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by simpa using hb)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

variable [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]

/-- A weak eigenvector has the expected solution under the original energy form. -/
theorem energySolution_of_mem_weakEnergyEigenspace
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : r + 1 ≠ 0) {u : V} (hu : u ∈ weakEnergyEigenspace i D r) :
    energySolution i D h (i u) = ((r + 1 : ℝ) : 𝕜)⁻¹ • u := by
  apply energySolution_unique
  intro v
  have hr' : ((r + 1 : ℝ) : 𝕜) ≠ 0 := ofReal_ne_zero.mpr hr
  simp only [map_smul, inner_smul_left, map_inv₀, conj_ofReal, hu v]
  calc
    _ = ((r + 1 : ℝ) : 𝕜)⁻¹ * (((r + 1 : ℝ) : 𝕜) * inner 𝕜 (i u) (i v)) := by
      push_cast
      ring
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hr', one_mul]

/-- A resolvent eigenvector's actual form-domain solution satisfies the weak
energy equation at the corresponding squared-operator rate. -/
theorem energySolution_mem_weakEnergyEigenspace
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : r + 1 ≠ 0) {f : H}
    (hf : energyResolvent i D h f = ((r + 1 : ℝ) : 𝕜)⁻¹ • f) :
    energySolution i D h f ∈ weakEnergyEigenspace i D r := by
  have hr' : ((r + 1 : ℝ) : 𝕜) ≠ 0 := ofReal_ne_zero.mpr hr
  have hfrep : f = ((r + 1 : ℝ) : 𝕜) • i (energySolution i D h f) := by
    symm
    rw [← energyResolvent_apply, hf, smul_smul, mul_inv_cancel₀ hr', one_smul]
  intro v
  have hright : inner 𝕜 f (i v) =
      ((r + 1 : ℝ) : 𝕜) * inner 𝕜 (i (energySolution i D h f)) (i v) := by
    conv_lhs => rw [hfrep]
    rw [inner_smul_left, conj_ofReal]
  have hs := energySolution_spec i D h f v
  rw [hright] at hs
  calc
    _ = (inner 𝕜 (i (energySolution i D h f)) (i v) +
        inner 𝕜 (D (energySolution i D h f)) (D v)) -
        inner 𝕜 (i (energySolution i D h f)) (i v) := by ring
    _ = _ := by rw [hs]; push_cast; ring

/-- The original form-domain inclusion identifies weak energy eigenspaces with
the nonzero eigenspaces of the constructed resolvent. -/
def weakEnergyEigenspaceEquiv (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) :
    weakEnergyEigenspace i D r ≃ₗ[𝕜]
      eigenspace (energyResolvent i D h).toLinearMap (((r + 1 : ℝ) : 𝕜)⁻¹) where
  toFun u := ⟨i u, by
    apply mem_eigenspace_iff.mpr
    change energyResolvent i D h (i u) = _
    rw [energyResolvent_apply, energySolution_of_mem_weakEnergyEigenspace i D h hr u.property,
      map_smul]⟩
  invFun f := ⟨((r + 1 : ℝ) : 𝕜) • energySolution i D h f,
    (weakEnergyEigenspace i D r).smul_mem _
      (energySolution_mem_weakEnergyEigenspace i D h hr
        (mem_eigenspace_iff.mp f.property))⟩
  left_inv u := by
    apply Subtype.ext
    change ((r + 1 : ℝ) : 𝕜) • energySolution i D h (i u) = (u : V)
    rw [energySolution_of_mem_weakEnergyEigenspace i D h hr u.property, smul_smul,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hr), one_smul]
  right_inv f := by
    apply Subtype.ext
    change i (((r + 1 : ℝ) : 𝕜) • energySolution i D h f) = (f : H)
    have he : energyResolvent i D h (f : H) = ((r + 1 : ℝ) : 𝕜)⁻¹ • (f : H) :=
      mem_eigenspace_iff.mp f.property
    rw [map_smul, ← energyResolvent_apply, he, smul_smul,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hr), one_smul]
  map_add' u v := by apply Subtype.ext; exact i.map_add u v
  map_smul' a u := by apply Subtype.ext; exact i.map_smul a u

@[simp]
theorem weakEnergyEigenspaceEquiv_apply (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) (u : weakEnergyEigenspace i D r) :
    (weakEnergyEigenspaceEquiv i D h r hr u : H) = i u := rfl

@[simp]
theorem weakEnergyEigenspaceEquiv_symm_apply (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0)
    (f : eigenspace (energyResolvent i D h).toLinearMap (((r + 1 : ℝ) : 𝕜)⁻¹)) :
    ((weakEnergyEigenspaceEquiv i D h r hr).symm f : V) =
      ((r + 1 : ℝ) : 𝕜) • energySolution i D h f := rfl

/-- Compactness gives finite-dimensional weak eigenspaces at every real rate,
including zero. Negative-rate spaces are trivial by the energy identity. -/
theorem weakEnergyEigenspace_finiteDimensional
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) (r : ℝ) :
    FiniteDimensional 𝕜 (weakEnergyEigenspace i D r) := by
  by_cases hr : r < 0
  · rw [weakEnergyEigenspace_eq_bot_of_neg i D h hr]
    infer_instance
  · have hr' : r + 1 ≠ 0 := by linarith
    have := energyResolvent_finiteDimensional_eigenspace i D h hi
      (((r + 1 : ℝ) : 𝕜)⁻¹) (inv_ne_zero (ofReal_ne_zero.mpr hr'))
    exact FiniteDimensional.of_injective (weakEnergyEigenspaceEquiv i D h r hr').toLinearMap
      (weakEnergyEigenspaceEquiv i D h r hr').injective

/-- The genuine differential kernel is finite-dimensional under compact
inclusion and the coercive estimate, without a pre-assumed Fredholm theorem. -/
theorem finiteDimensional_ker_of_compact_energy
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) : FiniteDimensional 𝕜 D.ker := by
  rw [← weakEnergyEigenspace_zero i D]
  exact weakEnergyEigenspace_finiteDimensional i D h hi 0

end ContinuousLinearMap
