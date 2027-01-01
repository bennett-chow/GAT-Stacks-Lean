import IndexTheory.SpinCIndex.WeakEnergyEigenspace

/-!
# Comparing the original smooth operator with the weak energy realization

`SmoothEnergyCore` records faithful smooth L² embeddings, a dense smooth core
in the form domain, agreement of the same differential on that core, and formal
pairing with the opposite smooth differential. The core lift is only a linear
map: the H¹ norm need not be bounded by the L² norm on smooth sections.

These compatibility conditions prove that a smooth composite eigenvector is
exactly a weak energy eigenvector in the core. Weak eigenvector *smooth
representability* then gives an actual equivalence of the full eigenspaces.
That regularity input is explicit and is not replaced by an assumed spectral
equivalence, heat trace or index formula.
-/

noncomputable section

open RCLike InnerProductSpace Module.End ContinuousLinearMap
open scoped InnerProductSpace

namespace IndexTheory.SpinCIndex

variable {𝕜 E E' V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A faithful dense smooth core for the original energy differential.
The fields are geometric/analytic input contracts, not index conclusions. -/
structure SmoothEnergyCore (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (f : E →ₗ[𝕜] E') (g : E' →ₗ[𝕜] E) where
  /-- The lift of original smooth sections into the form domain. -/
  lift : E →ₗ[𝕜] V
  /-- The faithful source L² embedding, preserving the actual inner product. -/
  sourceEmbedding : E →ₗᵢ[𝕜] H
  /-- The faithful target L² embedding. -/
  targetEmbedding : E' →ₗᵢ[𝕜] F
  /-- The form-domain inclusion agrees with the same source embedding. -/
  inclusion_eq : ∀ x, i (lift x) = sourceEmbedding x
  /-- The bounded form-domain differential agrees with the original smooth map. -/
  differential_eq : ∀ x, D (lift x) = targetEmbedding (f x)
  /-- Smooth sections are dense in the form-domain topology. -/
  denseRange : DenseRange lift
  /-- Green pairing on the original smooth carriers with their L² products. -/
  formal_pairing : ∀ x y, inner 𝕜 (f x) y = inner 𝕜 x (g y)

namespace SmoothEnergyCore

variable {i : V →L[𝕜] H} {D : V →L[𝕜] F} {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}
  (C : SmoothEnergyCore i D f g)

/-- Faithfulness follows from agreement with the original isometric embedding. -/
theorem lift_injective : Function.Injective C.lift := by
  intro x y hxy
  apply C.sourceEmbedding.injective
  rw [← C.inclusion_eq, ← C.inclusion_eq, hxy]

include C in
/-- Formal pairing identifies the composite quadratic form on the smooth core. -/
theorem inner_comp_eq (x y : E) :
    inner 𝕜 (g (f x)) y = inner 𝕜 (f x) (f y) := by
  have h := congrArg (starRingEnd 𝕜) (C.formal_pairing y (f x))
  simpa only [inner_conj_symm] using h.symm

/-- On the original smooth core, the weak and composite eigen-equations agree.
Density extends the equation to every test vector in the form domain. -/
theorem lift_mem_weakEnergyEigenspace_iff (r : ℝ) (x : E) :
    C.lift x ∈ weakEnergyEigenspace i D r ↔
      x ∈ eigenspace (g.comp f) (r : 𝕜) := by
  constructor
  · intro hx
    apply mem_eigenspace_iff.mpr
    apply ext_inner_right 𝕜
    intro y
    have hp := hx (C.lift y)
    rw [C.differential_eq, C.differential_eq, C.inclusion_eq, C.inclusion_eq,
      C.targetEmbedding.inner_map_map, C.sourceEmbedding.inner_map_map] at hp
    change inner 𝕜 (g (f x)) y = inner 𝕜 ((r : 𝕜) • x) y
    rw [C.inner_comp_eq, inner_smul_left, conj_ofReal]
    exact hp
  · intro hx
    have he : g (f x) = (r : 𝕜) • x := mem_eigenspace_iff.mp hx
    have hcore : (fun v : V => inner 𝕜 (D (C.lift x)) (D v)) ∘ C.lift =
        (fun v : V => (r : 𝕜) * inner 𝕜 (i (C.lift x)) (i v)) ∘ C.lift := by
      funext y
      simp only [Function.comp_apply, C.differential_eq, C.inclusion_eq,
        C.targetEmbedding.inner_map_map, C.sourceEmbedding.inner_map_map]
      rw [← C.inner_comp_eq, he, inner_smul_left, conj_ofReal]
    have hall := C.denseRange.equalizer
      (continuous_const.inner D.continuous)
      (continuous_const.mul (continuous_const.inner i.continuous)) hcore
    exact fun v => congrFun hall v

/-- The actual core lift restricted to the original smooth composite eigenspace. -/
def toWeakEigenspace (r : ℝ) :
    eigenspace (g.comp f) (r : 𝕜) →ₗ[𝕜] weakEnergyEigenspace i D r where
  toFun x := ⟨C.lift x, (C.lift_mem_weakEnergyEigenspace_iff r x).mpr x.property⟩
  map_add' x y := by apply Subtype.ext; exact C.lift.map_add x y
  map_smul' a x := by apply Subtype.ext; exact C.lift.map_smul a x

@[simp]
theorem toWeakEigenspace_apply (r : ℝ) (x : eigenspace (g.comp f) (r : 𝕜)) :
    (C.toWeakEigenspace r x : V) = C.lift x := rfl

theorem toWeakEigenspace_injective (r : ℝ) : Function.Injective (C.toWeakEigenspace r) := by
  intro x y hxy
  apply Subtype.ext
  exact C.lift_injective (congrArg (fun u : weakEnergyEigenspace i D r => (u : V)) hxy)

/-- Smooth representability of weak eigenvectors suffices for surjectivity;
the composite eigen-equation is proved from Green pairing, not assumed. -/
theorem toWeakEigenspace_surjective (r : ℝ)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V)) :
    Function.Surjective (C.toWeakEigenspace r) := by
  intro u
  obtain ⟨x, hx⟩ := hreg u
  have hxmem : x ∈ eigenspace (g.comp f) (r : 𝕜) :=
    (C.lift_mem_weakEnergyEigenspace_iff r x).mp (hx.symm ▸ u.property)
  exact ⟨⟨x, hxmem⟩, Subtype.ext hx⟩

/-- The smooth and weak eigenspaces of the same differential are equivalent
when weak eigenvectors have smooth representatives in the original core. -/
def eigenspaceEquiv (r : ℝ)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V)) :
    eigenspace (g.comp f) (r : 𝕜) ≃ₗ[𝕜] weakEnergyEigenspace i D r :=
  LinearEquiv.ofBijective (C.toWeakEigenspace r)
    ⟨C.toWeakEigenspace_injective r, C.toWeakEigenspace_surjective r hreg⟩

@[simp]
theorem eigenspaceEquiv_apply (r : ℝ)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V))
    (x : eigenspace (g.comp f) (r : 𝕜)) :
    (C.eigenspaceEquiv r hreg x : V) = C.lift x := rfl

variable [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]

/-- The original smooth eigenspace maps to the constructed L² resolvent
eigenspace by the same faithful L² embedding. -/
def resolventEigenspaceEquiv
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V)) :
    eigenspace (g.comp f) (r : 𝕜) ≃ₗ[𝕜]
      eigenspace (energyResolvent i D h).toLinearMap (((r + 1 : ℝ) : 𝕜)⁻¹) :=
  (C.eigenspaceEquiv r hreg).trans (weakEnergyEigenspaceEquiv i D h r hr)

@[simp]
theorem resolventEigenspaceEquiv_apply
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V))
    (x : eigenspace (g.comp f) (r : 𝕜)) :
    (C.resolventEigenspaceEquiv h r hr hreg x : H) = C.sourceEmbedding x := by
  change i (C.lift x) = _
  exact C.inclusion_eq x

include C in
/-- Compact energy controls smooth spectral multiplicity before any weak
regularity theorem: the original core injects into the finite weak eigenspace. -/
theorem finiteDimensional_eigenspace
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) (r : ℝ) :
    FiniteDimensional 𝕜 (eigenspace (g.comp f) (r : 𝕜)) := by
  have := weakEnergyEigenspace_finiteDimensional i D h hi r
  exact FiniteDimensional.of_injective (C.toWeakEigenspace r) (C.toWeakEigenspace_injective r)

end SmoothEnergyCore
end IndexTheory.SpinCIndex
