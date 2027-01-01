import IndexTheory.DeRham.StandardSimplex
import IndexTheory.DeRham.SmoothSingularCochains
import IndexTheory.Tensor.ModelForms
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # Pulling manifold forms back to model forms along smooth simplices

For a smooth map `σ : ℝ^m → M` (a smooth singular simplex is its restriction to the standard
simplex), `pullbackModel α σ` is the pullback of the `k`-form `α` on `M` as a model form on
`ℝ^m`, i.e. a function `ℝ^m → (ℝ^m [⋀^Fin k]→L[ℝ] ℝ)`. We show it is smooth, commutes with
the exterior derivative (manifold `exteriorDerivative` upstairs, Mathlib's `extDeriv`
downstairs), is compatible with composition, and with the face maps of the standard simplex.

The proof goes through the library pullback `DifferentialForm.pullback` along `σ`, viewed as a
smooth map from the boundaryless model manifold `ℝ^m`, and the identification of forms on a
model vector space with their smooth coefficient functions (`IndexTheory.Tensor.ModelForms`).
Smoothness of the face maps, `contDiff_faceMap`, comes from
`IndexTheory.DeRham.SmoothSingularCochains`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section ModelSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- A smooth form on a model vector space has a smooth coefficient function. -/
theorem contDiff_modelSpaceForm (α : DifferentialForm 𝓘(ℝ, F) F k) :
    ContDiff ℝ (E := F) (F := F [⋀^Fin k]→L[ℝ] ℝ) ∞ (fun x => α x) := by
  refine contMDiff_iff_contDiff.mp fun x => ?_
  have h := (contMDiffAt_section (F := F [⋀^Fin k]→L[ℝ] ℝ)
    (E := Bundle.continuousAlternatingMap ℝ (Fin k) F (TangentSpace 𝓘(ℝ, F)) ℝ
      (Bundle.Trivial F ℝ)) x).mp (α.contMDiff_toFun x)
  have hy : ∀ y : F, (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F (TangentSpace 𝓘(ℝ, F)) ℝ
        (Bundle.Trivial F ℝ)) x ⟨y, α y⟩).2 = α y := by
    intro y
    have h' := continuousAlternatingMap_trivializationAt_apply
      (IM := 𝓘(ℝ, F)) (M := F) (m := k) (x₀ := x) (x := y) (L := α y)
    exact h'.trans (by rw [TangentBundle.symmL_model_space]; ext v; rfl)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hy y).symm)

/-- On a model vector space the manifold exterior derivative is the model one. -/
theorem exteriorDerivative_modelSpace_apply (α : DifferentialForm 𝓘(ℝ, F) F k) (x : F) :
    exteriorDerivative α x = extDeriv (fun y => (α y : F [⋀^Fin k]→L[ℝ] ℝ)) x :=
  exteriorDerivative_ofContDiff_apply (fun y => (α y : F [⋀^Fin k]→L[ℝ] ℝ))
    (contDiff_modelSpaceForm α) x

end ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m m' k : ℕ}

/-- Pullback of a `k`-form along a map from `ℝ^m`, as a model form. -/
def pullbackModel (α : DifferentialForm I M k) (σ : (Fin m → ℝ) → M) :
    (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  fun x => (α (σ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ x)

theorem pullbackModel_eq_pullback (α : DifferentialForm I M k) {σ : (Fin m → ℝ) → M}
    (hσ : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ σ) :
    pullbackModel α σ = fun x => (pullback σ hσ α x : (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :=
  rfl

theorem contDiff_pullbackModel (α : DifferentialForm I M k) {σ : (Fin m → ℝ) → M}
    (hσ : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ σ) : ContDiff ℝ ∞ (pullbackModel α σ) := by
  rw [pullbackModel_eq_pullback α hσ]
  exact contDiff_modelSpaceForm (pullback σ hσ α)

theorem extDeriv_pullbackModel [BoundarylessManifold I M] (α : DifferentialForm I M k)
    {σ : (Fin m → ℝ) → M} (hσ : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ σ) :
    extDeriv (pullbackModel α σ) = pullbackModel (exteriorDerivative α) σ := by
  funext x
  rw [pullbackModel_eq_pullback α hσ, pullbackModel_eq_pullback (exteriorDerivative α) hσ,
    ← exteriorDerivative_modelSpace_apply, exteriorDerivative_pullback σ hσ α]

theorem pullbackModel_comp (α : DifferentialForm I M k) {σ : (Fin m → ℝ) → M}
    (hσ : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ σ) {τ : (Fin m' → ℝ) → (Fin m → ℝ)}
    (hτ : ContDiff ℝ ∞ τ) (y : Fin m' → ℝ) :
    pullbackModel α (σ ∘ τ) y =
      (pullbackModel α σ (τ y)).compContinuousLinearMap (fderiv ℝ τ y) := by
  have hτ' : MDifferentiableAt 𝓘(ℝ, Fin m' → ℝ) 𝓘(ℝ, Fin m → ℝ) τ y :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((hτ.differentiable (by simp)).differentiableAt)
  have hσ' : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I σ (τ y) :=
    (hσ (τ y)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp y hσ' hτ'
  rw [mfderiv_eq_fderiv] at hd
  change (α (σ (τ y))).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m' → ℝ) I (σ ∘ τ) y) = _
  rw [hd]
  ext v
  rfl

private theorem contDiff_insertNth {k : ℕ} (j : Fin (k + 1)) {a : (Fin k → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun y : Fin k → ℝ => (Fin.insertNth j (a y) y : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi' fun c => ?_
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove j c
  · simpa only [Fin.insertNth_apply_same] using ha
  · simpa only [Fin.insertNth_apply_succAbove] using contDiff_apply ℝ ℝ l

theorem contDiff_slantCoord {k : ℕ} (j : Fin (k + 1)) : ContDiff ℝ ∞ (slantCoord j) :=
  contDiff_insertNth j (contDiff_const.sub (ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l))

theorem contDiff_zeroCoord {k : ℕ} (j : Fin (k + 1)) : ContDiff ℝ ∞ (zeroCoord j) :=
  contDiff_insertNth j contDiff_const

omit [IsManifold I ∞ M] in
theorem contMDiff_comp_faceMap {k : ℕ} {σ : (Fin (k + 1) → ℝ) → M}
    (hσ : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ σ) (i : Fin (k + 2)) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ (σ ∘ faceMap i) :=
  hσ.comp (contMDiff_iff_contDiff.mpr (contDiff_faceMap i))

theorem pullbackModel_add (α β : DifferentialForm I M k) (σ : (Fin m → ℝ) → M) :
    pullbackModel (α + β) σ = pullbackModel α σ + pullbackModel β σ := by
  funext x
  ext v
  rfl

theorem pullbackModel_smul (c : ℝ) (α : DifferentialForm I M k) (σ : (Fin m → ℝ) → M) :
    pullbackModel (c • α) σ = c • pullbackModel α σ := by
  funext x
  ext v
  rfl

theorem facePullback_pullbackModel (α : DifferentialForm I M k)
    {σ : (Fin (k + 1) → ℝ) → M} (hσ : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ σ)
    (i : Fin (k + 2)) :
    facePullback i (pullbackModel α σ) = pullbackModel α (σ ∘ faceMap i) := by
  funext y
  exact (pullbackModel_comp α hσ (contDiff_faceMap i) y).symm

end IndexTheory.DeRham
