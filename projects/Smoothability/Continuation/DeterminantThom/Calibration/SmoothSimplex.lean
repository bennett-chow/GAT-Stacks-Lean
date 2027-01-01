import Continuation.DeterminantThom.Calibration.StandardSimplex

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

private theorem contDiff_insertNth {k : ℕ} {n : WithTop ℕ∞} (j : Fin (k + 1))
    {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : Fin k → ℝ => (Fin.insertNth j (g y) y : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun m => ?_
  rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨m, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact hg
  · simp only [Fin.insertNth_apply_succAbove]
    exact contDiff_apply ℝ (fun _ : Fin k => ℝ) m

private theorem contDiff_one_sub_sum {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Fin k → ℝ => 1 - ∑ m, y m) :=
  contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ (fun _ : Fin k => ℝ) m)

/-- The face maps are smooth (they are affine). -/
theorem contDiff_faceMap {k : ℕ} {n : WithTop ℕ∞} (i : Fin (k + 2)) :
    ContDiff ℝ n (faceMap i : (Fin k → ℝ) → (Fin (k + 1) → ℝ)) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [faceMap_zero]
    exact contDiff_insertNth 0 contDiff_one_sub_sum
  · rw [faceMap_succ]
    exact contDiff_insertNth j contDiff_const

/-! ### The face maps preserve the standard simplex -/

theorem zero_mem_stdSimplexAff (k : ℕ) : (0 : Fin k → ℝ) ∈ stdSimplexAff k :=
  ⟨fun _ => le_rfl, by simp⟩

theorem faceMap_mem_stdSimplexAff {k : ℕ} (i : Fin (k + 2)) {y : Fin k → ℝ}
    (hy : y ∈ stdSimplexAff k) : faceMap i y ∈ stdSimplexAff (k + 1) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [faceMap_zero]
    exact slantCoord_mem_stdSimplexAff 0 hy
  · rw [faceMap_succ]
    exact zeroCoord_mem_stdSimplexAff j hy

theorem mapsTo_faceMap {k : ℕ} (i : Fin (k + 2)) :
    Set.MapsTo (faceMap i) (stdSimplexAff k) (stdSimplexAff (k + 1)) :=
  fun _ hy => faceMap_mem_stdSimplexAff i hy


section Cochains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A map `σ : Δ^k → M` on the standard simplex is smooth if it extends to a map
`σ' : ℝ^k → M` that is smooth on an open neighbourhood `W` of `Δ^k` (Lee's definition). -/
def IsSmoothSimplex {k : ℕ} (σ : stdSimplexAff k → M) : Prop :=
  ∃ σ' : (Fin k → ℝ) → M, ∃ W : Set (Fin k → ℝ), IsOpen W ∧ stdSimplexAff k ⊆ W ∧
    ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ σ' W ∧ ∀ x : stdSimplexAff k, σ' x = σ x

variable (I M) in
/-- A smooth singular `k`-simplex: a map from the standard affine simplex `stdSimplexAff k`
to `M` that extends smoothly to an open neighbourhood of the simplex. -/
abbrev SmoothSimplex (k : ℕ) :=
  {σ : stdSimplexAff k → M // IsSmoothSimplex I σ}

namespace SmoothSimplex

variable {k m : ℕ}

/-- Two smooth simplices are equal when they agree on the standard simplex. -/
theorem ext {σ τ : SmoothSimplex I M k} (h : ∀ x, σ.1 x = τ.1 x) : σ = τ :=
  Subtype.ext (funext h)

/-- A chosen smooth extension of a smooth simplex to an open neighbourhood of `Δ^k`. -/
def extension (σ : SmoothSimplex I M k) : (Fin k → ℝ) → M :=
  σ.2.choose

/-- The open neighbourhood of `Δ^k` on which the chosen extension is smooth. -/
def extensionDomain (σ : SmoothSimplex I M k) : Set (Fin k → ℝ) :=
  σ.2.choose_spec.choose

theorem isOpen_extensionDomain (σ : SmoothSimplex I M k) : IsOpen σ.extensionDomain :=
  σ.2.choose_spec.choose_spec.1

theorem stdSimplexAff_subset_extensionDomain (σ : SmoothSimplex I M k) :
    stdSimplexAff k ⊆ σ.extensionDomain :=
  σ.2.choose_spec.choose_spec.2.1

theorem contMDiffOn_extension (σ : SmoothSimplex I M k) :
    ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ σ.extension σ.extensionDomain :=
  σ.2.choose_spec.choose_spec.2.2.1

theorem extension_apply (σ : SmoothSimplex I M k) (x : stdSimplexAff k) :
    σ.extension x = σ.1 x :=
  σ.2.choose_spec.choose_spec.2.2.2 x

/-- The smooth simplex given by restricting to `Δ^k` a map that is smooth on an open
neighbourhood of `Δ^k`. -/
def ofContMDiffOn (σ : (Fin k → ℝ) → M) {W : Set (Fin k → ℝ)} (hW : IsOpen W)
    (hΔ : stdSimplexAff k ⊆ W) (hσ : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ σ W) :
    SmoothSimplex I M k :=
  ⟨fun x => σ x, σ, W, hW, hΔ, hσ, fun _ => rfl⟩

theorem ofContMDiffOn_apply (σ : (Fin k → ℝ) → M) {W : Set (Fin k → ℝ)} (hW : IsOpen W)
    (hΔ : stdSimplexAff k ⊆ W) (hσ : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ σ W)
    (x : stdSimplexAff k) : (ofContMDiffOn σ hW hΔ hσ).1 x = σ x :=
  rfl

/-- The smooth simplex given by restricting a globally smooth map `ℝ^k → M` to `Δ^k`. -/
def ofContMDiff (σ : (Fin k → ℝ) → M) (hσ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ σ) :
    SmoothSimplex I M k :=
  ofContMDiffOn σ isOpen_univ (Set.subset_univ _) hσ.contMDiffOn

theorem ofContMDiff_apply (σ : (Fin k → ℝ) → M) (hσ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ σ)
    (x : stdSimplexAff k) : (ofContMDiff σ hσ).1 x = σ x :=
  rfl

/-- Precomposition of a smooth simplex with a smooth map `A : ℝ^m → ℝ^k` sending `Δ^m`
into `Δ^k` (for instance an affine map preserving the simplex). -/
def comp (σ : SmoothSimplex I M k) (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) : SmoothSimplex I M m :=
  ⟨fun x => σ.1 ⟨A x, hAΔ x.2⟩, σ.extension ∘ A, A ⁻¹' σ.extensionDomain,
    σ.isOpen_extensionDomain.preimage hA.continuous,
    fun _ hx => σ.stdSimplexAff_subset_extensionDomain (hAΔ hx),
    σ.contMDiffOn_extension.comp hA.contMDiff.contMDiffOn (fun _ hx => hx),
    fun x => σ.extension_apply ⟨A x, hAΔ x.2⟩⟩

theorem comp_apply (σ : SmoothSimplex I M k) (A : (Fin m → ℝ) → (Fin k → ℝ))
    (hA : ContDiff ℝ ∞ A) (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k))
    (x : stdSimplexAff m) : (σ.comp A hA hAΔ).1 x = σ.1 ⟨A x, hAΔ x.2⟩ :=
  rfl


/-- The `i`-th face of a smooth singular simplex, `σ ∘ faceMap i`. -/
def face (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) : SmoothSimplex I M k :=
  σ.comp (faceMap i) (contDiff_faceMap i) (mapsTo_faceMap i)

theorem face_apply (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) (x : stdSimplexAff k) :
    (σ.face i).1 x = σ.1 ⟨faceMap i x, faceMap_mem_stdSimplexAff i x.2⟩ :=
  rfl

end SmoothSimplex
end Cochains
end IndexTheory.DeRham
