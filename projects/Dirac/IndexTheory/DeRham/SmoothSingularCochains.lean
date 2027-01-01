import IndexTheory.DeRham.StandardSimplex
import IndexTheory.DeRham.SimplexFubini
import IndexTheory.Topology.DeRhamClass
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-! # Smooth singular cochains and the de Rham map on cohomology

* the cosimplicial identities of the affine face maps `faceMap`;
* smooth singular simplices `SmoothSimplex I M k` in the sense of Lee: maps `Δ^k → M` on the
  standard simplex that extend smoothly to an open neighbourhood of `Δ^k`; precomposition with
  smooth maps preserving the simplex (`SmoothSimplex.comp`), faces, pushforward along smooth
  maps and restriction to open submanifolds;
* smooth singular cochains, the coboundary `smoothCoboundary`, and `δ ∘ δ = 0`;
* the smooth singular cochain complex and its cohomology `smoothSingularCohomology`;
* the map `deRhamCohomology k →ₗ[ℝ] smoothSingularCohomology I M k` induced by a family of
  linear maps from forms to cochains commuting with the differentials.
-/

noncomputable section
open Manifold DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### The face identities -/

/-- The simplicial identity for `succAbove`: for `i ≤ j`,
`δ_{j+1} ∘ δ_i = δ_i ∘ δ_j` on indices. -/
theorem succAbove_succ_succAbove {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (m : Fin n) :
    j.succ.succAbove (i.succAbove m) = i.castSucc.succAbove (j.succAbove m) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases m with ⟨m, hm⟩
  apply Fin.ext
  dsimp [Fin.succAbove]
  split_ifs <;> · simp at * <;> omega

/-- Inserting two entries commutes in the cosimplicial way. -/
theorem insertNth_succ_insertNth {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (h : i ≤ j)
    (a b : α) (p : Fin n → α) :
    (Fin.insertNth j.succ b (Fin.insertNth i a p : Fin (n + 1) → α) : Fin (n + 2) → α) =
      Fin.insertNth i.castSucc a (Fin.insertNth j b p : Fin (n + 1) → α) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove j.succ m with rfl | ⟨m, rfl⟩
  · rw [Fin.insertNth_apply_same, ← Fin.succAbove_castSucc_of_le _ _ h,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same, Fin.succAbove_succ_of_le _ _ h, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove, succAbove_succ_succAbove h,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Barycentric coordinates of a point of `ℝ^k`: prepend `1 - ∑ yᵢ`. -/
private def bary {k : ℕ} (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ m, y m) y

private theorem bary_injective {k : ℕ} : Function.Injective (bary (k := k)) := by
  intro a b h
  simpa [bary] using congrArg Fin.tail h

/-- In barycentric coordinates the `i`-th face map inserts a zero at position `i`. -/
private theorem bary_faceMap {k : ℕ} (i : Fin (k + 2)) (y : Fin k → ℝ) :
    bary (faceMap i y) = Fin.insertNth i 0 (bary y) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [faceMap_zero, slantCoord, Fin.insertNth_zero', Fin.insertNth_zero']
    unfold bary
    rw [Fin.sum_cons, sub_add_cancel, sub_self]
  · rw [faceMap_succ, zeroCoord]
    unfold bary
    rw [Fin.insertNth_succ_cons, Fin.sum_insertNth, zero_add]

/-- The cosimplicial identity of the affine face maps: for `i ≤ j`,
`faceMap (j + 1) ∘ faceMap i = faceMap i ∘ faceMap j` as maps `ℝ^k → ℝ^{k+2}`. -/
theorem faceMap_succ_comp_faceMap {k : ℕ} {i j : Fin (k + 2)} (h : i ≤ j) :
    (faceMap (k := k + 1) j.succ ∘ faceMap i : (Fin k → ℝ) → (Fin (k + 2) → ℝ)) =
      faceMap (k := k + 1) i.castSucc ∘ faceMap j := by
  funext y
  apply bary_injective
  rw [Function.comp_apply, Function.comp_apply, bary_faceMap, bary_faceMap, bary_faceMap,
    bary_faceMap, insertNth_succ_insertNth h]

private theorem contDiff_insertNth {k : ℕ} {n : WithTop ℕ∞} (j : Fin (k + 1))
    {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : Fin k → ℝ => (Fin.insertNth j (g y) y : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun m => ?_
  rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨m, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact hg
  · simp only [Fin.insertNth_apply_succAbove]
    exact contDiff_apply ℝ ℝ m

private theorem contDiff_one_sub_sum {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Fin k → ℝ => 1 - ∑ m, y m) :=
  contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ ℝ m)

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

/-! ### Smooth singular simplices (in the sense of Lee) and cochains -/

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

/-- Precomposition only depends on the values of `A` on `Δ^m`. -/
theorem comp_congr (σ : SmoothSimplex I M k) {A B : (Fin m → ℝ) → (Fin k → ℝ)}
    (hA : ContDiff ℝ ∞ A) (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k))
    (hB : ContDiff ℝ ∞ B) (hBΔ : Set.MapsTo B (stdSimplexAff m) (stdSimplexAff k))
    (h : ∀ x ∈ stdSimplexAff m, A x = B x) : σ.comp A hA hAΔ = σ.comp B hB hBΔ :=
  ext fun x => congrArg σ.1 (Subtype.ext (h x x.2))

theorem comp_comp {l : ℕ} (σ : SmoothSimplex I M k) (A : (Fin m → ℝ) → (Fin k → ℝ))
    (hA : ContDiff ℝ ∞ A) (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k))
    (B : (Fin l → ℝ) → (Fin m → ℝ)) (hB : ContDiff ℝ ∞ B)
    (hBΔ : Set.MapsTo B (stdSimplexAff l) (stdSimplexAff m)) :
    (σ.comp A hA hAΔ).comp B hB hBΔ = σ.comp (A ∘ B) (hA.comp hB) (hAΔ.comp hBΔ) :=
  rfl

theorem comp_id (σ : SmoothSimplex I M k) :
    σ.comp id contDiff_id (Set.mapsTo_id _) = σ :=
  rfl

theorem ofContMDiff_comp (σ : (Fin k → ℝ) → M) (hσ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ σ)
    (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) :
    (ofContMDiff σ hσ).comp A hA hAΔ = ofContMDiff (σ ∘ A) (hσ.comp hA.contMDiff) :=
  rfl

/-- Precomposition with an affine map sending `Δ^m` into `Δ^k`. -/
def compAffine (σ : SmoothSimplex I M k) (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) : SmoothSimplex I M m :=
  σ.comp A (ContinuousAffineMap.contDiff ⟨A, A.continuous_of_finiteDimensional⟩) hAΔ

theorem compAffine_apply (σ : SmoothSimplex I M k) (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) (x : stdSimplexAff m) :
    (σ.compAffine A hAΔ).1 x = σ.1 ⟨A x, hAΔ x.2⟩ :=
  rfl

/-- The `i`-th face of a smooth singular simplex, `σ ∘ faceMap i`. -/
def face (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) : SmoothSimplex I M k :=
  σ.comp (faceMap i) (contDiff_faceMap i) (mapsTo_faceMap i)

theorem face_apply (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) (x : stdSimplexAff k) :
    (σ.face i).1 x = σ.1 ⟨faceMap i x, faceMap_mem_stdSimplexAff i x.2⟩ :=
  rfl

theorem face_val (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) :
    (σ.face i).1 = fun x : stdSimplexAff k => σ.1 ⟨faceMap i x, faceMap_mem_stdSimplexAff i x.2⟩ :=
  rfl

theorem ofContMDiff_face (σ : (Fin (k + 1) → ℝ) → M)
    (hσ : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ σ) (i : Fin (k + 2)) :
    (ofContMDiff σ hσ).face i =
      ofContMDiff (σ ∘ faceMap i) (hσ.comp (contDiff_faceMap i).contMDiff) :=
  rfl

/-- The face identity for smooth singular simplices: for `i ≤ j`,
`(σ.face (j + 1)).face i = (σ.face i).face j`. -/
theorem face_face (σ : SmoothSimplex I M (k + 2)) {i j : Fin (k + 2)}
    (h : i ≤ j) : (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  ext fun x => congrArg σ.1 (Subtype.ext (congrFun (faceMap_succ_comp_faceMap h) x.1))

section Pushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The pushforward `f ∘ σ` of a smooth simplex along a smooth map `f : M → N`. -/
def pushforward (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f) :
    SmoothSimplex J N k :=
  ⟨f ∘ σ.1, f ∘ σ.extension, σ.extensionDomain, σ.isOpen_extensionDomain,
    σ.stdSimplexAff_subset_extensionDomain, hf.comp_contMDiffOn σ.contMDiffOn_extension,
    fun x => congrArg f (σ.extension_apply x)⟩

theorem pushforward_apply (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : stdSimplexAff k) : (σ.pushforward f hf).1 x = f (σ.1 x) :=
  rfl

theorem pushforward_comp (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f)
    (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) :
    (σ.comp A hA hAΔ).pushforward f hf = (σ.pushforward f hf).comp A hA hAΔ :=
  rfl

theorem pushforward_face (σ : SmoothSimplex I M (k + 1)) (f : M → N) (hf : ContMDiff I J ∞ f)
    (i : Fin (k + 2)) : (σ.face i).pushforward f hf = (σ.pushforward f hf).face i :=
  rfl

theorem pushforward_id (σ : SmoothSimplex I M k) :
    σ.pushforward id contMDiff_id = σ :=
  rfl

end Pushforward

section Restrict

/-- A smooth simplex whose image lies in an open subset `U` is a smooth simplex of the open
submanifold `U`. -/
def restrict (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M) (hU : ∀ x, σ.1 x ∈ U) :
    SmoothSimplex I U k := by
  classical
  let p : U := ⟨σ.1 ⟨0, zero_mem_stdSimplexAff k⟩, hU _⟩
  let σ' : (Fin k → ℝ) → U := fun y => if h : σ.extension y ∈ U then ⟨σ.extension y, h⟩ else p
  let W := σ.extensionDomain ∩ σ.extension ⁻¹' U
  have hval : ∀ y ∈ W, ((σ' y : U) : M) = σ.extension y := fun y hy => by
    change ((if h : σ.extension y ∈ U then (⟨σ.extension y, h⟩ : U) else p : U) : M) =
      σ.extension y
    split_ifs with h
    · rfl
    · exact absurd hy.2 h
  refine ⟨fun x => ⟨σ.1 x, hU x⟩, σ', W,
    σ.contMDiffOn_extension.continuousOn.isOpen_inter_preimage σ.isOpen_extensionDomain U.isOpen,
    fun x hx => ⟨σ.stdSimplexAff_subset_extensionDomain hx, ?_⟩, fun y hy => ?_, fun x => ?_⟩
  · change σ.extension (⟨x, hx⟩ : stdSimplexAff k) ∈ U
    rw [σ.extension_apply]
    exact hU _
  · rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact ((σ.contMDiffOn_extension y hy.1).mono Set.inter_subset_left).congr
      (fun z hz => hval z hz) (hval y hy)
  · apply Subtype.ext
    rw [hval x ⟨σ.stdSimplexAff_subset_extensionDomain x.2, by
      change σ.extension x ∈ U
      rw [σ.extension_apply]
      exact hU x⟩]
    exact σ.extension_apply x

theorem restrict_apply (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (x : stdSimplexAff k) : ((σ.restrict U hU).1 x : M) = σ.1 x :=
  rfl

theorem restrict_comp (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) :
    (σ.comp A hA hAΔ).restrict U (fun _ => hU _) = (σ.restrict U hU).comp A hA hAΔ :=
  rfl

theorem restrict_face (σ : SmoothSimplex I M (k + 1)) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (i : Fin (k + 2)) :
    (σ.face i).restrict U (fun _ => hU _) = (σ.restrict U hU).face i :=
  rfl

end Restrict

end SmoothSimplex

variable (I M) in
/-- Smooth singular real `k`-cochains: real functions on smooth singular `k`-simplices. -/
abbrev SmoothCochain (k : ℕ) :=
  SmoothSimplex I M k → ℝ

/-- The coboundary of smooth singular cochains,
`(δ f) σ = ∑ i, (-1)^i f (σ.face i)`. -/
def smoothCoboundary (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothCochain I M (k + 1) where
  toFun f σ := ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (σ.face i)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem smoothCoboundary_apply (k : ℕ) (f : SmoothCochain I M k)
    (σ : SmoothSimplex I M (k + 1)) :
    smoothCoboundary k f σ = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (σ.face i) :=
  rfl

/-- The alternating double sum over faces of faces vanishes, given the face identity. -/
private theorem alternating_double_sum {k : ℕ} (F : Fin (k + 3) → Fin (k + 2) → ℝ)
    (hF : ∀ i j : Fin (k + 2), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) * ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b
      = 0 := by
  let t : Fin (k + 3) × Fin (k + 2) → ℝ :=
    fun p => (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * F p.1 p.2)
  have hsum : ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b = ∑ p, t p := by
    rw [Fintype.sum_prod_type]
    simp only [t, Finset.mul_sum]
  rw [hsum]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p => (p.1 : ℕ) ≤ p.2
  have memS : ∀ p, p ∈ S ↔ (p.1 : ℕ) ≤ p.2 := fun p => by simp [S]
  have memSc : ∀ p, p ∈ Sᶜ ↔ (p.2 : ℕ) < p.1 := fun p => by simp [S]
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, p.1.castLT (lt_of_le_of_lt ((memS p).1 hp) p.2.isLt)))
    (fun q hq => (q.2.castSucc, q.1.pred (Fin.ne_of_val_ne (by
      have := (memSc q).1 hq
      rw [Fin.val_zero]
      omega)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := (memS p).1 hp
    rw [memSc, Fin.val_succ, Fin.val_castLT]
    omega
  · intro q hq
    have := (memSc q).1 hq
    rw [memS, Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    exact Prod.ext (Fin.castSucc_castLT _ _) (Fin.pred_succ (h := Fin.succ_ne_zero _) _)
  · intro q hq
    exact Prod.ext (by simp) (Fin.castLT_castSucc _ _)
  · rintro ⟨a, b⟩ hp
    have hab : (a : ℕ) ≤ b := (memS _).1 hp
    have hle : a.castLT (lt_of_le_of_lt hab b.isLt) ≤ b := Fin.le_def.2 hab
    simp only [t]
    rw [hF _ _ hle, Fin.castSucc_castLT, Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

/-- `δ ∘ δ = 0` for smooth singular cochains, pointwise. -/
theorem smoothCoboundary_smoothCoboundary (k : ℕ) (f : SmoothCochain I M k) :
    smoothCoboundary (k + 1) (smoothCoboundary k f) = 0 := by
  funext σ
  change ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * f ((σ.face a).face b) = 0
  exact alternating_double_sum (fun a b => f ((σ.face a).face b))
    (fun i j h => by rw [SmoothSimplex.face_face σ h])

/-- `δ ∘ δ = 0` for smooth singular cochains. -/
theorem smoothCoboundary_comp_smoothCoboundary (k : ℕ) :
    smoothCoboundary (I := I) (M := M) (k + 1) ∘ₗ smoothCoboundary k = 0 :=
  LinearMap.ext fun f => smoothCoboundary_smoothCoboundary k f

/-! ### The smooth singular cochain complex and its cohomology -/

variable (I M) in
/-- The smooth singular real cochain complex of `M`. -/
def smoothCochainComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (SmoothCochain I M k))
    (fun k => ModuleCat.ofHom (smoothCoboundary k))
    (fun k => by
      show ModuleCat.ofHom (smoothCoboundary k) ≫ ModuleCat.ofHom (smoothCoboundary (k + 1)) = 0
      rw [← ModuleCat.ofHom_comp, smoothCoboundary_comp_smoothCoboundary, ModuleCat.ofHom_zero])

theorem smoothCochainComplex_X (k : ℕ) :
    (smoothCochainComplex I M).X k = ModuleCat.of ℝ (SmoothCochain I M k) :=
  rfl

theorem smoothCochainComplex_d (k : ℕ) :
    (smoothCochainComplex I M).d k (k + 1) = ModuleCat.ofHom (smoothCoboundary k) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (SmoothCochain I M k))
    (d := fun k => ModuleCat.ofHom (smoothCoboundary k)) k

variable (I M) in
/-- Smooth singular real cohomology of `M` in degree `k`. -/
def smoothSingularCohomology (k : ℕ) : ModuleCat ℝ :=
  (smoothCochainComplex I M).homology k

/-- The cohomology class of a smooth singular cocycle. -/
def smoothCocycleClass (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ] smoothSingularCohomology I M k := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change C.d k (k + 1) (α : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact α.property
  exact ((C.liftCycles incl (k + 1) (by simp) hi) ≫ C.homologyπ k).hom

private theorem smoothCocycleClass_homologyι (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- Every smooth singular cohomology class is the class of a cocycle. -/
theorem smoothCocycleClass_surjective (k : ℕ) :
    Function.Surjective (smoothCocycleClass (I := I) (M := M) k) := by
  let C := smoothCochainComplex I M
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ (smoothCoboundary (I := I) (M := M) k).ker := by
    have h := congrArg (fun f => f z) (C.iCycles_d k (k + 1))
    rw [smoothCochainComplex_d] at h
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [smoothCocycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- In positive degree, two cocycles have the same class exactly when their difference is a
coboundary. -/
theorem smoothCocycleClass_eq_iff (k : ℕ)
    (α β : (smoothCoboundary (I := I) (M := M) (k + 1)).ker) :
    smoothCocycleClass (k + 1) α = smoothCocycleClass (k + 1) β ↔
      ∃ γ : SmoothCochain I M k,
        smoothCoboundary k γ = (α : SmoothCochain I M (k + 1)) - β := by
  let C := smoothCochainComplex I M
  have hinj : Function.Injective (C.homologyι (k + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [smoothCocycleClass_homologyι, smoothCocycleClass_homologyι]
  change (C.sc (k + 1)).pOpcycles (α : SmoothCochain I M (k + 1)) =
    (C.sc (k + 1)).pOpcycles (β : SmoothCochain I M (k + 1)) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc (k + 1))
    (α : SmoothCochain I M (k + 1)) (β : SmoothCochain I M (k + 1))).trans ?_
  change (α : SmoothCochain I M (k + 1)) - β ∈
    (C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, smoothCochainComplex_d]
  rfl

/-- The class of a coboundary vanishes. -/
theorem smoothCocycleClass_coboundary (k : ℕ) (γ : SmoothCochain I M k) :
    smoothCocycleClass (k + 1)
      ⟨smoothCoboundary k γ, LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary k γ)⟩ = 0 := by
  rw [← map_zero (smoothCocycleClass (I := I) (M := M) (k + 1))]
  exact (smoothCocycleClass_eq_iff k _ 0).2 ⟨γ, by simp⟩

end Cochains

/-! ### The map induced on cohomology by a cochain map from forms -/

section DeRham

open DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

private theorem deRham_homologyι (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCochainComplex (IM := I) (M := M)).homologyι k
        (closedFormToDeRham k α) =
      (deRhamCochainComplex (IM := I) (M := M)).pOpcycles k (α : DifferentialForm I M k) := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree zero, a closed form with zero de Rham class is zero. -/
private theorem closedFormToDeRham_zero_eq_zero
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker)
    (h : closedFormToDeRham 0 α = 0) : (α : DifferentialForm I M 0) = 0 := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  have h' : closedFormToDeRham 0 α = closedFormToDeRham 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : C.pOpcycles 0 (α : DifferentialForm I M 0) =
      C.pOpcycles 0 ((0 : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker) :
        DifferentialForm I M 0) := by
    rw [← deRham_homologyι, ← deRham_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : DifferentialForm I M 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : DifferentialForm I M 0) -
      ((0 : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker) :
        DifferentialForm I M 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

/-- The cocycle map induced by a family of linear maps from forms to smooth cochains
commuting with the differentials: closed forms go to cocycles. -/
def deRhamCocycleMap (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  ((J k).comp (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker.subtype).codRestrict _
    fun α => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hJ]
      have hα : exteriorDerivative (α : DifferentialForm I M k) = 0 := α.property
      rw [hα, map_zero]

theorem deRhamCocycleMap_apply (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCocycleMap J hJ k α : SmoothCochain I M k) = J k α :=
  rfl

private theorem ker_closedFormToDeRham_le
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    LinearMap.ker (closedFormToDeRham (I := I) (M := M) k) ≤
      LinearMap.ker (smoothCocycleClass k ∘ₗ deRhamCocycleMap J hJ k) := by
  intro α hα
  rw [LinearMap.mem_ker] at hα ⊢
  rw [LinearMap.comp_apply]
  cases k with
  | zero =>
    have hα0 : α = 0 := Subtype.ext (closedFormToDeRham_zero_eq_zero α hα)
    rw [hα0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff k α 0).1 (by rw [hα, map_zero])
    rw [← map_zero (smoothCocycleClass (I := I) (M := M) (k + 1))]
    refine (smoothCocycleClass_eq_iff k _ 0).2 ⟨J k γ, ?_⟩
    rw [← hJ, hγ, deRhamCocycleMap_apply]
    simp

/-- The map from de Rham cohomology to smooth singular cohomology induced by a family of
linear maps `J k` from `k`-forms to smooth singular `k`-cochains commuting with the
differentials (in the intended application, integration over smooth simplices, where the
commutation is Stokes' theorem). -/
def deRhamToSmoothCohomology (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k →ₗ[ℝ] smoothSingularCohomology I M k :=
  (LinearMap.ker (closedFormToDeRham (I := I) (M := M) k)).liftQ
      (smoothCocycleClass k ∘ₗ deRhamCocycleMap J hJ k) (ker_closedFormToDeRham_le J hJ k) ∘ₗ
    ((closedFormToDeRham k).quotKerEquivOfSurjective
      (closedFormToDeRham_surjective k)).symm.toLinearMap

/-- The defining property of the induced map: the de Rham class of a closed form `ω` goes to
the smooth singular class of the cocycle `J k ω`. -/
theorem deRhamToSmoothCohomology_closedFormToDeRham
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    deRhamToSmoothCohomology J hJ k (closedFormToDeRham k α) =
      smoothCocycleClass k (deRhamCocycleMap J hJ k α) := by
  rw [deRhamToSmoothCohomology, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply, LinearMap.comp_apply]

/-- The defining property, stated for a form `η` with `dη = 0`: the de Rham class of `η` goes
to the smooth singular class of the cocycle `J k η`. -/
theorem deRhamToSmoothCohomology_mk
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (η : DifferentialForm I M k) (hη : exteriorDerivative η = 0) :
    deRhamToSmoothCohomology J hJ k (closedFormToDeRham k ⟨η, LinearMap.mem_ker.2 hη⟩) =
      smoothCocycleClass k ⟨J k η, by rw [LinearMap.mem_ker, ← hJ, hη, map_zero]⟩ :=
  deRhamToSmoothCohomology_closedFormToDeRham J hJ k ⟨η, LinearMap.mem_ker.2 hη⟩

end DeRham

end IndexTheory.DeRham
