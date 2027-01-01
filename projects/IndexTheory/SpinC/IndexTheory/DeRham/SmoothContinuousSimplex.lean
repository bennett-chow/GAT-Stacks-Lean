import IndexTheory.DeRham.SmoothSingularCochains
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

private def simplexBarycentric (k : ℕ) (x : stdSimplexAff k) :
    Convexity.StdSimplex ℝ (Fin (k + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, x.1 i) x.1)
  nonneg i := by
    change 0 ≤ (Fin.cons (1 - ∑ j, x.1 j) x.1 : Fin (k + 1) → ℝ) i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr x.2.2
    · exact x.2.1 j
  total := by
    simp [Finsupp.sum_fintype, Fin.sum_univ_succ]

private def simplexAffine (k : ℕ) (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    stdSimplexAff k :=
  ⟨fun i => x.weights i.succ, fun i => x.weights_nonneg _, by
    have h := x.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    linarith [x.weights_nonneg 0]⟩

private theorem simplexAffine_barycentric (k : ℕ) (x : stdSimplexAff k) :
    simplexAffine k (simplexBarycentric k x) = x := by
  apply Subtype.ext
  funext i
  simp [simplexAffine, simplexBarycentric]

private theorem simplexBarycentric_affine (k : ℕ)
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    simplexBarycentric k (simplexAffine k x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := x.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    simpa [simplexBarycentric, simplexAffine] using (eq_sub_iff_add_eq.mpr h).symm
  · simp [simplexBarycentric, simplexAffine]

def stdSimplexAffHomeomorph (k : ℕ) :
    stdSimplexAff k ≃ₜ Convexity.StdSimplex ℝ (Fin (k + 1)) where
  toFun := simplexBarycentric k
  invFun := simplexAffine k
  left_inv := simplexAffine_barycentric k
  right_inv := simplexBarycentric_affine k
  continuous_toFun := by
    apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff.mpr
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun x : stdSimplexAff k => 1 - ∑ j, x.1 j)
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_subtype_val)
    · change Continuous (fun x : stdSimplexAff k => x.1 j)
      exact (continuous_apply j).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i.succ

@[simp] theorem stdSimplexAffHomeomorph_weights_zero (k : ℕ) (x : stdSimplexAff k) :
    (stdSimplexAffHomeomorph k x).weights 0 = 1 - ∑ i, x.1 i := rfl

@[simp] theorem stdSimplexAffHomeomorph_weights_succ (k : ℕ) (x : stdSimplexAff k)
    (i : Fin k) : (stdSimplexAffHomeomorph k x).weights i.succ = x.1 i := rfl

@[simp] theorem stdSimplexAffHomeomorph_symm_apply (k : ℕ)
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) (i : Fin k) :
    ((stdSimplexAffHomeomorph k).symm x).1 i = x.weights i.succ := rfl

private theorem weights_map_succAbove {k : ℕ} (i : Fin (k + 2))
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    ⇑(Convexity.StdSimplex.map i.succAbove x).weights = Fin.insertNth i 0 x.weights := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · rw [Fin.insertNth_apply_same]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne _ _ hj
  · rw [Fin.insertNth_apply_succAbove]
    exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ j

theorem stdSimplexAffHomeomorph_faceMap {k : ℕ} (i : Fin (k + 2))
    (x : stdSimplexAff k) :
    stdSimplexAffHomeomorph (k + 1) ⟨faceMap i x, faceMap_mem_stdSimplexAff i x.2⟩ =
      Convexity.StdSimplex.map i.succAbove (stdSimplexAffHomeomorph k x) := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro j
  rw [congrFun (weights_map_succAbove i (stdSimplexAffHomeomorph k x)) j]
  change (Fin.cons (1 - ∑ m, faceMap i x m) (faceMap i x) : Fin (k + 2) → ℝ) j =
    (Fin.insertNth i (0 : ℝ) (Fin.cons (1 - ∑ m, x.1 m) x.1 : Fin (k + 1) → ℝ) :
      Fin (k + 2) → ℝ) j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp only [faceMap_zero, slantCoord, Fin.insertNth_zero', Fin.sum_cons,
      sub_add_cancel, sub_self]
  · rw [faceMap_succ, zeroCoord, Fin.insertNth_succ_cons, Fin.sum_insertNth, zero_add]

theorem stdSimplexAffHomeomorph_symm_map {k : ℕ} (i : Fin (k + 2))
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    (stdSimplexAffHomeomorph (k + 1)).symm (Convexity.StdSimplex.map i.succAbove x) =
      ⟨faceMap i ((stdSimplexAffHomeomorph k).symm x),
        faceMap_mem_stdSimplexAff i ((stdSimplexAffHomeomorph k).symm x).2⟩ := by
  apply (stdSimplexAffHomeomorph (k + 1)).injective
  rw [Homeomorph.apply_symm_apply, stdSimplexAffHomeomorph_faceMap,
    Homeomorph.apply_symm_apply]

namespace SmoothSimplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

theorem continuous (σ : SmoothSimplex I M k) : Continuous σ.1 := by
  have h := (σ.contMDiffOn_extension.continuousOn.mono
    σ.stdSimplexAff_subset_extensionDomain).domRestrict
  change Continuous (fun x : stdSimplexAff k => σ.extension x) at h
  exact h.congr σ.extension_apply

def toContinuousSimplex (σ : SmoothSimplex I M k) :
    C(Convexity.StdSimplex ℝ (Fin (k + 1)), M) :=
  ⟨fun x => σ.1 ((stdSimplexAffHomeomorph k).symm x),
    σ.continuous.comp (stdSimplexAffHomeomorph k).symm.continuous⟩

def toSingularSimplex (σ : SmoothSimplex I M k) :
    (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌) :=
  ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm σ.toContinuousSimplex

@[simp] theorem toSSetObjEquiv_toSingularSimplex (σ : SmoothSimplex I M k) :
    (TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌) σ.toSingularSimplex =
      σ.toContinuousSimplex :=
  ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).apply_symm_apply _

theorem toContinuousSimplex_apply (σ : SmoothSimplex I M k)
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    σ.toContinuousSimplex x = σ.1 ((stdSimplexAffHomeomorph k).symm x) := rfl

theorem toContinuousSimplex_injective :
    Function.Injective (toContinuousSimplex (I := I) (M := M) (k := k)) := by
  intro σ τ h
  apply SmoothSimplex.ext
  intro x
  have he := congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (k + 1)), M) =>
    f (stdSimplexAffHomeomorph k x)) h
  simpa only [toContinuousSimplex_apply, Homeomorph.symm_apply_apply] using he

theorem toSingularSimplex_injective :
    Function.Injective (toSingularSimplex (I := I) (M := M) (k := k)) :=
  ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm.injective.comp
    toContinuousSimplex_injective

theorem toContinuousSimplex_face (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2))
    (x : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    (σ.face i).toContinuousSimplex x =
      σ.toContinuousSimplex (Convexity.StdSimplex.map i.succAbove x) := by
  simp only [toContinuousSimplex_apply, face_apply, stdSimplexAffHomeomorph_symm_map]

theorem toSingularSimplex_face (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) :
    (σ.face i).toSingularSimplex =
      (TopCat.toSSet.obj (TopCat.of M)).δ i σ.toSingularSimplex := by
  apply ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).injective
  apply ContinuousMap.ext
  intro x
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simpa only [toSingularSimplex, Equiv.apply_symm_apply] using
    toContinuousSimplex_face σ i x

section Pushforward

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem toContinuousSimplex_pushforward (σ : SmoothSimplex I M k)
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    (σ.pushforward f hf).toContinuousSimplex =
      (⟨f, hf.continuous⟩ : C(M, N)).comp σ.toContinuousSimplex := rfl

end Pushforward

section SingularPushforward

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]

theorem toSingularSimplex_pushforward (σ : SmoothSimplex I X k)
    (f : X → Y) (hf : ContMDiff I J ∞ f) :
    (σ.pushforward f hf).toSingularSimplex =
      (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(X, Y)))).app
        (Opposite.op ⦋k⦌) σ.toSingularSimplex := rfl

end SingularPushforward

end SmoothSimplex

end IndexTheory.DeRham
