import Continuation.KirbySiebenmannSplitVanishing.Vanishing
import Mathlib.Analysis.Normed.Module.Normalize

/-! Construct the adapted orthonormal frames from local nonvanishing sections of ordered lines. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Submodule Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {J : Type}

private theorem normalized_orthonormal {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : J → V) (hs : ∀ j, s j ≠ 0) (ho : Pairwise fun i j => inner ℝ (s i) (s j) = 0) :
    Orthonormal ℝ (fun i => NormedSpace.normalize (s i)) := by
  refine ⟨fun j => NormedSpace.norm_normalize (hs j), ?_⟩
  intro i j hij
  simp only [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, ho hij, mul_zero]

private theorem normalized_spans {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : J → V) (hsp : span ℝ (range s) = ⊤) :
    ⊤ ≤ span ℝ (range (fun i => NormedSpace.normalize (s i))) := by
  rw [← hsp]
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [← NormedSpace.norm_smul_normalize (s i)]
  exact smul_mem _ _ (subset_span (mem_range_self i))

variable [Fintype J]

private def normalizedLineBasis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : J → V) (hs : ∀ j, s j ≠ 0) (ho : Pairwise fun i j => inner ℝ (s i) (s j) = 0)
    (hsp : span ℝ (range s) = ⊤) : OrthonormalBasis J ℝ V :=
  OrthonormalBasis.mk (normalized_orthonormal s hs ho) (normalized_spans s hsp)

private theorem normalizedLineBasis_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : J → V) (hs ho hsp) (j : J) :
    normalizedLineBasis s hs ho hsp j = NormedSpace.normalize (s j) :=
  congrFun (OrthonormalBasis.coe_mk (normalized_orthonormal s hs ho) (normalized_spans s hsp)) j

variable {B : TopCat.{0}} [CompactSpace B] [T2Space B] {F ι : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

omit [Fintype J] in
/-- Nonzero local sections spanning the original ordered pairwise orthogonal lines suffice.
Their norms and signs can vary between charts. -/
theorem vectorBundleClassifierPullback_zero_of_line_generators [Finite J]
    (U : ι → Opens B) (hU : ∀ x, ∃ i, x ∈ U i) (L : (x : B) → J → Submodule ℝ (E x))
    (s : (i : ι) → (x : U i) → J → E x.val)
    (hc : ∀ i k, Continuous (fun x : U i => TotalSpace.mk' F x.val (s i x k)))
    (hs : ∀ i x k, s i x k ≠ 0) (hL : ∀ i x k, span ℝ {s i x k} = L x.val k)
    (ho : ∀ i x, Pairwise fun j k => inner ℝ (s i x j) (s i x k) = 0)
    (hsp : ∀ i x, span ℝ (range (s i x)) = ⊤) (m : F ≃L[ℝ] (J → ℝ))
    (d : ℕ) (β : (SSet.toTop.obj (topBar F)).singularCohomology R₂ F₂ R₂ d)
    (hβ : TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion F)) d β = 0) :
    vectorBundleClassifierPullback F E d β = 0 := by
  let := Fintype.ofFinite J
  let b (i : ι) (x : U i) := normalizedLineBasis (s i x) (hs i x) (ho i x) (hsp i x)
  have he (i : ι) (x : U i) (k : J) : b i x k = NormedSpace.normalize (s i x k) :=
    normalizedLineBasis_apply _ _ _ _ _
  apply vectorBundleClassifierPullback_zero_of_line_frames U hU b _ m _ d β hβ
  · intro i k
    simp only [he, NormedSpace.normalize]
    apply continuousOn_univ.mp
    exact continuousOn_smul_bundle ((continuousOn_norm_bundle (hc i k).continuousOn).inv₀
      (fun x _ => norm_ne_zero_iff.mpr (hs i x k))) (hc i k).continuousOn
  · intro i j x hi hj k
    let p : U i := ⟨x, hi⟩
    let q : U j := ⟨x, hj⟩
    have ha : s i p k ∈ span ℝ {s j q k} := by
      rw [hL j q k, ← hL i p k]
      exact mem_span_singleton_self _
    rw [he i, he j]
    have hh : s j q k ∈ span ℝ {NormedSpace.normalize (s j q k)} :=
      (congrArg (fun z => z ∈ span ℝ {NormedSpace.normalize (s j q k)})
        (NormedSpace.norm_smul_normalize (s j q k))).mp
          (smul_mem _ _ (mem_span_singleton_self (NormedSpace.normalize (s j q k))))
    exact smul_mem _ _ (mem_span_singleton_trans ha hh)

end Smoothability
