/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.Atlas
import RicciFlow.Geometry.Metric.OrthonormalFrame.WeightedCenterCongr

/-! # Smooth center atlases from coherent weighted branch families

Each chart may use a different finite branch index type. Overlap coherence
matches precisely the nonzero-weight branches, preserving multiplicities and
applying one subgroup element to every sample. No center compatibility is
assumed: the weighted-mean identities prove the actual atlas transitions.
-/

noncomputable section
open Bundle Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff

namespace FiberBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (n : Type*) [Fintype n] [DecidableEq n]
  (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  {ι : Type*} (β : ι → Type*) [∀ i, Fintype (β i)]

/-- Smooth local finite weighted families with a normalized nonnegative cluster
bound. These are inputs on the samples; neither center smoothness nor center
transition compatibility is stored. -/
structure WeightedCoframeData where
  /-- The domain of each finite local enumeration. -/
  domain : ι → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  exists_mem : ∀ x, ∃ i, x ∈ domain i
  /-- Arbitrary coframes used to express the cluster bound. -/
  reference : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n
  /-- Individual branch weights, including entries which can vanish. -/
  weight : ∀ i, β i → M → ℝ
  /-- Separate branches remain separate even when their samples coincide. -/
  sample : ∀ i, β i → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n
  smooth_weight : ∀ i b, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (weight i b) (domain i)
  smooth_sample : ∀ i b v, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
    (fun x => (⟨x, (sample i b x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) (domain i)
  weight_nonneg : ∀ i x, x ∈ domain i → ∀ b, 0 ≤ weight i b x
  weight_sum : ∀ i x, x ∈ domain i → ∑ b, weight i b x = 1
  /-- No regularity is required of the cluster radius. -/
  radius : ι → M → ℝ
  radius_lt_one : ∀ i x, x ∈ domain i → radius i x < 1
  /-- No regularity is required of the chosen cluster anchor. -/
  anchor : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n
  cluster : ∀ i x, x ∈ domain i → ∀ b, Matrix.frobeniusNorm
    (LinearIsometryEquiv.orthogonalMatrix ((reference i x).symm.trans (sample i b x)) -
      LinearIsometryEquiv.orthogonalMatrix ((reference i x).symm.trans (anchor i x))) ≤ radius i x

namespace WeightedCoframeData

variable {I n V β} (A : WeightedCoframeData I n V β)

omit [VectorBundle ℝ (EuclideanSpace ℝ n) V] in
/-- The cluster hypothesis proves actual mean invertibility at every chart point. -/
theorem isUnit_mean (i : ι) {x : M} (hx : x ∈ A.domain i) :
    IsUnit (Matrix.weightedMean (fun b => A.weight i b x)
      (fun b => LinearIsometryEquiv.orthogonalMatrix
        ((A.reference i x).symm.trans (A.sample i b x)))) :=
  Matrix.isUnit_weightedMean_of_cluster _ _ (A.weight_nonneg i x hx) (A.weight_sum i x hx)
    (LinearIsometryEquiv.orthogonalMatrix_mem ((A.reference i x).symm.trans (A.anchor i x)))
    (A.radius_lt_one i x hx) (A.cluster i x hx)

variable [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ n) V]

/-- The actual center coframes form a smooth atlas on the given open cover. -/
def centerAtlas : SmoothCoframeAtlas I (EuclideanSpace ℝ n) V ι where
  domain := A.domain
  isOpen_domain := A.isOpen_domain
  exists_mem := A.exists_mem
  coframe i x := LinearIsometryEquiv.weightedCoframeCenter (A.reference i x)
    (fun b => A.weight i b x) (fun b => A.sample i b x)
  smooth i v := contMDiffOn_weightedCoframeCenter_symm_of_isUnit (A.isOpen_domain i)
    (A.reference i) (A.smooth_weight i) (A.smooth_sample i) (fun _ hx => A.isUnit_mean i hx) v

omit [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ n) V] in
/-- On every overlap point one subgroup element acts on every nonzero-weight
branch. The bijection preserves weights and branch multiplicities; no condition
is imposed on the number or samples of the zero-weight branches. -/
def HasSubgroupOverlap (K : Subgroup (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)) : Prop :=
  ∀ i j x, x ∈ A.domain i → x ∈ A.domain j → ∃ g : K,
    ∃ e : {b // A.weight i b x ≠ 0} ≃ {c // A.weight j c x ≠ 0},
      (∀ b, A.weight j (e b) x = A.weight i b x) ∧
      (∀ b, A.sample j (e b) x = (A.sample i b x).trans
        (g : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n))

/-- Branch-level overlap coherence proves that the actual center transition is
in the subgroup. The group element need not be selected continuously. -/
theorem centerAtlas_transition_mem
    (K : Subgroup (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n))
    (hK : A.HasSubgroupOverlap K) (i j : ι) {x : M}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) :
    (A.centerAtlas.coframe i x).symm.trans (A.centerAtlas.coframe j x) ∈ K := by
  obtain ⟨g, e, hw, hB⟩ := hK i j x hi hj
  have he : A.centerAtlas.coframe j x = (A.centerAtlas.coframe i x).trans
      (g : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :=
    LinearIsometryEquiv.weightedCoframeCenter_eq_trans_of_supportEquiv
      (A.reference i x) (A.reference j x) _ _ _ _ (A.isUnit_mean i hi) g e hw hB
  rw [he]
  convert g.property using 1
  ext v
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

end WeightedCoframeData
end FiberBundle
