/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarNormedSpace
import RicciFlow.Analysis.Manifold.ChartJetAlgebra
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Finite chart observations embed the intrinsic Cm space

The actual observation map is continuous linear and a uniform embedding.
It preserves and reflects convergence and genuine normed-space
derivative statements in the original finite covariant normed space.
It sends compact input sets to compact sets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable (g : SmoothRiemannianMetric I M) (m : ℕ)
/-- The actual chart observation map is linear on the original Cm functions. -/
def finiteObservationLM {ι : Type*} (K : ι → CompactPreferredChartCore I M) :
    IntrinsicScalarSpace g m →ₗ[ℝ] FiniteChartJetSpace K m where
  toFun f := finiteChartJetObservation K m f (IntrinsicScalarSpace.contMDiff g m f)
  map_add' f h := finiteChartJetObservation_add K m f h
    (IntrinsicScalarSpace.contMDiff g m f) (IntrinsicScalarSpace.contMDiff g m h)
  map_smul' c f := by
    change finiteChartJetObservation K m (fun x => c * f x) _ =
      c • finiteChartJetObservation K m f _
    exact finiteChartJetObservation_const_mul K m c f (IntrinsicScalarSpace.contMDiff g m f)

/-- Continuous linear inclusion of actual Cm functions into the finite
continuous jet observation space. The source uses the intrinsic covariant norm. -/
def finiteObservationCLM {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier) :
    IntrinsicScalarSpace g m →L[ℝ] FiniteChartJetSpace K m := by
  classical
  let C := Classical.choose (exists_finiteCovariantNorm_observation_equivalence g K hc m)
  have h := (Classical.choose_spec
    (exists_finiteCovariantNorm_observation_equivalence g K hc m)).2
  exact (finiteObservationLM g m K).mkContinuous C
    (fun f => (h f (IntrinsicScalarSpace.contMDiff g m f)).2.2.2)

/-- The continuous linear map evaluates to the original actual observations. -/
@[simp]
theorem finiteObservationCLM_apply {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (f : IntrinsicScalarSpace g m) :
    finiteObservationCLM g m K hc f =
      finiteChartJetObservation K m f (IntrinsicScalarSpace.contMDiff g m f) := by
  unfold finiteObservationCLM
  rfl

/-- Two-sided fixed-background norm comparison makes the genuine observation
map a uniform embedding, independently of completeness of arbitrary jet fields. -/
theorem finiteObservationCLM_isUniformEmbedding {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier) :
    IsUniformEmbedding (finiteObservationCLM g m K hc) := by
  obtain ⟨C, hC, h⟩ := exists_finiteCovariantNorm_observation_equivalence g K hc m
  apply (finiteObservationCLM g m K hc).isUniformEmbedding_of_bound (K := ⟨C, hC.le⟩)
  intro f
  change finiteCovariantNorm g m f (IntrinsicScalarSpace.contMDiff g m f) ≤
    C * ‖finiteChartJetObservation K m f (IntrinsicScalarSpace.contMDiff g m f)‖
  exact (h f (IntrinsicScalarSpace.contMDiff g m f)).2.2.1

/-- Convergence of original finite scalar functions is exactly convergence
of their actual finite chart observations. -/
theorem tendsto_finiteObservation_iff {ι P : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (F : P → IntrinsicScalarSpace g m) (l : Filter P) (f : IntrinsicScalarSpace g m) :
    Tendsto F l (𝓝 f) ↔
      Tendsto (fun p => finiteObservationCLM g m K hc (F p)) l
        (𝓝 (finiteObservationCLM g m K hc f)) :=
  (finiteObservationCLM_isUniformEmbedding g m K hc).isEmbedding.isInducing.tendsto_nhds_iff

/-- A finite compact input set has a compact set of actual observations
in the same original derivative order. -/
theorem isCompact_finiteObservation_image {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    {S : Set (IntrinsicScalarSpace g m)} (hS : IsCompact S) :
    IsCompact (finiteObservationCLM g m K hc '' S) :=
  hS.image (finiteObservationCLM g m K hc).continuous

/-- Genuine derivatives in the original intrinsic Cm norm are equivalent
to the already available finite chart observation derivatives. -/
theorem hasDerivAt_finiteObservation_iff {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (F : ℝ → IntrinsicScalarSpace g m) (F' : IntrinsicScalarSpace g m) (t : ℝ) :
    HasDerivAt F F' t ↔
      HasDerivAt (fun s => finiteObservationCLM g m K hc (F s))
        (finiteObservationCLM g m K hc F') t := by
  let L := finiteObservationCLM g m K hc
  have he := (finiteObservationCLM_isUniformEmbedding g m K hc).isEmbedding
  constructor
  · intro h
    exact L.hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have hcont : ContinuousAt F t := he.isInducing.continuousAt_iff.mpr h.continuousAt
    have hh : HasFDerivAt (L ∘ F) (L.comp (ContinuousLinearMap.toSpanSingleton ℝ F')) t := by
      rw [ContinuousLinearMap.comp_toSpanSingleton]
      exact h.hasFDerivAt
    exact HasFDerivAt.of_comp_of_isEmbedding hcont L.hasFDerivAt he hh Filter.EventuallyEq.rfl

/-- The same derivative transfer includes boundary points of a closed time
interval, retaining the genuine derivative within that interval. -/
theorem hasDerivWithinAt_finiteObservation_iff {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (F : ℝ → IntrinsicScalarSpace g m) (F' : IntrinsicScalarSpace g m)
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt F F' S t ↔
      HasDerivWithinAt (fun s => finiteObservationCLM g m K hc (F s))
        (finiteObservationCLM g m K hc F') S t := by
  let L := finiteObservationCLM g m K hc
  have he := (finiteObservationCLM_isUniformEmbedding g m K hc).isEmbedding
  constructor
  · intro h
    exact L.hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hcont : ContinuousWithinAt F S t :=
      he.isInducing.continuousWithinAt_iff.mpr h.continuousWithinAt
    have hh : HasFDerivWithinAt (L ∘ F)
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ F')) S t := by
      rw [ContinuousLinearMap.comp_toSpanSingleton]
      exact h.hasFDerivWithinAt
    exact HasFDerivWithinAt.of_comp_of_isEmbedding (t := univ)
      (by simpa only [nhdsWithin_univ] using hcont.tendsto)
      L.hasFDerivWithinAt he hh Filter.EventuallyEq.rfl ht

end FiniteCovariantComponents
