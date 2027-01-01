/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredKernelPhase
import RicciFlow.Bamler.MetricFlow.RegularChartInteriorTime
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Geometry.Metric.OpenDistanceEmbedding
import RicciFlow.Geometry.Manifold.IsolatedPoints
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Operator.Pullback

/-!
# Transfer of an affine height to the smooth realization of a regular slice

Two open embeddings into the same metric slice define a local change of
coordinates on their overlap. The local length distances of the two metrics
agree there. Local Myers–Steenrod then identifies their tensors, so the
energy and Hessian of the actual height can be computed in either metric.
-/
noncomputable section
open Set Filter Manifold MeasureTheory Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff
namespace Bamler.MetricFlowPair
universe u v
variable {I : Set ℝ} {P : MetricFlowPair.{u} I}
  {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem local_affine_height_on_overlap (hn : n ≠ 0) (g : SmoothRiemannianMetric (𝓡 n) M)
    {t : P.times} (j : M → P.flow.Slice t) (hj : Topology.IsOpenEmbedding j)
    (hd : ∀ x, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, edist (j a) (j b) = riemannianEDistOf g a b)
    (f : P.flow.Slice t → ℝ) (K : ℝ) (p : M)
    (φ : P.flow.RegularChart) (ht : (t : ℝ) ∈ interior φ.times) (y : φ.Carrier)
    (hy : φ.slice ⟨t, interior_subset ht⟩ y = j p)
    (hf : let fφ := f ∘ φ.slice ⟨t, interior_subset ht⟩
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ fφ ∧ ∀ z, normGradSqFun (φ.metric t) fφ z = K ∧
        ∀ v w : TangentSpace (𝓡 φ.dim) z, hessFun (φ.metric t) fφ z v w = 0) :
    ∃ (U : TopologicalSpace.Opens M) (h : p ∈ U),
      let fU := fun z : U => f (j z)
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fU ∧ normGradSqFun (g.restrictOpen U) fU ⟨p,h⟩ = K ∧
        ∀ v w : TangentSpace (𝓡 n) (⟨p,h⟩ : U), hessFun (g.restrictOpen U) fU ⟨p,h⟩ v w = 0 := by
  classical
  let S := φ.slice ⟨t, interior_subset ht⟩
  have hacc : MetricFlow.IsLeftAccumulationTime P.times t := by
    intro ε hε
    obtain ⟨s,hs,ha,hb⟩ := MetricFlow.isLeftAccumulationTime_of_isOpen isOpen_interior ht ε hε
    exact ⟨s,φ.times_subset (interior_subset hs),ha,hb⟩
  have hS : Topology.IsOpenEmbedding S := φ.isOpenEmbedding_slice _ hacc
  let U : TopologicalSpace.Opens M := ⟨j ⁻¹' range S,hS.isOpen_range.preimage hj.continuous⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 n) U.isOpen)
  have hp : p ∈ U := ⟨y,hy⟩
  let χ (z : U) := z.property.choose
  have hχ (z : U) : S (χ z) = j z := z.property.choose_spec
  have hcomp : S ∘ χ = j ∘ Subtype.val := funext hχ
  have ho : Topology.IsOpenEmbedding χ := Topology.IsOpenEmbedding.of_comp χ hS
    (hcomp ▸ hj.comp U.isOpen.isOpenEmbedding_subtypeVal)
  let z : U := ⟨p,hp⟩
  have hdim : φ.dim ≠ 0 := by
    intro h
    have hsing := (isOpen_singleton_of_eq_zero h (χ z)).preimage ho.continuous
    have he : χ ⁻¹' {χ z} = {z} := by ext q; exact ho.injective.eq_iff
    rw [he] at hsing
    have hz := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hsing
    rw [image_singleton] at hz
    exact not_isOpen_singleton_of_ne_zero hn p hz
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hdim⟩
  have hl (x : U) : ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf (φ.metric t) (χ a) (χ b) = riemannianEDistOf (g.restrictOpen U) a b := by
    obtain ⟨V,hV,h₁⟩ := hd x
    obtain ⟨W,hW,h₂⟩ := φ.localIsometry ⟨t, interior_subset ht⟩ (χ x)
    obtain ⟨L,hL,h₃⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U x
    refine ⟨(Subtype.val ⁻¹' (V ∩ L)) ∩ χ ⁻¹' W,
      inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hV hL))
        (ho.continuous.continuousAt.preimage_mem_nhds hW),?_⟩
    intro a ha b hb
    calc
      _ = edist (S (χ a)) (S (χ b)) := (h₂ _ ha.2 _ hb.2).symm
      _ = edist (j a) (j b) := by rw [hχ,hχ]
      _ = riemannianEDistOf g a b := h₁ _ ha.1.1 _ hb.1.1
      _ = _ := (h₃ a b ha.1.2 hb.1.2).symm
  obtain ⟨_,hD,hinner⟩ := localDiffeomorph_and_metric_of_open_distance_embedding
    (g.restrictOpen U) (φ.metric t) χ ho z hl
  have hm : localPullMetric (φ.metric t) χ hD = g.restrictOpen U := by
    ext x v w
    rw [localPullMetric_inner,hinner]
  let fφ := f ∘ S
  have he : fφ ∘ χ = fun x : U => f (j x) := funext fun x => congrArg f (hχ x)
  have hg := normGradSqFun_localPull (φ.metric t) χ hD fφ z (hf.1.mdifferentiableAt (by simp))
  rw [hm,he] at hg
  refine ⟨U,hp,he ▸ hf.1.comp hD.contMDiff,hg.trans (hf.2 (χ z)).1,?_⟩
  intro v w
  have hh := hessFun_localPull (φ.metric t) χ hD (⟨fφ,hf.1⟩ : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯) z v w
  change hessFun _ (fφ ∘ χ) z v w = _ at hh
  rw [hm,he] at hh
  exact hh.trans ((hf.2 (χ z)).2 _ _)

/-- On any smooth open metric realization of regular slice points, the
chartwise energy and vanishing Hessian are those of the pulled-back real
height in the given realization's metric. -/
theorem affine_height_of_regular_slice_realization (hn : n ≠ 0) (g : SmoothRiemannianMetric (𝓡 n) M)
    {t : P.times} (ht : (t : ℝ) ∈ interior I) (j : M → P.flow.Slice t)
    (hj : Topology.IsOpenEmbedding j)
    (hd : ∀ x, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, edist (j a) (j b) = riemannianEDistOf g a b)
    (hreg : ∀ x, P.flow.IsRegularPoint ⟨t, j x⟩) (f : P.flow.Slice t → ℝ) (K : ℝ)
    (hf : ∀ (φ : P.flow.RegularChart) (hφ : (t : ℝ) ∈ interior φ.times),
      let fφ := f ∘ φ.slice ⟨t, interior_subset hφ⟩
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ fφ ∧ ∀ z, normGradSqFun (φ.metric t) fφ z = K ∧
        ∀ v w : TangentSpace (𝓡 φ.dim) z, hessFun (φ.metric t) fφ z v w = 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f ∘ j) ∧ ∀ p, normGradSqFun g (f ∘ j) p = K ∧
      ∀ v w : TangentSpace (𝓡 n) p, hessFun g (f ∘ j) p v w = 0 := by
  choose φ hφ y hy using fun p => P.exists_regularChart_interior_time ht (hreg p)
  have hloc (p : M) := local_affine_height_on_overlap hn g j hj hd f K p
    (φ p) (hφ p) (y p) (hy p) (hf (φ p) (hφ p))
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f ∘ j) := by
    intro p
    obtain ⟨U,h,hU,-⟩ := hloc p
    exact (contMDiffAt_subtype_iff (f := f ∘ j) (x := (⟨p,h⟩ : U))).mp (hU ⟨p,h⟩)
  refine ⟨hs,?_⟩
  intro p
  obtain ⟨U,h,_,hgrad,hhess⟩ := hloc p
  let z : U := ⟨p,h⟩
  have hg := gradFun_restrictOpen g U (f ∘ j) z (hs.mdifferentiable (by simp) p)
  rw [mfderiv_subtype_val_apply] at hg
  constructor
  · change g.inner p (gradFun (g.restrictOpen U) (fun x : U => f (j x)) z)
      (gradFun (g.restrictOpen U) (fun x : U => f (j x)) z) = K at hgrad
    change gradFun (g.restrictOpen U) (fun x : U => f (j x)) z = gradFun g (f ∘ j) p at hg
    rwa [hg] at hgrad
  · intro v w
    have hh := (hessFun_restrictOpen_of_contMDiff g U (f ∘ j) hs z v w).symm.trans (hhess v w)
    rw [mfderiv_subtype_val_apply (I := 𝓡 n) U z v,
      mfderiv_subtype_val_apply (I := 𝓡 n) U z w] at hh
    exact hh

end Bamler.MetricFlowPair
