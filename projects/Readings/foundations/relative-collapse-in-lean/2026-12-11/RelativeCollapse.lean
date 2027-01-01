/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarProduct
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInst
import DifferentialGeometry.Geometry.Collapse.GraphThresholdDisjUL

/-! # From static metric collapse to the original marked tori

A standalone reader companion for the Ricci Flow Stacks Project.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry GC.Endpoint GC.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Geometrization.CollapseBoundary
universe u

/-- Equal embedded images determine a unique pointwise change of parameters. -/
theorem unique_reparametrization {S T X : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace X] (a : S → X) (b : T → X) (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (h : range a = range b) :
    ∃! e : S ≃ₜ T, ∀ s, b (e s) = a s := by
  let e := (ha.toHomeomorph.trans (Homeomorph.setCongr h)).trans hb.toHomeomorph.symm
  have he (s : S) : b (e s) = a s := by
    have hcancel := hb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h (ha.toHomeomorph s))
    exact congrArg Subtype.val hcancel
  refine ⟨e, he, fun f hf => ?_⟩
  ext s
  exact hb.injective ((hf s).trans (he s).symm)


variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W g K δ) (G : RawGraphPresentation W)

/-- The two embeddings of the same boundary torus may use different coordinates.
The matching label fixes a unique reparametrization. Its correction, applied before reconstruction,
identifies every marked boundary point. -/
theorem labelled_boundary_gluing (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! e : Torus ≃ₜ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (e t))) =
        (B.collar i).toFun (t, halfZero) := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  have ha : Topology.IsEmbedding a :=
    ((B.collar i).boundary_param.1.continuous.isClosedEmbedding
      (B.collar i).boundary_param.2.1).isEmbedding
  have hmark (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t := by
    exact G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨e, he, hu⟩ := unique_reparametrization a (G.external.torusMap j) ha
    (G.external.torusMap_isEmbedding j) ((B.collar i).boundary_image.trans h.symm)
  exact ⟨e, fun t => (hmark (e t)).trans (he t),
    fun f hf => hu f fun t => (hmark (f t)).symm.trans (hf t)⟩

/-- The two finite connected partitions of the actual boundary agree. Disjoint exterior
collars force the matching bijection itself to be unique. -/
theorem unique_boundary_labels :
    ∃! labels : Fin B.count ≃ Fin G.externalCount,
      ∀ i, range (G.external.torusMap (labels i)) = B.component i := by
  obtain ⟨labels, hlabels⟩ := G.external_matching B
  have htarget (j : Fin G.externalCount) (t : Torus) :
      G.external.torusMap j t ∈ (G.external.collar j).target := by
    apply (G.external.collar j).map_source
    rw [G.external.source_eq]
    change (0 : ℝ) < 1
    norm_num
  refine ⟨labels, hlabels, fun f hf => Equiv.ext fun i => ?_⟩
  by_contra hne
  let t : Torus := (1, 1)
  have hother : G.external.torusMap (f i) t ∈ range (G.external.torusMap (labels i)) := by
    rw [hlabels, ← hf]
    exact mem_range_self t
  obtain ⟨s, hs⟩ := hother
  exact Set.disjoint_left.mp (G.external.disjoint hne) (htarget (f i) t) (hs ▸ htarget (labels i) s)
/-- The change between a cusp chart of order K+1 and the graph's smooth exterior chart
has order K+1 in both directions. -/
theorem boundary_change_regularity (i : Fin B.count) (j : Fin G.externalCount)
    (e : Torus ≃ₜ Torus) (matchingPoints : ∀ t, G.external.torusMap j (e t) = (B.collar i).toFun (t, halfZero)) :
    ContMDiff torusModel torusModel (K + 1) e ∧
      ContMDiff torusModel torusModel (K + 1) e.symm := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  let c := G.external.collar j
  have ha := (B.collar i).boundary_param
  have hz (t : Torus) : (t, halfZero) ∈ c.source := by
    rw [show c.source = halfCollarSource from G.external.source_eq j]
    change (0 : ℝ) < 1
    norm_num
  have hmatch (t : Torus) : c (e t, halfZero) = a t := matchingPoints t
  have htarget (t : Torus) : a t ∈ c.target := hmatch t ▸ c.map_source (hz (e t))
  have hread (t : Torus) : c.symm (a t) = (e t, halfZero) := by
    rw [← hmatch t]
    exact c.left_inv (hz _)
  have hc : ContMDiffOn W.model halfCollarModel (K + 1) c.symm c.target :=
    c.symm.contMDiffOn.of_le (by simp)
  have hcoords := hc.comp_contMDiff ha.1 htarget
  have hf : ContMDiff torusModel torusModel (K + 1) e := by
    have h := contMDiff_fst.comp hcoords
    convert h using 1
    funext t
    exact (congrArg Prod.fst (hread t)).symm
  have hn : ((K : ℕ∞ω) + 1) ≠ 0 := by simp
  have hcomp : G.external.torusMap j ∘ e = a := funext matchingPoints
  have hinv (p : Torus) : (mfderiv torusModel torusModel e p).IsInvertible := by
    have H := ha.2.2.1 p
    change Injective (mfderiv torusModel W.model a p) at H
    rw [← hcomp, mfderiv_comp p ((G.external.torusMap_smooth j).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt hn)] at H
    have inj : Injective (mfderiv torusModel torusModel e p) :=
      fun _ _ hx => H (congrArg (mfderiv torusModel W.model (G.external.torusMap j) (e p)) hx)
    have surj : Surjective (mfderiv torusModel torusModel e p) :=
      LinearMap.injective_iff_surjective.mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj), rfl⟩
  have hi := DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
    (K + 1) (by omega) e.toOpenPartialHomeomorph (by simpa using hf.contMDiffOn)
    (fun p _ => hinv p)
  exact ⟨hf, contMDiffOn_univ.mp (by simpa using hi)⟩

/-- The two finite-regularity boundary parametrizations differ by exactly one diffeomorphism,
with pointwise agreement on the actual graph quotient. -/
theorem labelled_boundary_diffeomorphism (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (d t))) =
        (B.collar i).toFun (t, halfZero) := by
  obtain ⟨e, he, hu⟩ := labelled_boundary_gluing B G i j h
  have hm (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t :=
    G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨hf, hi⟩ := boundary_change_regularity B G i j e fun t =>
    (hm (e t)).symm.trans (he t)
  let d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus :=
    ⟨e.toEquiv, hf, hi⟩
  refine ⟨d, he, fun f hpoints => ?_⟩
  exact Diffeomorph.ext fun t => congrArg (fun v : Torus ≃ₜ Torus => v t)
    (hu f.toHomeomorph hpoints)
open GC.Seifert DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
open scoped ENNReal

local instance : CompactSpace (productSet.{u} 2) := annulusCircleCarrier.{u}.compact

local instance : SigmaCompactSpace (productSet.{u} 2) := CompactSpace.sigmaCompact

/-- Every sufficiently small member of the double-cusp family passes the same tests.
Its two cusp tori are the specified boundary components, with zero error in every collar derivative. -/
theorem double_cusp_tests (K : ℕ) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∀ δ : ℝ, 0 < δ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ →
        ∃ B : NearlyCuspidalBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K δ,
          ∃ hc : B.count = 2,
            (∀ i, B.component i = doubleCuspBoundary.{u} (Fin.cast hc i)) ∧
            boundaryVolumeCollapsed annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) δ ∧
            curvatureDerivativesControlled (doubleCuspMetric.{u} a ha) K A δ ∧
            (∀ i k (p : CuspHalfSpace), p ∈ cuspDomain →
              iteratedMetricCovariantDerivative (B.collar i).cusp.metric 2
                (cuspMetricError (W := annulusCircleCarrier.{u}) (doubleCuspMetric.{u} a ha)
                  (B.collar i).cusp (B.collar i).toFun) k p = 0) := by
  obtain ⟨A, hA, hder⟩ := doubleCusp_curvatureDerivativesControlled_INST.{u} K
  obtain ⟨D, hD, hdiam⟩ := exists_standardCuspTorus_diameter_INST
  obtain ⟨V, hV, hvol⟩ := exists_doubleCuspMetric_volume_bound_INST.{u}
  obtain ⟨R, hR, _, hfloor⟩ := exists_doubleCuspMetric_curvatureRadius_floor_INST.{u}
  refine ⟨A, hA, fun δ hδ => ?_⟩
  obtain ⟨a₀, ha₀, ha₁, hD₀, hV₀⟩ := exists_doubleCuspStandingScale_INST hD hV hR hδ
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  have had : a * D ≤ δ := (mul_le_mul_of_nonneg_right haa hD.le).trans hD₀
  have hav : a ^ 2 * V ≤ δ * R ^ 3 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haa 2) hV.le).trans hV₀
  let B := doubleCuspNearlyCuspidalBoundaryAt.{u} a ha D hD.le hdiam K δ had
  refine ⟨B, rfl, fun _ => rfl, ?_, hder a ha (haa.trans ha₁) δ hδ, ?_⟩
  · exact boundaryVolumeCollapsed_of_floor_INST _ _ hδ hR (hfloor a ha)
      ((hvol a ha).trans (ENNReal.ofReal_le_ofReal hav))
  · intro i k p hp
    exact doubleCuspMetricError_iterated_zero.{u} a ha i k hp
/-- The relative threshold, strengthened to a pointwise match with each input cusp torus
after the *actual* graph-manifold reconstruction. -/
theorem relative_collapse_with_boundary_marks (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ : ℝ, 0 < δ ∧ δ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K δ),
        boundaryVolumeCollapsed W g δ → curvatureDerivativesControlled g K A δ →
        ∃ G : RawGraphPresentation W, ∃! labels : Fin B.count ≃ Fin G.externalCount,
          (∀ i, range (G.external.torusMap (labels i)) = B.component i) ∧
          ∀ i, ∃! e : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus, ∀ t,
            G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap (labels i) (e t))) =
              (B.collar i).toFun (t, halfZero) := by
  obtain ⟨δ, hδ, hδc, classify⟩ := exists_graph_threshold_disj_univ_UL.{u} K hK A hA
  refine ⟨δ, hδ, hδc, fun W _ g B hvol hder => ?_⟩
  have hb : boundaryCollapseHypotheses W g K A δ := ⟨⟨B⟩, hvol, hder⟩
  rcases classify W g (Or.inr hb) with hgraph | hclosed
  · obtain ⟨G⟩ := hgraph
    obtain ⟨labels, same, unique⟩ := unique_boundary_labels B G
    exact ⟨G, labels, ⟨same, fun i => labelled_boundary_diffeomorphism B G i (labels i) (same i)⟩,
      fun f hf => unique f hf.1⟩
  · exact (not_boundaryCollapseHypotheses_of_boundary_empty W g K A δ hclosed.1 hb).elim

/-- Apply the metric threshold to a single family at all sufficiently small positive scales.
The graph data label the original left and right boundary tori individually. -/
theorem double_cusp_graph_ends (K : ℕ) (hK : 10 ≤ K) :
    ∃ δ a₀ : ℝ, 0 < δ ∧ 0 < a₀ ∧
      ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ →
        ∃ (B : NearlyCuspidalBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K δ)
          (G : RawGraphPresentation annulusCircleCarrier.{u}) (labels : Fin 2 ≃ Fin G.externalCount)
          (hc : B.count = 2), (∀ i, B.component (Fin.cast hc.symm i) = doubleCuspBoundary.{u} i) ∧
          ∀ i, ∃! e : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus, ∀ t,
            G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap (labels i) (e t))) =
              (B.collar (Fin.cast hc.symm i)).toFun (t, halfZero) := by
  obtain ⟨A, hA, family⟩ := double_cusp_tests.{u} K
  obtain ⟨δ, hδ, _, produce⟩ := relative_collapse_with_boundary_marks.{u} K hK A (fun w _ _ => hA w)
  obtain ⟨a₀, ha₀, hsmall⟩ := family δ hδ
  refine ⟨δ, a₀, hδ, ha₀, fun a ha haa => ?_⟩
  obtain ⟨B, hc, original, hvol, hder, _⟩ := hsmall a ha haa
  have : ConnectedSpace annulusCircleCarrier.{u}.Carrier := connectedSpace_productSet (Or.inl rfl)
  obtain ⟨G, labels, ⟨_, marks⟩, _⟩ := produce _ _ B hvol hder
  exact ⟨B, G, (finCongr hc.symm).trans labels, hc,
    fun i => (original (Fin.cast hc.symm i)).trans (by rfl), fun i => marks (Fin.cast hc.symm i)⟩

#print axioms DifferentialGeometry.Geometry.Collapse.a01_boundary_univ_UL
#print axioms DifferentialGeometry.Geometry.Collapse.exists_graph_threshold_disj_univ_UL
#print axioms labelled_boundary_diffeomorphism
#print axioms double_cusp_tests
#print axioms relative_collapse_with_boundary_marks
#print axioms double_cusp_graph_ends

end RicciFlow.Geometrization.CollapseBoundary
