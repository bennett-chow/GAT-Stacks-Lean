/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetRestriction
import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.Models
import DifferentialGeometry.Geometry.Connection.TensorNabla.Model.Tensor0S
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarProduct
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Sides
import DifferentialGeometry.Geometry.Collapse.CutMetricTransport
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspMetricEquivalence

/-! # Following a cusp torus into its original time slice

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

open GC.Topology (TorusDecomposition)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold

/-- Inclusion of an original cut piece into its reconstructed time slice. -/
def sliceInclusion {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) : C((D.component i).Carrier, M.Carrier) :=
  ⟨cutPieceMap D i, (contMDiff_cutPieceMap D i).continuous⟩

/-- The prescribed coordinates on a genuine cusp rim in the cut piece. -/
def cuspRim {W : CompactCarrier.{u}} {h : SmoothRiemannianMetric W.model W.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W h K δ) (j : Fin B.count) :
    C(Torus, W.Carrier) :=
  ⟨fun t => (B.collar j).toFun (t, halfZero), (B.collar j).boundary_param.1.continuous⟩

private def sideCoordinates {C : CompactCarrier.{u}} (G : TorusGluing C)
    (s : Fin G.count × Bool) : Torus ≃ₜ G.side s := by
  rcases s with ⟨k, _ | _⟩
  · exact G.leftParam k
  · exact G.rightParam k

private def sideOwner {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (s : Fin D.boundary.count × Bool) : Fin D.components.count :=
  if s.2 then D.rightPiece s.1 else D.leftPiece s.1

private theorem side_owned {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (s : Fin D.boundary.count × Bool) : D.boundary.side s ⊆ D.components.piece (sideOwner D s) := by
  rcases s with ⟨k, _ | _⟩
  · exact D.left_owned k
  · exact D.right_owned k

private abbrev OwnedSide {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) := {s : Fin D.boundary.count × Bool // sideOwner D s = i}

private def sideInPiece {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) (s : OwnedSide D i) : C(Torus, (D.component i).Carrier) :=
  ⟨fun t => ⟨(sideCoordinates D.boundary s.val t).val,
    Eq.mp (congrArg (fun k => (sideCoordinates D.boundary s.val t).val ∈ D.components.piece k) s.property)
      (side_owned D s.val (sideCoordinates D.boundary s.val t).property)⟩,
   (continuous_subtype_val.comp (sideCoordinates D.boundary s.val).continuous).subtype_mk _⟩

private theorem range_sideInPiece {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) (s : OwnedSide D i) :
    range (sideInPiece D i s) = Subtype.val ⁻¹' D.boundary.side s.val := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (sideCoordinates D.boundary s.val t).property
  · intro hx
    exact ⟨(sideCoordinates D.boundary s.val).symm ⟨x.val, hx⟩, Subtype.ext <|
      congrArg (fun y : D.boundary.side s.val => y.val) ((sideCoordinates D.boundary s.val).apply_symm_apply ⟨x.val, hx⟩)⟩

private theorem cusp_matches_side {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃ (s : OwnedSide D i) (e : Torus ≃ₜ Torus), ∀ t, sideInPiece D i s (e t) = cuspRim B j t := by
  have : ConnectedSpace Circle := (AddCircle.homeomorphCircle one_ne_zero).surjective.connectedSpace
    (AddCircle.homeomorphCircle one_ne_zero).continuous
  have hdis : Pairwise (Disjoint on (fun s : OwnedSide D i => range (sideInPiece D i s))) := by
    intro s t hst
    change Disjoint (range (sideInPiece D i s)) (range (sideInPiece D i t))
    rw [range_sideInPiece, range_sideInPiece]
    exact (D.boundary.pairwise_disjoint_side (fun heq => hst (Subtype.ext heq))).preimage Subtype.val
  have hcov : (D.component i).model.boundary (D.component i).Carrier =
      ⋃ s : OwnedSide D i, range (sideInPiece D i s) := by
    change D.carrier.model.boundary (D.components.piece i) = _
    rw [D.carrier.model.boundary_open, ← D.boundary.iUnion_side]
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp (show x.val ∈ ⋃ s, D.boundary.side s from hx)
      have hown : sideOwner D s = i := by
        by_contra hne
        exact (D.components.disjoint hne).le_bot ⟨side_owned D s hs, x.property⟩
      refine mem_iUnion.mpr ⟨⟨s, hown⟩, ?_⟩
      rw [range_sideInPiece]
      exact hs
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      rw [range_sideInPiece] at hs
      exact mem_iUnion.mpr ⟨s.val, hs⟩
  obtain ⟨labels, same⟩ := finite_connected_partitions_equiv B.component
    (fun s : OwnedSide D i => range (sideInPiece D i s)) B.connected
    (fun s => isConnected_range (sideInPiece D i s).continuous) B.closed
    (fun s => (isCompact_range (sideInPiece D i s).continuous).isClosed) B.disjoint hdis
    (B.covers.trans hcov)
  let s := labels j
  have ha := (((B.collar j).boundary_param.1.continuous).isClosedEmbedding
    (B.collar j).boundary_param.2.1).isEmbedding
  have hb : Injective (sideInPiece D i s) := fun t u he =>
    (sideCoordinates D.boundary s.val).injective (Subtype.ext (congrArg (fun y : (D.component i).Carrier => y.val) he))
  obtain ⟨e, he, _⟩ := unique_reparametrization (cuspRim B j) (sideInPiece D i s) ha
    (((sideInPiece D i s).continuous.isClosedEmbedding hb).isEmbedding)
    ((B.collar j).boundary_image.trans (same j))
  exact ⟨s, e, he⟩

/-- A prescribed cusp rim is a complete original seam in the time slice. A right-side
parametrization is converted to left-side coordinates using the original attaching map. -/
theorem cusp_rim_is_original_seam {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃ (k : Fin D.boundary.count) (e : Torus ≃ₜ Torus),
      (sliceInclusion D i).comp (cuspRim B j) =
        (D.reconstructionAtlas.torusInPrime D.reconstruction k).comp (e : C(Torus, Torus)) := by
  obtain ⟨⟨⟨k, side⟩, own⟩, e, he⟩ := cusp_matches_side D i B j
  cases side
  · exact ⟨k, e, ContinuousMap.ext fun t => congrArg (sliceInclusion D i) (he t).symm⟩
  · refine ⟨k, e.trans (D.boundary.matching k).symm.toHomeomorph, ContinuousMap.ext fun t => ?_⟩
    have ht := congrArg (sliceInclusion D i) (he t).symm
    refine ht.trans (congrArg D.reconstruction.val ?_)
    exact ((congrArg (D.boundary.rightTorusMap k)
      ((D.boundary.matching k).apply_symm_apply (e t))).symm.trans
      (D.boundary.rightTorusMap_matching k ((D.boundary.matching k).symm (e t))))

/-- At every marked point, a cusp rim is π₁-injective in the original time slice
and in its own cut piece. Only the original cutting tori need be incompressible. -/
theorem cusp_rim_incompressible {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (inc : D.reconstructionAtlas.Incompressible D.reconstruction)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    (∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (cuspRim B j)) t)) ∧
      ∀ t, Injective (FundamentalGroup.map (cuspRim B j) t) := by
  obtain ⟨k, e, he⟩ := cusp_rim_is_original_seam D i B j
  have ambient : ∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (cuspRim B j)) t) := by
    rw [he]
    exact (GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mpr (inc k)
  exact ⟨ambient, fun t => GC.Topology.injective_inner_of_composite _ _ t (ambient t)⟩


/-- The unpaired torus of the graph presentation, in the reconstructed thin piece. -/
def graphRim {W : CompactCarrier.{u}} (G : RawGraphPresentation W) (k : Fin G.externalCount) :
    C(Torus, W.Carrier) := ⟨G.external.torusMap k, (G.external.torusMap_smooth k).continuous⟩

/-- Replacing the cusp parametrization by the graph presentation's exterior parametrization
preserves injectivity in the time slice and in the cut piece, at every basepoint. -/
theorem graph_rim_incompressible {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (inc : D.reconstructionAtlas.Incompressible D.reconstruction)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ)
    (G : RawGraphPresentation (D.component i)) (j : Fin B.count) (k : Fin G.externalCount)
    (matched : range (G.external.torusMap k) = B.component j) :
    (∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (graphRim G k)) t)) ∧
      ∀ t, Injective (FundamentalGroup.map (graphRim G k) t) := by
  obtain ⟨e, he, _⟩ := labelled_boundary_gluing B G j k matched
  have same : (graphRim G k).comp (e : C(Torus, Torus)) = cuspRim B j := by
    apply ContinuousMap.ext
    intro t
    exact (G.marked_collar k (e t, halfZero) (by change (0 : ℝ) < 1; norm_num)).symm.trans (he t)
  obtain ⟨ambient, piece⟩ := cusp_rim_incompressible D i inc B j
  rw [← same] at ambient piece
  exact ⟨(GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mp ambient,
    (GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mp piece⟩

/-- Once the cut metric is identified, each analytic cusp rim has a unique original
cut index and a unique C^(K+1) parametrization of that original seam. -/
theorem cusp_rim_unique_smooth_seam {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    (induced : isInducedCutMetric gM D i h) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃! k : Fin D.boundary.count, ∃! e : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus,
      ∀ t, D.reconstructionAtlas.torusInPrime D.reconstruction k (e t) =
        (sliceInclusion D i) (cuspRim B j t) := by
  obtain ⟨k, e, he⟩ := cusp_rim_is_original_seam D i B j
  let a : Torus → M.Carrier := cutPieceMap D i ∘ (cuspRim B j)
  let b := D.reconstructionAtlas.torusInPrime D.reconstruction k
  let c := D.reconstructionAtlas.primeSeam D.reconstruction k
  have hmatch (t : Torus) : b (e t) = a t := (congrArg (fun f : C(Torus, M.Carrier) => f t) he).symm
  have hz (t : Torus) : (t, (0 : ℝ)) ∈ c.source := by
    rw [show c.source = signedCollarSource from D.reconstructionAtlas.primeSeam_source D.reconstruction k]
    exact ⟨by norm_num, by norm_num⟩
  have hzero (t : Torus) : c (t, 0) = b t := D.reconstructionAtlas.primeSeam_zero D.reconstruction k t
  have to_chart (t : Torus) : c (e t, 0) = a t := (hzero _).trans (hmatch t)
  have read_chart (t : Torus) : c.symm (a t) = (e t, 0) := by
    rw [← to_chart]
    exact c.left_inv (hz _)
  have harim : ContMDiff torusModel (D.component i).model (K+1) (cuspRim B j) :=
    (B.collar j).boundary_param.1
  have ha : ContMDiff torusModel (𝓡 3) (K+1) a :=
    ((contMDiff_cutPieceMap D i).of_le (by simp)).comp harim
  have hcinv : ContMDiffOn (𝓡 3) signedCollarModel (K+1) c.symm c.target := c.symm.contMDiffOn.of_le (by simp)
  have coords := hcinv.comp_contMDiff ha
    (fun t => to_chart t ▸ c.map_source (hz (e t)))
  have smooth : ContMDiff torusModel torusModel (K+1) e := by
    convert contMDiff_fst.comp coords using 1
    exact funext fun t => (congrArg Prod.fst (read_chart t)).symm
  have hn : ((K : ℕ∞ω) + 1) ≠ 0 := by simp
  have inm (x : (D.component i).Carrier) :
      Injective (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) x) := by
    intro v w hvw
    apply sub_eq_zero.mp
    by_contra nonzero
    have positive := h.pos x (v-w) nonzero
    rw [induced, map_sub, hvw, sub_self] at positive
    simp at positive
  have hi (p : Torus) : (mfderiv torusModel torusModel e p).IsInvertible := by
    have cc := mfderiv_comp p ((contMDiff_cutPieceMap D i).mdifferentiableAt (by simp))
      (harim.mdifferentiableAt hn)
    have injA : Injective (mfderiv torusModel (𝓡 3) a p) := by
      rw [show a = cutPieceMap D i ∘ (cuspRim B j) from rfl, cc]
      exact (inm _).comp ((B.collar j).boundary_param.2.2.1 p)
    have hb := D.reconstructionAtlas.torusInPrime_smooth D.reconstruction k
    rw [← (funext hmatch : b ∘ e = a),
      mfderiv_comp p (hb.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt hn)] at injA
    have inj : Injective (mfderiv torusModel torusModel e p) :=
      fun _ _ eq => injA (congrArg (mfderiv torusModel (𝓡 3) b (e p)) eq)
    have surj : Surjective (mfderiv torusModel torusModel e p) :=
      LinearMap.injective_iff_surjective.mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj), rfl⟩
  have inverse := DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
    (K+1) (by omega) e.toOpenPartialHomeomorph (by simpa using smooth.contMDiffOn) (fun p _ => hi p)
  have invSmooth : ContMDiff torusModel torusModel (K+1) e.symm := by
    apply contMDiffOn_univ.mp
    simpa using inverse
  let d : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus := ⟨e.toEquiv, smooth, invSmooth⟩
  refine ⟨k, ⟨d, hmatch, fun f hf => Diffeomorph.ext fun t => ?_⟩, ?_⟩
  · apply (D.reconstructionAtlas.torusInPrime_isEmbedding D.reconstruction k).injective
    exact (hf t).trans (hmatch t).symm
  · rintro l ⟨d', hd', _⟩
    by_contra different
    have one : Torus := (1, 1)
    have equal : D.boundary.torusMap l (d' one) = D.boundary.torusMap k (e one) :=
      D.reconstruction.val.injective ((hd' one).trans (hmatch one).symm)
    exact (D.boundary.torusMap_pairwise_disjoint different).le_bot ⟨⟨_, equal⟩, ⟨_, rfl⟩⟩


open GC.Topology (TorusDecomposition)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature

/-- The cusp metric comparison still measures the two vectors in the *original slice* after
applying its cut-piece reconstruction map. It uses the actual induced cut metric. -/
theorem cusp_metric_in_original_slice {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric gM D i h) {X : Set (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (E : CuspEmbedding (D.component i) h K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    let f := cutPieceMap D i ∘ E.toFun
    |gM.inner (f p) (mfderiv halfCollarModel (𝓡 3) f p v) (mfderiv halfCollarModel (𝓡 3) f p w) -
      E.cusp.metric.inner p v w| ≤
      δ * Real.sqrt (E.cusp.metric.inner p v v) * Real.sqrt (E.cusp.metric.inner p w w) := by
  have hopen : IsOpen cuspDomain := isOpen_lt
    (contMDiff_halfSpaceOneCoordinate.continuous.comp continuous_snd) continuous_const
  have hd := (E.contMDiffOn.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have chain := mfderiv_comp p ((contMDiff_cutPieceMap D i).mdifferentiableAt (by simp)) hd
  dsimp only
  rw [chain]
  change |gM.inner _ (mfderiv _ _ (cutPieceMap D i) _ _) (mfderiv _ _ (cutPieceMap D i) _ _) -
    E.cusp.metric.inner p v w| ≤ _
  rw [← hind]
  exact E.abs_pullback_inner_sub_le hp v w


open GC.LongTime DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

/-- The observed metric before parabolic normalization, on the same connected component. -/
def physicalComponentMetric {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}
    (s : RegularSlice T) (C : ConnectedComponents s.stage.Carrier) :
    SmoothRiemannianMetric (𝓡 3) (s.stage.toClosedOrientedManifold.component C).Carrier :=
  s.metric.restrictOpen (s.stage.toClosedOrientedManifold.componentOpen C)

/-- At the unscaled observation time t the model quadratic form is t times the normalized
cusp metric. The error in the bilinear metric estimate scales by the very same factor. -/
theorem physical_cusp_metric {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}
    (s : RegularSlice T) (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (induced : isInducedCutMetric (s.componentMetric C) D i h)
    {X : Set (D.component i).Carrier} {K : ℕ} {δ : ℝ} (E : CuspEmbedding (D.component i) h K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    let f := cutPieceMap D i ∘ E.toFun
    let d := mfderiv halfCollarModel (𝓡 3) f p
    |(physicalComponentMetric s C).inner (f p) (d v) (d w) - s.time * E.cusp.metric.inner p v w| ≤
      s.time * (δ * Real.sqrt (E.cusp.metric.inner p v v) * Real.sqrt (E.cusp.metric.inner p w w)) := by
  have normalized := cusp_metric_in_original_slice (s.componentMetric C) D i h induced E hp v w
  dsimp only at normalized ⊢
  have scale (x : (s.stage.toClosedOrientedManifold.component C).Carrier) (a b : TangentSpace (𝓡 3) x) :
      (physicalComponentMetric s C).inner x a b = s.time * (s.componentMetric C).inner x a b := by
    have hscale : (s.componentMetric C).inner x a b =
        s.time⁻¹ * (physicalComponentMetric s C).inner x a b := rfl
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ s.positive.ne', one_mul]
  rw [scale, ← mul_sub, abs_mul, abs_of_pos s.positive]
  exact mul_le_mul_of_nonneg_left normalized s.positive.le

#print axioms cusp_rim_is_original_seam
#print axioms cusp_rim_unique_smooth_seam
#print axioms cusp_rim_incompressible
#print axioms graph_rim_incompressible
#print axioms physical_cusp_metric
end RicciFlow.Geometrization.CollapseBoundary

end

section CuspDerivativeScale
set_option autoImplicit false
noncomputable section
open Bundle Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometrization.CuspJetScaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
private theorem model_smul (s : ℕ) (x p : M) (c : ℝ) (a : Tensor0SSpace s I p) :
    tensor0SModelAt s x p (c • a) = c • tensor0SModelAt s x p a := by
  ext slots
  simp only [tensor0SModelAt_apply,smul_apply]

omit [CompleteSpace E] in
private theorem model_step_smul (s : ℕ) (c : ℝ) (D : E →L[ℝ] Tensor0SModel s ℝ E)
    (Γ : E →L[ℝ] E →L[ℝ] E) (A : Tensor0SModel s ℝ E) :
    totalCovDerivTensor0SModelAt s (c • D) Γ (c • A) = c • totalCovDerivTensor0SModelAt s D Γ A := by
  ext slots
  rw [← Fin.cons_self_tail slots]
  simp only [totalCovDeriv_tensor0SModelAt_apply_cons,covariantDeriv_tensor0SModelAt_apply_slots,
    smul_apply,smul_eq_mul]
  rw [mul_sub,Finset.mul_sum]

private theorem cov_step_smul (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : (p : M) → Tensor0SSpace s I p) (c : ℝ) (x : M) :
    metricCovariantDerivative g s (fun p => c • A p) x = c • metricCovariantDerivative g s A x := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s+1)
  let e := trivializationAt (Tensor0SModel (s+1) ℝ E) (fun p : M => Tensor0SSpace (s+1) I p) x
  have wired : tensor0SModelInChart s x (fun p => c • A p) = c • tensor0SModelInChart s x A := by
    funext y
    exact model_smul s x _ c _
  have within : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (Set.mem_range_self _)
  unfold metricCovariantDerivative
  rw [wired,fderivWithin_const_smul_field c within,model_smul,model_step_smul]
  change e.symm x (c • _) = c • e.symm x _
  have hbase : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  rw [← e.symmL_apply (R := ℝ) hbase,← e.symmL_apply (R := ℝ) hbase,map_smul]

/-- A constant change of units leaves the Levi-Civita connection unchanged. Multiplying a
covariant tensor field by the same constant multiplies each iterated derivative by it. -/
theorem jet_scale (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : (p : M) → Tensor0SSpace s I p) (c : ℝ) (hc : 0 < c) (k : ℕ) :
    iteratedMetricCovariantDerivative (scaleMetric c hc g) s (fun p => c • A p) k =
      fun p => c • iteratedMetricCovariantDerivative g s A k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    change metricCovariantDerivative (scaleMetric c hc g) (s+k) _ p = c • metricCovariantDerivative g (s+k) _ p
    rw [ih,cov_step_smul]
    simp only [metricCovariantDerivative,lcConn_scaleMetric]

/-- When lengths multiply by h, the norm of the k-th derivative of a metric difference
multiplies by h to the power −k. This includes the scale-invariant zeroth-order bound. -/
theorem metric_error_jet_scale (g : SmoothRiemannianMetric I M)
    (A : (p : M) → Tensor0SSpace 2 I p) (h : ℝ) (hh : 0 < h) (k : ℕ) (p : M) :
    tensor0SFiberNorm (scaleMetric (h^2) (sq_pos_of_pos hh) g) p (2+k)
      (iteratedMetricCovariantDerivative (scaleMetric (h^2) (sq_pos_of_pos hh) g) 2 (fun z => h^2 • A z) k p) =
    h⁻¹ ^ k * tensor0SFiberNorm g p (2+k) (iteratedMetricCovariantDerivative g 2 A k p) := by
  rw [jet_scale]
  unfold tensor0SFiberNorm
  rw [Geometry.Tensor.sqrt_normSq0S_scaleMetric_sq g h hh, sqrt_normSq0S_smul,abs_of_pos (sq_pos_of_pos hh)]
  have factor : (h⁻¹)^(2+k) * h^2 = (h⁻¹)^k := by
    rw [pow_add]
    field_simp [hh.ne']
  rw [← mul_assoc,factor]

theorem metric_error_jet_time (g : SmoothRiemannianMetric I M)
    (A : (p : M) → Tensor0SSpace 2 I p) (t : ℝ) (ht : 0 < t) (k : ℕ) (p : M) :
    tensor0SFiberNorm (scaleMetric t ht g) p (2+k)
      (iteratedMetricCovariantDerivative (scaleMetric t ht g) 2 (fun z => t • A z) k p) =
    (Real.sqrt t)⁻¹ ^ k * tensor0SFiberNorm g p (2+k) (iteratedMetricCovariantDerivative g 2 A k p) := by
  obtain ⟨h,hh,rfl⟩ : ∃ h : ℝ, 0 < h ∧ h^2 = t := ⟨Real.sqrt t,Real.sqrt_pos.mpr ht,Real.sq_sqrt ht.le⟩
  rw [Real.sqrt_sq hh.le]
  exact metric_error_jet_scale g A h hh k p

#print axioms jet_scale
#print axioms metric_error_jet_scale
end RicciFlow.Geometrization.CuspJetScaling

end
end CuspDerivativeScale

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold GC.Endpoint DifferentialGeometry.Geometry.Collapse
open GC.Topology (TorusDecomposition)
open GC.GraphManifold GC.LongTime DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

section
universe u
namespace RicciFlow.Geometrization.CollapseBoundary

/-- The difference between a metric as measured through f and a reference metric on the cusp
parameter domain. The reference may be its actual time-dependent constant rescaling. -/
noncomputable def reconstructedMetricError {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (f : CuspHalfSpace → M.Carrier)
    (H : SmoothRiemannianMetric halfCollarModel CuspHalfSpace) (p : CuspHalfSpace) :
    Tensor0SSpace 2 halfCollarModel p :=
  ((continuousMultilinearCurryFin1 ℝ (TangentSpace halfCollarModel p) ℝ).symm.toContinuousLinearMap.comp
    (localPullInner gM f p - H.inner p)).uncurryLeft

private theorem reconstructedMetricError_apply {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (f : CuspHalfSpace → M.Carrier)
    (H : SmoothRiemannianMetric halfCollarModel CuspHalfSpace) (p : CuspHalfSpace)
    (v w : TangentSpace halfCollarModel p) :
    reconstructedMetricError gM f H p (vec2 v w) =
      gM.inner (f p) (mfderiv halfCollarModel (𝓡 3) f p v) (mfderiv halfCollarModel (𝓡 3) f p w) - H.inner p v w := by
  rw [← localPullInner_apply (I := halfCollarModel) (J := 𝓡 3) gM f p v w]
  rfl

/-- Every controlled derivative of the pullback metric error, in the physical tH units on
the very same reconstructed collar. At derivative order k its bound is δ/(√t)^k.
The closed rim at height zero is included. -/
theorem physical_cusp_jets {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}
    (s : RegularSlice T) (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (induced : isInducedCutMetric (s.componentMetric C) D i h)
    {X : Set (D.component i).Carrier} {K : ℕ} {δ : ℝ} (E : CuspEmbedding (D.component i) h K δ X)
    (k : ℕ) (hk : k ≤ K) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    let H := scaleMetric s.time s.positive E.cusp.metric
    let A := reconstructedMetricError (physicalComponentMetric s C) (cutPieceMap D i ∘ E.toFun) H
    tensor0SFiberNorm H p (2+k) (iteratedMetricCovariantDerivative H 2 A k p) ≤ (Real.sqrt s.time)⁻¹ ^ k * δ := by
  let H := scaleMetric s.time s.positive E.cusp.metric
  let A := reconstructedMetricError (physicalComponentMetric s C) (cutPieceMap D i ∘ E.toFun) H
  let a := cuspMetricError h E.cusp E.toFun
  have field (z : CuspHalfSpace) (hz : z ∈ cuspDomain) : A z = s.time • a z := by
    apply tensor0SSpace_ext 2 z
    intro slots
    have tuple : slots = vec2 (slots 0) (slots 1) := by
      funext j
      fin_cases j <;> rfl
    let f := cutPieceMap D i ∘ E.toFun
    have ht : MDifferentiableAt halfCollarModel (D.component i).model E.toFun z :=
      (E.contMDiffOn.contMDiffAt (isOpen_lt ((EuclideanSpace.proj 0).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const |>.mem_nhds hz)).mdifferentiableAt (by simp)
    have chain := mfderiv_comp z ((contMDiff_cutPieceMap D i).mdifferentiableAt (by simp)) ht
    have scale (x : (s.stage.toClosedOrientedManifold.component C).Carrier) (v w : TangentSpace (𝓡 3) x) :
        (physicalComponentMetric s C).inner x v w = s.time * (s.componentMetric C).inner x v w := by
      have actual : (s.componentMetric C).inner x v w =
          s.time⁻¹ * (physicalComponentMetric s C).inner x v w := rfl
      rw [actual,← mul_assoc,mul_inv_cancel₀ s.positive.ne',one_mul]
    rw [tuple]
    rw [show A z = reconstructedMetricError (physicalComponentMetric s C) f H z from rfl,reconstructedMetricError_apply]
    rw [smul_apply,smul_eq_mul,show a z = cuspMetricError h E.cusp E.toFun z from rfl,cuspMetricError_apply_vec2]
    rw [scale,show H.inner z (slots 0) (slots 1) = s.time * E.cusp.metric.inner z (slots 0) (slots 1) from rfl]
    rw [show f = cutPieceMap D i ∘ E.toFun from rfl,chain,mul_sub]
    exact congrArg (fun b => s.time * b - s.time * E.cusp.metric.inner z (slots 0) (slots 1)) (induced _ _ _).symm
  let U : Opens CuspHalfSpace := ⟨cuspDomain,isOpen_lt ((EuclideanSpace.proj 0).continuous.comp
    (continuous_subtype_val.comp continuous_snd)) continuous_const⟩
  have hA := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen H U A k ⟨p,hp⟩
  have ha := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen H U (fun z => s.time • a z) k ⟨p,hp⟩
  have onU : (fun z : U => Tensor0SSpace.ofModel (I := halfCollarModel) (x := z) (Tensor0SSpace.toModel (A z.val))) =
      (fun z : U => Tensor0SSpace.ofModel (I := halfCollarModel) (x := z) (Tensor0SSpace.toModel (s.time • a z.val))) := by
    funext z
    rw [field z.val z.property]
  have normeq := CuspJetScaling.metric_error_jet_time E.cusp.metric a s.time s.positive k p
  change tensor0SFiberNorm H p (2+k) (iteratedMetricCovariantDerivative H 2 A k p) ≤ _
  rw [← hA,onU,ha]
  exact normeq.trans_le (mul_le_mul_of_nonneg_left (E.metric_error k hk p hp) (by positivity))

#print axioms physical_cusp_jets
end RicciFlow.Geometrization.CollapseBoundary
end
