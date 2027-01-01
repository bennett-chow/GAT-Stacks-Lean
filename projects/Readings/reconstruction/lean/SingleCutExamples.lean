/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Save beside lakefile.toml in qinz1yang/differential-geometry at revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean SingleCutExamples.lean

The geometric proof of Lemma 15.1 is included from the book's SingleCut.lean.
Its marked gluings adapt GraphManifold/Seifert/MoveSplitSphere.lean (lines 49–138)
and PrimeDecomposition/Irreducible.lean (lines 239–297). The upstream NOTICE
and Apache License, Version 2.0, appear at the end of this file.
-/
import DifferentialGeometry.Topology.ThreeManifold.PairedBallFinite
import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
import DifferentialGeometry.Topology.Manifold.StereographicChart
import DifferentialGeometry.Topology.Manifold.StereographicCylinder
import DifferentialGeometry.Topology.ThreeManifold.PuncturedCapClassification
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedSmoothCutCapTransition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WorldBridges
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CylindricalCoreCapping
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding
import DifferentialGeometry.Topology.Manifold.StereographicClosedBall
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedLaws
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeInvarianceObstruction

/-!
# The equatorial cut and the sphere fiber

Both examples construct a single cut, identify the components containing the marked
cap balls, and apply `reconstruct_single_cut` to the original manifold. Each returns
the two successive diffeomorphisms through its indicated connected sum.

The stereographic equatorial collar and its height calculation adapt
`GraphManifold/Closure/Inhabitants/SphereBalls.lean` (lines 110–130 and 309–375).
The single-tube capping construction adapts `PrimeDecomposition/CutCapExistence.lean`
(lines 385–412). These sources are under `DifferentialGeometry/Topology/ThreeManifold`
at revision `bafefb7ce5ce7e40417641d67e6e95727b7bba1f`.
-/

section

/-!
# Reconstruction across a single sphere

The two ends of the neck are labeled `false` and `true`. The cut record gives
the component containing each cap ball. Reconstructing the original manifold
uses a self-attachment when these labels agree and a gluing of two different
pieces when they differ.
-/

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

/-- In a connected manifold realized as a disjoint union of nonempty manifolds,
the inclusion of the sole fiber is a diffeomorphism. -/
private theorem nonempty_diffeomorph_sigma_fiber_of_connected
    {M : ConnectedClosedOrientedManifold.{u} 3}
    {W : Type u} (X : W → ConnectedClosedOrientedManifold.{u} 3)
    (D : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Σ w, (X w).Carrier)) :
    ∃ w₀ : W, (∀ w, w = w₀) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (X w₀).Carrier) := by
  have : ConnectedSpace (Σ w, (X w).Carrier) :=
    D.toHomeomorph.connectedSpace_iff.mp inferInstance
  obtain ⟨p⟩ := (inferInstance : Nonempty (Σ w, (X w).Carrier))
  have hfst : IsLocallyConstant (Sigma.fst : (Σ w, (X w).Carrier) → W) :=
    isOpen_sigma_fst_preimage
  have hall : ∀ w, w = p.1 := fun w => by
    obtain ⟨x⟩ := (inferInstance : Nonempty (X w).Carrier)
    exact hfst.apply_eq_of_preconnectedSpace ⟨w, x⟩ p
  have hf := isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (M := fun w => (X w).Carrier) (n := ∞) p.1
  have hbij : Function.Bijective (Sigma.mk (β := fun w => (X w).Carrier) p.1) := by
    refine ⟨sigma_mk_injective, ?_⟩
    rintro ⟨w, x⟩
    obtain rfl := hall w
    exact ⟨x, rfl⟩
  exact ⟨p.1, hall, ⟨D.trans (hf.diffeomorphOfBijective hbij).symm⟩⟩

/-- Rejoin the two punctured components at their marked caps. -/
private theorem restore_with_marked_caps
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hsep : E.cutCapVertex a false ≠ E.cutCapVertex a true) :
    let N₁ := E.capped.component (E.cutCapVertex a false)
    let N₂ := E.capped.component (E.cutCapVertex a true)
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (smoothConnectedSum N₁ N₂ (E.capComponentBallChart (a, false))
        (E.capComponentBallChart (a, true))
        boundaryAttachment).toConnectedClosedOrientedManifold.Carrier) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a, t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  -- Use the actual ball charts supplied by the cut on the punctured components.
  let C := fun K =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N ep ch v) := fun v => (C v).toChartedSpace
  obtain ⟨b, hbL, hbR, hd', H, hfirst, hsecond, hu, -, J, hJ⟩ :=
    PairedBallGluing.exists_quotient_homeomorph_merge N ep ch a hd
      (fun e => boundaryAttachment) hsep
  let N' := PairedBallGluing.mergeFactor N ep ch a boundaryAttachment
  let ep' := fun e t => (PairedBallGluing.mergeFlag N ep ch a boundaryAttachment b e t).fst
  let ch' := fun e t => (PairedBallGluing.mergeFlag N ep ch a boundaryAttachment b e t).snd
  let C' := fun v =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd' v).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
  -- Once this pair is joined there are no other necks to restore.
  have : IsEmpty {e : E.tubes.Index // e ≠ a} :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  obtain ⟨Qcharts', hm', hc', hs', D', -⟩ :=
    PairedBallGluing.exists_smooth_quotient_atlas_of_isEmpty N' ep' ch' hd'
      (fun e => boundaryAttachment) C'
  let _ := Qcharts'
  let _ := hm'
  have hbd := PairedBallGluing.pairwise_disjoint_survivorChart_of_mergeFlag N ep ch a
    boundaryAttachment hsep b hd'
  obtain ⟨A, -, hcH, hsH, G, hG⟩ :=
    PairedBallGluing.exists_smooth_distinct_merge_of_factor_representatives N ep ch hd a
      boundaryAttachment hsep b C C' H hfirst hsecond hu hbd hbL hbR
  let _ := A
  have hGc : (fun q => G q) = H := funext hG
  have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamCoreInclusion N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
    simpa only [hGc] using hh
  -- Check the local smooth structure across the joined boundary.
  have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamChart N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
    simpa only [hGc] using hh
  have hrad := PairedBallGluing.merge_homeomorph_radialPoint N ep ch hd a boundaryAttachment
    hsep b H hfirst hsecond hu hbL hbR hd'
  obtain ⟨Qcharts, -, hc, hs, D, -⟩ :=
    PairedBallGluing.exists_smooth_quotient_step_atlas N ep ch hd (fun e => boundaryAttachment) a
      N' ep' ch' hd' H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
  let _ := Qcharts
  -- Identify the smooth gluing with the original manifold recorded by E.
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hc
    (fun e z => hs e ⟨(z, 0), Set.mem_univ _, by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  obtain ⟨w₀, hall, ⟨K⟩⟩ :=
    nonempty_diffeomorph_sigma_fiber_of_connected N' ((U.symm.trans D).trans D')
  obtain rfl := hall none
  exact ⟨K⟩

/-- Restoring the unique neck between two distinct capped components
recovers the original manifold as their connected sum. -/
private theorem restore_at_different_components
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (cut : SphericalCutCapTransition M.toClosedOrientedManifold Q) (neck : cut.tubes.Index)
    [Subsingleton cut.tubes.Index]
    (separates : cut.cutCapVertex neck false ≠ cut.cutCapVertex neck true) :
    let N₁ := cut.capped.component (cut.cutCapVertex neck false)
    let N₂ := cut.capped.component (cut.cutCapVertex neck true)
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum N₁ N₂).Carrier) := by
  intro N₁ N₂
  -- Removing the marked caps and joining along the neck recovers M.
  obtain ⟨restore⟩ := restore_with_marked_caps cut neck separates
  -- Moving the marked balls to the charts used to define N₁ # N₂ preserves the smooth type.
  obtain ⟨changeCharts⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_of_charts
    (cut.capComponentBallChart (neck, false)) (orientedBallChart N₁)
    (cut.capComponentBallChart (neck, true)) (orientedBallChart N₂) boundaryAttachment
  exact ⟨restore.trans changeCharts.val⟩

/-- Joining the two marked caps on one component recovers M with one product summand. -/
private theorem restore_at_same_component
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hloop : E.cutCapVertex a false = E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (E.capped.component (E.cutCapVertex a false))
        sphereTwoTimesCircleLift).Carrier) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a, t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  let C := fun K =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N ep ch v) := fun v => (C v).toChartedSpace
  obtain ⟨S, F, b, hb, hd', H, hfirst, hu, -, J, hJ⟩ :=
    PairedBallGluing.exists_quotient_homeomorph_loop N ep ch a hloop.symm hd
      (fun _ => boundaryAttachment) rfl
  let N' := PairedBallGluing.loopFactor N ep a
  let ep' := fun e t => (PairedBallGluing.loopFlag N ep ch a b e t).fst
  let ch' := fun e t => (PairedBallGluing.loopFlag N ep ch a b e t).snd
  let C' := fun v =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd' v).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
  have : IsEmpty {e : E.tubes.Index // e ≠ a} :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  obtain ⟨Qcharts', hm', hc', hs', D', -⟩ :=
    PairedBallGluing.exists_smooth_quotient_atlas_of_isEmpty N' ep' ch' hd'
      (fun _ => boundaryAttachment) C'
  let _ := Qcharts'
  let _ := hm'
  obtain ⟨A, -, hcH, hsH, G, hG⟩ :=
    PairedBallGluing.exists_loop_smooth_atlas_of_factor_representatives N ep ch a hloop.symm
      hd S F b hb C C' H hfirst hu
  let _ := A
  have hGc : (fun q => G q) = H := funext hG
  have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamCoreInclusion N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
    simpa only [hGc] using hh
  have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamChart N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
    simpa only [hGc] using hh
  have hrad := PairedBallGluing.loop_homeomorph_radialPoint N ep ch a hloop.symm hd
    S F b hb H hfirst hu hd'
  obtain ⟨Qcharts, -, hc, hs, D, -⟩ :=
    PairedBallGluing.exists_smooth_quotient_step_atlas N ep ch hd (fun _ => boundaryAttachment) a
      N' ep' ch' hd' H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
  let _ := Qcharts
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hc
    (fun e z => hs e ⟨(z, 0), Set.mem_univ _, by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  obtain ⟨w₀, hall, ⟨K⟩⟩ :=
    nonempty_diffeomorph_sigma_fiber_of_connected N' ((U.symm.trans D).trans D')
  obtain rfl := hall none
  exact ⟨K⟩

open scoped Classical in
/-- Restoring the unique neck of a cut gives the connected sum determined by
the components containing its two cap balls. -/
theorem reconstruct_single_cut
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (cut : SphericalCutCapTransition M.toClosedOrientedManifold Q) (neck : cut.tubes.Index)
    [Subsingleton cut.tubes.Index] :
    let left := cut.cutCapVertex neck false
    let right := cut.cutCapVertex neck true
    let N := cut.capped.component
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (if left = right then connectedSum (N left) sphereTwoTimesCircleLift
       else connectedSum (N left) (N right)).Carrier) := by
  intro left right N
  by_cases h : left = right
  · rw [ite_eq_left h]
    exact restore_at_same_component cut neck h
  · rw [ite_eq_right h]
    exact restore_at_different_components cut neck h

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SingleCutExamples

universe u

private theorem cut_of_buffered_smoothOrientation {X : Type u} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [CompactSpace X] (o : Topology.Manifold.SmoothOrientation (𝓡 3) X)
    (f : bufferedCylinder (1 / 2) → X) (hf : _root_.Topology.IsOpenEmbedding f)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f) :
    ∃ (Q : ClosedOrientedManifold.{u} 3)
      (cut : SphericalCutCapTransition
        (OrientedThreeStage.ofSmoothOrientation X o).toClosedOrientedManifold Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
        ∀ p, cut.tubes.tube neck p = originalTubularMap (by norm_num) (by norm_num) f p := by
  classical
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Nonempty X :=
    ⟨originalTubularMap (by norm_num) (by norm_num) f (z, ⟨0, by norm_num, by norm_num⟩)⟩
  let family := fun _ : Unit => f
  have disjoint : Pairwise fun i j => Disjoint (range (family i)) (range (family j)) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  obtain ⟨oQ, oRet, oDisc, A, B, att, hboundary, -, -, Y, hY, hrev⟩ :=
    exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps
      (δ := fun _ => (1 / 2 : ℝ)) (L := 1) one_pos (fun _ => by norm_num) (fun _ => by norm_num)
      family (fun _ => hf) disjoint (fun _ => hs) Set.univ o (Or.inl ⟨()⟩)
  cases Y
  dsimp only at hY
  subst hY
  let cut := SphericalCutCapTransition.ofSmoothCutCapTransition _
    (SmoothCutCapTransition.toSmoothCutCapCompletion _ hrev)
  exact ⟨_, cut, (), inferInstanceAs (Subsingleton Unit), fun _ => rfl⟩

/-- Cap the two ends of the given sphere collar, keeping its parametrized tube. -/
theorem cut_of_buffered_chart (M : ClosedOrientedManifold.{u} 3)
    (f : bufferedCylinder (1 / 2) → M.Carrier) (hf : _root_.Topology.IsOpenEmbedding f)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f) :
    ∃ (Q : ClosedOrientedManifold.{u} 3) (cut : SphericalCutCapTransition M Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
        ∀ p, cut.tubes.tube neck p = originalTubularMap (by norm_num) (by norm_num) f p := by
  revert f
  let P := OrientedThreeStage.ofClosedOrientedManifold M
  have h := congrArg OrientedThreeStage.toClosedOrientedManifold
    (OrientedThreeStage.ofSmoothOrientation_smoothOrientation P)
  have hM := h.trans (OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold M)
  rw [← hM]
  exact fun f hf hs => cut_of_buffered_smoothOrientation _ f hf hs
end DifferentialGeometry.Topology.SingleCutExamples

noncomputable section
namespace DifferentialGeometry.Topology.SingleCutExamples

open DifferentialGeometry.Topology.Manifold Metric
open scoped InnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)

private def pole : Metric.sphere (0 : E4) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

private def centerEquator : (S2 × ℝ) ≃ₘ⟮IC, IC⟯ (S2 × ℝ) where
  toFun q := (q.1, Real.log 2 + q.2)
  invFun q := (q.1, q.2 - Real.log 2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)

private def equatorChart (q : bufferedCylinder (1 / 2)) : standardThreeSphere.Carrier :=
  stereographicCylinderMap pole (centerEquator q.val)

private theorem equatorChart_open : _root_.Topology.IsOpenEmbedding equatorChart :=
  (stereographicCylinderMap_isOpenEmbedding pole).comp
    (centerEquator.toHomeomorph.isOpenEmbedding.comp
      (bufferedCylinder (1 / 2)).isOpen.isOpenEmbedding_subtypeVal)

private theorem equatorChart_smooth : IsLocalDiffeomorph IC (𝓡 3) ∞ equatorChart := by
  exact isLocalDiffeomorph_comp (stereographicCylinderMap_isLocalDiffeomorph pole)
    (isLocalDiffeomorph_comp centerEquator.isLocalDiffeomorph
      (isLocalDiffeomorph_subtype_val (bufferedCylinder (1 / 2))))

-- The inverse stereographic map at Euclidean radius two has height zero.
private theorem stereo_height (x : E3) :
    (((stereographic' 3 pole).symm x).val : E4) 0 =
      (‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere pole)).repr
  have ho : inner ℝ (pole : E4) (U.symm x : E4) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm x).property
  have hn : ‖(U.symm x : E4)‖ = ‖x‖ := U.symm.norm_map x
  have hh (y : E4) : inner ℝ (pole : E4) y = y 0 := by
    simp [pole, EuclideanSpace.inner_single_left]
  rw [← hh, stereographic'_symm_apply]
  change inner ℝ (pole : E4)
    ((‖(U.symm x : E4)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm x : E4) +
      (‖(U.symm x : E4)‖ ^ 2 + 4)⁻¹ •
        (‖(U.symm x : E4)‖ ^ 2 - 4) • pole.val) = _
  rw [hn]
  simp only [inner_add_right, inner_smul_right, ho, mul_zero, zero_add]
  have hp : inner ℝ (pole : E4) pole = 1 := by simp [pole]
  rw [hp, mul_one]

private theorem equator_range :
    range (fun z : S2 => (stereographic' 3 pole).symm ((2 : ℝ) • z.val)) =
      {p : standardThreeSphere.Carrier | p.val 0 = 0} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    change (((stereographic' 3 pole).symm ((2 : ℝ) • z.val)).val : E4) 0 = 0
    rw [stereo_height, norm_smul, norm_eq_of_mem_sphere z]
    norm_num
  · intro h
    change p.val 0 = 0 at h
    have hp : p ≠ pole := by
      intro he
      subst p
      norm_num [pole] at h
    let x := stereographic' 3 pole p
    have hx : (stereographic' 3 pole).symm x = p :=
      (stereographic' 3 pole).left_inv
        (by rw [stereographic'_source]; exact hp)
    rw [← hx, stereo_height] at h
    have hpos : 0 < (‖x‖ ^ 2 + 4)⁻¹ := inv_pos.mpr (by positivity)
    have hsq : ‖x‖ ^ 2 - 4 = 0 := (mul_eq_zero.mp h).resolve_left hpos.ne'
    have hnorm : ‖x‖ = 2 := by nlinarith [norm_nonneg x]
    refine ⟨⟨(2 : ℝ)⁻¹ • x, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · rw [norm_smul, hnorm]
      norm_num
    · change (stereographic' 3 pole).symm ((2 : ℝ) • (2 : ℝ)⁻¹ • x) = p
      rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hx

/-- The negative end of the collar bounds a round stereographic ball.
Its closed ball misses the removed open band, so capping that side gives
a Poincaré-standard piece by the ball-side capping theorem. -/
private theorem lower_cap_standard {Q : ClosedOrientedManifold 3}
    (cut : SphericalCutCapTransition standardThreeSphere.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index)
    (htube : ∀ p, cut.tubes.tube neck p =
      originalTubularMap (by norm_num) (by norm_num) equatorChart p) :
    isPoincareStandard (cut.capped.component (cut.cutCapVertex neck false)).Carrier := by
  let r := Real.exp (Real.log 2 + (-1))
  have hr : 0 < r := Real.exp_pos _
  let scale : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.smulOfNeZero ℝ E3 r hr.ne').toContinuousLinearEquiv
  let f : E3 → Metric.sphere (0 : E4) 1 := (stereographic' 3 pole).symm ∘ scale
  have localF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    isLocalDiffeomorph_comp (stereographicInverse_isLocalDiffeomorph pole)
      scale.toDiffeomorph.isLocalDiffeomorph
  have hinj : Injective f :=
    ((stereographic' 3 pole).symm.isOpenEmbedding (by simp)).injective.comp scale.injective
  obtain ⟨A, hsrc, -, hagree⟩ :=
    (localF.isLocalDiffeomorphOn univ).exists_partialDiffeomorph_of_injOn
      isOpen_univ univ_nonempty hinj.injOn
  have hA (x : E3) : A x = (stereographic' 3 pole).symm (r • x) := congrFun hagree x
  have hfront : A '' sphere (0 : E3) 1 = range (cut.tubes.boundarySphere (neck, false)) := by
    have hboundary (z : S2) : cut.tubes.boundarySphere (neck, false) z = A z.val := by
      change cut.tubes.tube neck (z, _) = A z.val
      rw [htube, hA]
      rfl
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hboundary ⟨x, hx⟩⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, (hboundary z).symm⟩
  have hdis : Disjoint (A '' closedBall (0 : E3) 1) (cut.tubes.removedBand neck) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨⟨z, t⟩, ht, he⟩
    have hball : ‖stereographic' 3 pole (A x)‖ ≤ r := by
      rw [hA, (stereographic' 3 pole).right_inv (by simp), norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hr.le).trans_eq (mul_one _)
    rw [htube] at he
    change stereographicCylinderMap pole (z, Real.log 2 + (t : ℝ)) = A x at he
    rw [← he, stereographicCylinderMap_coordinate_norm] at hball
    have htlow : (-1 : ℝ) < t.val := ht.1
    have hlt : r < Real.exp (Real.log 2 + t.val) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact (not_lt_of_ge hball) hlt
  exact cut.capping.isPoincareStandard_component_of_ball_cutting_side A
    (by rw [hsrc]; exact subset_univ _) (neck, false) hfront hdis _

/-- A single geometric cut of the standard sphere has the actual equator as
its middle sphere. -/
theorem exists_equatorial_cut :
    ∃ (Q : ClosedOrientedManifold 3)
      (cut : SphericalCutCapTransition standardThreeSphere.toClosedOrientedManifold Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
        range (fun z => cut.tubes.tube neck (z, ⟨0, by norm_num, by norm_num⟩)) =
          {p : standardThreeSphere.Carrier | p.val 0 = 0} ∧
        isPoincareStandard (cut.capped.component (cut.cutCapVertex neck false)).Carrier := by
  obtain ⟨Q, cut, neck, unique, htube⟩ :=
    cut_of_buffered_chart standardThreeSphere.toClosedOrientedManifold
      equatorChart equatorChart_open equatorChart_smooth
  refine ⟨Q, cut, neck, unique, ?_, lower_cap_standard cut neck htube⟩
  rw [← equator_range]
  apply congrArg Set.range
  funext z
  rw [htube]
  change (stereographic' 3 pole).symm (Real.exp (Real.log 2 + 0) • (z : E3)) = _
  rw [add_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end DifferentialGeometry.Topology.SingleCutExamples

end

end

section

open Set Function Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SingleCutExamples

private abbrev CircleSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev SectionSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev Line := EuclideanSpace ℝ (Fin 1)
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

private noncomputable def lineCoord : Line ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem norm_lineCoord_symm (t : ℝ) : ‖lineCoord.symm t‖ = |t| := by
  have h : lineCoord.symm t = EuclideanSpace.single (0 : Fin 1) t := by
    ext i
    fin_cases i
    simp [lineCoord]
  rw [h]
  exact (PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 t).trans (Real.norm_eq_abs t)

/-- The interval coordinate parametrizes the circle away from the antipode of p. -/
private noncomputable def fiberChart (p : CircleSphere) (w : bufferedCylinder (1 / 2)) :
    sphereTwoTimesCircleLift.Carrier :=
  sphereTwoTimesCircleModelCopy.equiv
    (w.val.1, (stereographic' 1 (-p)).symm (lineCoord.symm w.val.2))

private theorem productArc_local {g : ℝ → CircleSphere} (hc : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ g) :
  IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
    (fun z : SectionSphere × ℝ => (z.1,g z.2)) := by
  rintro ⟨x,t⟩
  obtain ⟨e, ht, he⟩ := hc t
  let d := (Diffeomorph.refl (𝓡 2) SectionSphere ∞).toPartialDiffeomorph
  let pair : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1))
      (SectionSphere × ℝ) SphereTwoTimesCircle ∞ := {
    toPartialEquiv := d.toPartialEquiv.prod e.toPartialEquiv
    open_source := d.open_source.prod e.open_source
    open_target := d.open_target.prod e.open_target
    contMDiffOn_toFun := d.contMDiffOn_toFun.prodMap e.contMDiffOn_toFun
    contMDiffOn_invFun := d.contMDiffOn_invFun.prodMap e.contMDiffOn_invFun }
  exact ⟨pair, ⟨mem_univ _, ht⟩, fun _ hz => Prod.ext rfl (he hz.2)⟩

private theorem fiberChart_local (p : CircleSphere) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (fiberChart p) := by
  have hc := isLocalDiffeomorph_comp
    (Manifold.stereographicInverse_isLocalDiffeomorph (n := 1) (-p))
    (lineCoord.symm.toDiffeomorph.isLocalDiffeomorph)
  exact isLocalDiffeomorph_comp sphereTwoTimesCircleModelCopy.equiv.isLocalDiffeomorph
    (isLocalDiffeomorph_comp (productArc_local hc)
      (isLocalDiffeomorph_subtype_val (bufferedCylinder (1 / 2))))

private theorem fiberChart_open (p : CircleSphere) :
    _root_.Topology.IsOpenEmbedding (fiberChart p) := by
  have hc := ((stereographic' 1 (-p)).symm.isOpenEmbedding (by simp)).injective
  refine _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (fiberChart_local p).contMDiff.continuous ?_ (fiberChart_local p).isOpenMap
  intro x y h
  have hxy := sphereTwoTimesCircleModelCopy.equiv.injective h
  exact Subtype.ext (Prod.ext (congrArg (fun z : SphereTwoTimesCircle => z.1) hxy)
    (lineCoord.symm.injective (hc (congrArg Prod.snd hxy))))

private noncomputable def keptArc (p : CircleSphere) : Set CircleSphere :=
  ((stereographic' 1 (-p)).symm '' Metric.ball (0 : Line) 1)ᶜ

/-- The complementary closed arc is parametrized in the opposite stereographic chart. -/
private noncomputable def retainedCircle (p : CircleSphere) (t : ℝ) : CircleSphere :=
  -(stereographic' 1 (-p)).symm (lineCoord.symm (8 * t - 4))

private theorem retainedCircle_image (p : CircleSphere) :
    retainedCircle p '' Icc (0 : ℝ) 1 = keptArc p := by
  unfold keptArc
  rw [← Manifold.antipodal_image_stereographic_symm_closedBall (n := 1) (-p)
    (by norm_num : (0 : ℝ) < 1)]
  ext x
  constructor
  · rintro ⟨t, ⟨h₀,h₁⟩, rfl⟩
    refine ⟨_, ⟨lineCoord.symm (8 * t - 4), ?_, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_lineCoord_symm, abs_le]
    constructor <;> linarith
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h := mem_closedBall_zero_iff.mp hv
    rw [← lineCoord.symm_apply_apply v, norm_lineCoord_symm, abs_le] at h
    refine ⟨(lineCoord v + 4) / 8, ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
    unfold retainedCircle
    rw [show 8 * ((lineCoord v + 4) / 8) - 4 = lineCoord v by ring,
      lineCoord.symm_apply_apply]

private theorem retainedCircle_endpoint (p : CircleSphere) (side : Bool) :
    retainedCircle p (if side then 1 else 0) =
      (stereographic' 1 (-p)).symm (lineCoord.symm (if side then -1 else 1)) := by
  let t : ℝ := if side then -1 else 1
  have ht : |t| = 1 := by cases side <;> norm_num [t]
  have hnorm : ‖lineCoord.symm t‖ = 1 := (norm_lineCoord_symm t).trans ht
  have hne : lineCoord.symm t ≠ 0 := fun h => by simp [h] at hnorm
  have h := Manifold.stereographicInverse_antipodal (-p) (lineCoord.symm t) hne
  rw [hnorm] at h
  simp only [one_pow, div_one] at h
  have harg : lineCoord.symm (8 * (if side then 1 else 0) - 4) = (-4 : ℝ) • lineCoord.symm t := by
    rw [← map_smul]
    congr 1
    cases side <;> norm_num [t]
  change -((stereographic' 1 (-p)).symm _) = _
  rw [harg, h, neg_neg]


private theorem keptArc_param (p : CircleSphere) :
    (fun t : ℝ => -(stereographic' 1 (-p)).symm (lineCoord.symm (8 * t - 4))) ''
      Icc (0 : ℝ) 1 = keptArc p := retainedCircle_image p

private theorem keptArc_zero (p : CircleSphere) :
    -(stereographic' 1 (-p)).symm (lineCoord.symm (8 * (0 : ℝ) - 4)) =
      (stereographic' 1 (-p)).symm (lineCoord.symm 1) :=
  retainedCircle_endpoint p false

private theorem keptArc_one (p : CircleSphere) :
    -(stereographic' 1 (-p)).symm (lineCoord.symm (8 * (1 : ℝ) - 4)) =
      (stereographic' 1 (-p)).symm (lineCoord.symm (-1)) :=
  retainedCircle_endpoint p true

private theorem keptArc_preconnected (p : CircleSphere) : IsPreconnected (keptArc p) := by
  unfold keptArc
  rw [← Manifold.antipodal_image_stereographic_symm_closedBall (n := 1) (-p)
    (by norm_num : 0 < (1 : ℝ))]
  have h := (convex_closedBall (0 : Line) (4 / 1 : ℝ)).isPreconnected
  exact (h.image _
    (((stereographic' 1 (-p)).symm.isOpenEmbedding (by simp)).continuous.continuousOn)).image _
    (continuous_subtype_val.neg.subtype_mk _).continuousOn

private theorem core_fiber
    (p : CircleSphere) {Q : ClosedOrientedManifold 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (tube_spec : ∀ y, cut.tubes.tube neck y =
      originalTubularMap (by norm_num) (by norm_num) (fiberChart p) y) :
    cut.tubes.core = sphereTwoTimesCircleModelCopy.equiv ''
      ((univ : Set SectionSphere) ×ˢ keptArc p) := by
  ext x
  let d := sphereTwoTimesCircleModelCopy.equiv
  change (¬ x ∈ ⋃ a, cut.tubes.removedBand a) ↔ x ∈ d '' ((univ : Set SectionSphere) ×ˢ keptArc p)
  refine Iff.trans (b := (d.symm x).1 ∈ (univ : Set SectionSphere) ∧ (d.symm x).2 ∈ keptArc p) ?_ ?_
  swap
  · exact (mem_image_iff_of_inverse (f := fun v : SphereTwoTimesCircle => d v)
      (g := fun w : sphereTwoTimesCircleLift.Carrier => d.symm w)
      (s := (univ : Set SectionSphere) ×ˢ keptArc p) (b := x) d.left_inv d.right_inv).symm
  simp only [mem_univ, true_and, mem_iUnion]
  constructor
  · intro hx hbad
    obtain ⟨v, hv, hvs⟩ := hbad
    have hcoord : |lineCoord v| < 1 := by
      rw [← norm_lineCoord_symm, ContinuousLinearEquiv.symm_apply_apply]
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hvv := abs_lt.mp hcoord
    let y : SectionSphere × Icc (-2 : ℝ) 2 :=
      ((d.symm x).1, ⟨lineCoord v, by constructor <;> linarith [hvv.1, hvv.2]⟩)
    refine hx ⟨neck, y, hvv, ?_⟩
    rw [tube_spec]
    change d ((d.symm x).1, (stereographic' 1 (-p)).symm (lineCoord.symm (lineCoord v))) = x
    rw [lineCoord.symm_apply_apply, hvs]
    exact d.apply_symm_apply x
  · intro hx hbad
    obtain ⟨i, y, hr, hy⟩ := hbad
    obtain rfl := Subsingleton.elim i neck
    rw [tube_spec] at hy
    change d (y.1, (stereographic' 1 (-p)).symm (lineCoord.symm y.2.1)) = x at hy
    apply hx
    refine ⟨lineCoord.symm y.2.val, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_lineCoord_symm]
      exact abs_lt.mpr hr
    · exact congrArg Prod.snd (d.toEquiv.eq_symm_apply.mpr hy)

private theorem fiber_core_preconnected
    (p : CircleSphere) {Q : ClosedOrientedManifold 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (tube_spec : ∀ y, cut.tubes.tube neck y =
      originalTubularMap (by norm_num) (by norm_num) (fiberChart p) y) :
    IsPreconnected cut.tubes.core := by
  let : ConnectedSpace SectionSphere := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num))
  have hS : IsPreconnected (univ : Set SectionSphere) := isPreconnected_univ
  rw [core_fiber p cut neck tube_spec]
  exact (hS.prod (keptArc_preconnected p)).image _
    sphereTwoTimesCircleModelCopy.equiv.continuous.continuousOn

private theorem fiber_same
    (p : CircleSphere) {Q : ClosedOrientedManifold 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (tube_spec : ∀ y, cut.tubes.tube neck y =
      originalTubularMap (by norm_num) (by norm_num) (fiberChart p) y) :
    cut.cutCapVertex neck false = cut.cutCapVertex neck true := by
  let := Subtype.preconnectedSpace (fiber_core_preconnected p cut neck tube_spec)
  have h := isPreconnected_range cut.capping.coreInclusion.continuous
  exact ConnectedComponents.coe_eq_coe'.mpr (h.subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩)

private noncomputable def affineArcParam : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := 8 * t - 4
  invFun t := (t + 4) / 8
  left_inv := by intro t; ring
  right_inv := by intro t; ring
  contMDiff_toFun := (contMDiff_const.mul contMDiff_id).sub contMDiff_const
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => (t + 4) / 8)
    simp only [div_eq_mul_inv]
    exact (contMDiff_id.add contMDiff_const).mul contMDiff_const

/-- Traverse the complementary circle arc, beginning and ending on the two cut faces. -/
private noncomputable def complementaryCylinder (p : CircleSphere) (v : SectionSphere × ℝ) :
    sphereTwoTimesCircleLift.Carrier :=
  sphereTwoTimesCircleModelCopy.equiv
    (v.1, -(stereographic' 1 (-p)).symm (lineCoord.symm (8 * v.2 - 4)))

private theorem cylinder_local (p : CircleSphere) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (complementaryCylinder p) := by
  apply isLocalDiffeomorph_comp sphereTwoTimesCircleModelCopy.equiv.isLocalDiffeomorph
  apply productArc_local (g := fun t => -(stereographic' 1 (-p)).symm (lineCoord.symm (8*t-4)))
  exact isLocalDiffeomorph_comp Manifold.sphereAntipodalDiffeomorph.isLocalDiffeomorph
    (isLocalDiffeomorph_comp (Manifold.stereographicInverse_isLocalDiffeomorph (n := 1) (-p))
      (isLocalDiffeomorph_comp lineCoord.symm.toDiffeomorph.isLocalDiffeomorph
        affineArcParam.isLocalDiffeomorph))

private theorem cylinder_injective (p : CircleSphere) : Injective (complementaryCylinder p) := by
  intro x y h
  have e := sphereTwoTimesCircleModelCopy.equiv.injective h
  have ex := congrArg (fun z : SphereTwoTimesCircle => z.1) e
  have ey := congrArg (fun z : SphereTwoTimesCircle => z.2) e
  have hc := ((stereographic' 1 (-p)).symm.isOpenEmbedding (by simp)).injective
  exact Prod.ext ex (affineArcParam.injective (lineCoord.symm.injective (hc (neg_injective ey))))

private theorem fiber_standard
    (p : CircleSphere) {Q : ClosedOrientedManifold 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (tube_spec : ∀ y, cut.tubes.tube neck y =
      originalTubularMap (by norm_num) (by norm_num) (fiberChart p) y) :
    isPoincareStandard (cut.capped.component (cut.cutCapVertex neck false)).Carrier := by
  classical
  let x := cut.tubes.coreBoundarySphere (neck,false) sphereBasePoint
  let : PreconnectedSpace cut.tubes.core :=
    Subtype.preconnectedSpace (fiber_core_preconnected p cut neck tube_spec)
  let U := partialDiffeomorphOfInjectiveLocalDiffeomorph (complementaryCylinder p)
    (cylinder_local p) (cylinder_injective p)
  have hU : (univ : Set SectionSphere) ×ˢ Icc (0 : ℝ) 1 ⊆ U.source := by
    rw [partialDiffeomorphOfInjectiveLocalDiffeomorph_source]
    exact subset_univ _
  have hcore : U '' ((univ : Set SectionSphere) ×ˢ Icc (0 : ℝ) 1) =
      Subtype.val '' connectedComponent x := by
    have whole : connectedComponent x = univ :=
      eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ x))
    rw [whole, image_univ, Subtype.range_coe, core_fiber p cut neck tube_spec]
    let g : ℝ → CircleSphere := fun t => -(stereographic' 1 (-p)).symm (lineCoord.symm (8*t-4))
    change (sphereTwoTimesCircleModelCopy.equiv ∘ Prod.map id g) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id]
    exact congrArg (fun a => sphereTwoTimesCircleModelCopy.equiv ''
      ((univ : Set SectionSphere) ×ˢ a))
      (keptArc_param p)
  apply cut.capping.isPoincareStandard_component_of_cylindrical_core_boundary_ranges
    x U hU hcore (neck,true) (neck,false)
  · apply congrArg Set.range
    funext z
    change complementaryCylinder p (z,0) = cut.tubes.tube neck _
    rw [tube_spec]
    change sphereTwoTimesCircleModelCopy.equiv (z, _) =
      sphereTwoTimesCircleModelCopy.equiv (z, (stereographic' 1 (-p)).symm (lineCoord.symm 1))
    exact congrArg (fun y => sphereTwoTimesCircleModelCopy.equiv (z,y)) (keptArc_zero p)
  · apply congrArg Set.range
    funext z
    change complementaryCylinder p (z,1) = cut.tubes.tube neck _
    rw [tube_spec]
    change sphereTwoTimesCircleModelCopy.equiv (z, _) =
      sphereTwoTimesCircleModelCopy.equiv (z, (stereographic' 1 (-p)).symm (lineCoord.symm (-1)))
    exact congrArg (fun y => sphereTwoTimesCircleModelCopy.equiv (z,y)) (keptArc_one p)
  · rintro ⟨a,side⟩ _
    obtain rfl := Subsingleton.elim a neck
    cases side <;> simp

/-- Cutting the literal sphere fiber over p leaves its two caps in the same component. -/
theorem exists_fiber_cut (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ (Q : ClosedOrientedManifold 3)
      (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
      (∀ z, cut.tubes.tube neck (z, ⟨0, by norm_num, by norm_num⟩) =
        sphereTwoTimesCircleModelCopy.equiv (z, p)) ∧
      cut.cutCapVertex neck false = cut.cutCapVertex neck true ∧
      isPoincareStandard (cut.capped.component (cut.cutCapVertex neck false)).Carrier := by
  obtain ⟨Q, cut, neck, unique, tube_spec⟩ := cut_of_buffered_chart
    sphereTwoTimesCircleLift.toClosedOrientedManifold (fiberChart p)
    (fiberChart_open p) (fiberChart_local p)
  let : Subsingleton cut.tubes.Index := unique
  refine ⟨Q, cut, neck, unique, ?_, fiber_same p cut neck tube_spec,
    fiber_standard p cut neck tube_spec⟩
  intro z
  rw [tube_spec]
  change sphereTwoTimesCircleModelCopy.equiv
    (z, (stereographic' 1 (-p)).symm (lineCoord.symm 0)) = _
  simp [Manifold.stereographic_symm_zero]

end DifferentialGeometry.Topology.SingleCutExamples

end

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

/-- A loop neck in the simply connected sphere would leave a sphere-times-circle factor. -/
theorem sphere_cut_has_distinct_ends
    {Q : ClosedOrientedManifold.{0} 3}
    (cut : SphericalCutCapTransition standardThreeSphere.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index] :
    cut.cutCapVertex neck false ≠ cut.cutCapVertex neck true := by
  classical
  intro same
  have h := cut.reconstruct_single_cut neck
  dsimp only at h
  rw [ite_eq_left same] at h
  let N := cut.capped.component (cut.cutCapVertex neck false)
  have simplyConnected : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  have hsum : SimplyConnectedSpace (finiteConnectedSum [N, sphereTwoTimesCircleLift]).Carrier :=
    h.some.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp simplyConnected
  exact not_simplyConnectedSpace_sphereTwoTimesCircleLift
    ((simplyConnectedSpace_finiteConnectedSum_iff [N, sphereTwoTimesCircleLift]).mp
      hsum _ (by simp))

private theorem productGroupCommutative (p : sphereTwoTimesCircleLift.Carrier)
    (a b : FundamentalGroup sphereTwoTimesCircleLift.Carrier p) : a * b = b * a := by
  let d := sphereTwoTimesCircleModelCopy.equiv.symm
  let e :=
    (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv p (d p) rfl).trans
    (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (d p)).some
  apply e.injective
  exact (e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm)

/-- If a one-neck cut of the sphere product is a loop, its capped piece is simply connected. -/
theorem product_cut_capped_component_simplyConnected
    {Q : ClosedOrientedManifold.{0} 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (same : cut.cutCapVertex neck false = cut.cutCapVertex neck true) :
    SimplyConnectedSpace (cut.capped.component (cut.cutCapVertex neck false)).Carrier := by
  classical
  let N := cut.capped.component (cut.cutCapVertex neck false)
  let P := sphereTwoTimesCircleLift
  have h := cut.reconstruct_single_cut neck
  dsimp only at h
  rw [ite_eq_left same] at h
  let d := h.some
  let p := chosenPoint P
  let e :=
    (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv p (d p) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (d p) (chosenPoint (connectedSum N P))).trans
      (fundamentalGroup_connectedSum_freeProduct N P).some)
  have comm : ∀ x y : Monoid.Coprod (FundamentalGroup N.Carrier (chosenPoint N))
      (FundamentalGroup P.Carrier (chosenPoint P)), x * y = y * x := by
    intro x y
    apply e.symm.injective
    simpa only [map_mul] using productGroupCommutative p (e.symm x) (e.symm y)
  rcases GC.Group.subsingleton_factor_of_commutative_coprod _ _ comm with hN | hP
  · exact (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      N.Carrier (chosenPoint N)).mpr hN
  · exact False.elim (not_simplyConnectedSpace_sphereTwoTimesCircleLift
      ((VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
        P.Carrier (chosenPoint P)).mpr hP))

/-- For a simply connected capped component with a standard presentation,
the elementary classification of that presentation recognizes the oriented three-sphere. -/
private theorem cap_sphere_of_standard (N : ConnectedClosedOrientedManifold.{0} 3)
    [SimplyConnectedSpace N.Carrier] (standard : isPoincareStandard N.Carrier) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      N.toClosedOrientedManifold standardThreeSphereLift.{0}.toClosedOrientedManifold) :=
  nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph N
    (exists_diffeomorph_standardThreeSphere_of_isPoincareStandard standard)

/-- The capped ball side of a separating sphere in the round three-sphere
identifies both pieces: remove its sphere summand from the reconstruction to recover the other. -/
theorem sphere_caps_of_one_standard_side
    {Q : ClosedOrientedManifold.{0} 3}
    (cut : SphericalCutCapTransition standardThreeSphere.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index] (ballSide : Bool)
    (standard : isPoincareStandard
      (cut.capped.component (cut.cutCapVertex neck ballSide)).Carrier) :
    ∀ side : Bool, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (cut.capped.component (cut.cutCapVertex neck side)).toClosedOrientedManifold
      standardThreeSphereLift.{0}.toClosedOrientedManifold) := by
  classical
  let N := fun s => cut.capped.component (cut.cutCapVertex neck s)
  let : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  let : SimplyConnectedSpace (N ballSide).Carrier := cut.simplyConnectedSpace_capComponent _
  obtain ⟨ball⟩ := cap_sphere_of_standard (N ballSide) standard
  have h := cut.reconstruct_single_cut neck
  dsimp only at h
  rw [ite_eq_right (cut.sphere_cut_has_distinct_ends neck)] at h
  obtain ⟨restore⟩ := h
  cases ballSide with
  | false =>
    obtain ⟨changeCap⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
      (M := N false) (M' := standardThreeSphereLift.{0}) (N := N true) (N' := N true)
      ball (ClosedOrientedManifold.OrientedDiffeomorph.refl _)
    obtain ⟨unit⟩ := connectedSum_sphere_left (N true)
    have rightSphere := ((restore.trans changeCap.val).trans unit.val).symm.trans
      standardThreeSphereLiftDiffeomorph
    intro side
    cases side
    · exact ⟨ball⟩
    · exact nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph (N true) ⟨rightSphere⟩
  | true =>
    obtain ⟨changeCap⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
      (M := N false) (M' := N false) (N := N true) (N' := standardThreeSphereLift.{0})
      (ClosedOrientedManifold.OrientedDiffeomorph.refl _) ball
    obtain ⟨unit⟩ := connectedSum_sphere_right (N false)
    have leftSphere := ((restore.trans changeCap.val).trans unit.val).symm.trans
      standardThreeSphereLiftDiffeomorph
    intro side
    cases side
    · exact nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph (N false) ⟨leftSphere⟩
    · exact ⟨ball⟩

/-- The standard presentation of the capped cylinder and its trivial fundamental group
identify the capped piece as the oriented three-sphere. -/
theorem sphere_cap_of_product_cut
    {Q : ClosedOrientedManifold.{0} 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (neck : cut.tubes.Index) [Subsingleton cut.tubes.Index]
    (same : cut.cutCapVertex neck false = cut.cutCapVertex neck true)
    (standard : isPoincareStandard (cut.capped.component (cut.cutCapVertex neck false)).Carrier) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (cut.capped.component (cut.cutCapVertex neck false)).toClosedOrientedManifold
      standardThreeSphereLift.{0}.toClosedOrientedManifold) := by
  let := cut.product_cut_capped_component_simplyConnected neck same
  exact cap_sphere_of_standard _ standard

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SingleCutExamples

/-- Cut the standard three-sphere along its equator and follow both sphere caps
through the two diffeomorphisms in the reconstruction. -/
theorem recover_equatorial_cut :
    let S := standardThreeSphereLift.{0}
    ∃ (Q : ClosedOrientedManifold.{0} 3)
      (cut : SphericalCutCapTransition standardThreeSphere.toClosedOrientedManifold Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
      Set.range (fun z => cut.tubes.tube neck (z, ⟨0, by norm_num, by norm_num⟩)) =
        {x : standardThreeSphere.Carrier | x.val 0 = 0} ∧
      cut.cutCapVertex neck false ≠ cut.cutCapVertex neck true ∧
      (∀ side, Nonempty ((cut.capped.component (cut.cutCapVertex neck side)).Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ S.Carrier)) ∧
      Nonempty ((standardThreeSphere.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum S S).Carrier) ×
        ((connectedSum S S).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ S.Carrier)) := by
  classical
  obtain ⟨Q, cut, neck, unique, equator, standard⟩ := exists_equatorial_cut
  let := unique
  have different := cut.sphere_cut_has_distinct_ends neck
  have caps := cut.sphere_caps_of_one_standard_side neck false standard
  have restoration := cut.reconstruct_single_cut neck
  dsimp only at restoration
  rw [ite_eq_right different] at restoration
  obtain ⟨identify⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (caps false).some (caps true).some
  obtain ⟨fill⟩ := sphereUnitLaws_holds.1 standardThreeSphereLift.{0}
  exact ⟨Q, cut, neck, unique, equator, different, fun side => (caps side).map Subtype.val,
    restoration.some.trans identify.val, fill.val⟩

/-- Cut the sphere product along the fiber over the chosen circle point. Follow
the shared cap component through the two diffeomorphisms in the reconstruction. -/
theorem recover_fiber_cut (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let S := standardThreeSphereLift.{0}
    let P := sphereTwoTimesCircleLift
    ∃ (Q : ClosedOrientedManifold.{0} 3)
      (cut : SphericalCutCapTransition P.toClosedOrientedManifold Q)
      (neck : cut.tubes.Index), Subsingleton cut.tubes.Index ∧
      (∀ z, cut.tubes.tube neck (z, ⟨0, by norm_num, by norm_num⟩) =
        sphereTwoTimesCircleModelCopy.equiv (z, p)) ∧
      cut.cutCapVertex neck false = cut.cutCapVertex neck true ∧
      Nonempty ((cut.capped.component (cut.cutCapVertex neck false)).Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ S.Carrier) ∧
      Nonempty ((P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum S P).Carrier) ×
        ((connectedSum S P).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier)) := by
  classical
  obtain ⟨Q, cut, neck, unique, fiber, same, standard⟩ := exists_fiber_cut p
  let := unique
  obtain ⟨sphere⟩ := cut.sphere_cap_of_product_cut neck same standard
  have restoration := cut.reconstruct_single_cut neck
  dsimp only at restoration
  rw [ite_eq_left same] at restoration
  obtain ⟨identify⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph sphere
    (ClosedOrientedManifold.OrientedDiffeomorph.refl
      sphereTwoTimesCircleLift.toClosedOrientedManifold)
  obtain ⟨fill⟩ := sphereUnitLaws_holds.1 sphereTwoTimesCircleLift
  exact ⟨Q, cut, neck, unique, fiber, same, ⟨sphere.val⟩,
    restoration.some.trans identify.val, fill.val⟩

end DifferentialGeometry.Topology.SingleCutExamples

/-
DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The files under DifferentialGeometry/External/Schoenflies derive from
https://github.com/alonamaloh/schoenflies-lean
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under the Apache License 2.0.
See that directory's LICENSE, the project notes and provenance records.

The selected source under DifferentialGeometry/External/TauCeti derives from
https://github.com/TauCetiProject/TauCeti
revision 3358033ba2fd35f321356dceaf2372a0fd6c0bfd.
Copyright (c) 2026 Joseph Tooby-Smith and The Tau Ceti contributors.
Authors include Joseph Tooby-Smith, Codex and The Tau Ceti contributors,
as recorded in the preserved original source headers.
Released under the Apache License 2.0.
See that directory's LICENSE, SOURCE_MAP.json and the project notes.
Native Sard, Morse, embedding and extension modules consume this external API.

The source under DifferentialGeometry/External/CanonicalTopology is restored
from the canonical-topology/Poincare project by Ayush Khaitan and its
contributors. See its pinned source archives, SOURCE_MAP.json, LICENSE
and the project notes for exact revisions and declaration-level adaptations.
The derivative homotopy includes adapted source from plby/HopfProblem,
Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809, lines 62156–62228,
under Apache-2.0; the nested attribution and license are preserved.

The source under DifferentialGeometry/External/ClassificationOfSurfaces
derives from https://github.com/mccorvie/classification-of-surfaces.
It includes work by the ClassificationOfSurfaces contributors, Steven Sivek
and Kai Lam, as recorded in the original source and nested provenance.
Released under the Apache License 2.0. See its LICENSE and the project notes.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
