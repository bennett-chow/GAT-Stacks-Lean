/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineCommonGaussianGeometry
import RicciFlow.VolumeDichotomy.ClosedSliceSignedCompletion
import RicciFlow.VolumeDichotomy.ClosedSignedTranslationInProductCoordinates
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianOnCompletedSlices
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas

/-! # Completed product slices and both marginal heat laws for the selected native height -/
noncomputable section
open UniformSpace
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V

/-- One earlier near-Euclidean entropy at each regular pole suffices to construct the
completed spatial product and both marginal laws at all poles. The same smooth action
on the original atlas translates precisely the real coordinate of this isometry. -/
theorem closedStrongLine_product_marginals_of_regular_reference_entropy
    (dim : Module.finrank ℝ E = 4) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (_hδ : ∀ᶠ n in atTop, 0 < δ n) (_hlim : Tendsto δ atTop (𝓝 0)),
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    let F := (P.originalOpenPairs none).flow
    (∀ (t : (P.originalOpenPairs none).times) (x : SliceManifold F t 4),
      let p := SliceManifold.toSlice (F := F) t.2 x
      ∃ s : (P.originalOpenPairs none).times, ∃ hst : s < t,
        (-ε/2 : ℝ) ≤ (∫ y, -Real.log (F.regularPartHeatKernel ⟨t,p⟩ ⟨s,y⟩) -
          2 * Real.log (4 * Real.pi * ((t : ℝ) - s)) ∂F.kernel s t hst.le p) - 2) →
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ),
      let V (t : (P.originalOpenPairs none).times) := P.originalAtlasSliceDomain σ K t 4
      let m (t : (P.originalOpenPairs none).times) (x : V t) :=
        SliceManifold.toSlice (F := F) t.2 x.val
      let w (t : (P.originalOpenPairs none).times) (x : V t) := u (x.val : F.regularPart)
      let g' (t : (P.originalOpenPairs none).times) :=
        (SliceManifold.metric F t 4).restrictOpen (V t)
      ∃ (Y : (P.originalOpenPairs none).times → Type u) (_ : ∀ t, MetricSpace (Y t))
        (e : ∀ t, WithLp 2 (Y t × ℝ) ≃ᵢ F.Slice t) (φ : ∀ t, ℝ → V t → V t),
        (∀ t, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (w t) ∧ DenseRange (m t) ∧
          ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry (φ t)) ∧
          (∀ x, φ t 0 x = x) ∧ (∀ a b x, φ t a (φ t b x) = φ t (a + b) x) ∧
          (∀ x, IsMIntegralCurve (fun a => φ t a x) (gradientFun (g' t) (w t))) ∧
          (∀ a x, w t (φ t a x) = w t x + a) ∧
          (∀ x, closedLineFactorReal F Y e t (m t x) = w t x) ∧
          ∀ a x, closedLineFactorProjection F Y e t (m t (φ t a x)) =
            closedLineFactorProjection F Y e t (m t x)) ∧
        (∀ s t (hst : s < t) p, F.kernel s t hst.le p (range (m s)) = 1) ∧
        (∀ s t (hst : s < t) p, (F.kernel s t hst.le p).map (closedLineFactorReal F Y e s) =
          ProbabilityTheory.gaussianReal (closedLineFactorReal F Y e t p)
            (2 * Real.toNNReal ((t : ℝ) - s))) ∧ ClosedLineFactorProjectedIndependence F Y e := by
  classical
  obtain ⟨ε,pos,common⟩ := closedStrongLine_exists_original_gaussian_geometric_atlas dim h17 hthree
  refine ⟨ε,pos,?_⟩
  intro h L hh g hg p δ hδ hlim H split hN X P F reference
  obtain ⟨σ,hσ,ι,hι,K,u,gaussian,geom⟩ := common hh g hg p hδ hlim split hN X
  refine ⟨σ,hσ,ι,hι,K,u,?_⟩
  intro V m w g'
  let Z t := {x : V t // w t x = 0}
  let hm (t : (P.originalOpenPairs none).times) : _root_.Topology.IsEmbedding (m t) :=
    ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2
      (by decide : 4 ≠ 0)).comp (V t).isOpenEmbedding').isEmbedding
  let (t : (P.originalOpenPairs none).times) : MetricSpace (Z t) :=
    signedZeroSectionMetric _ _ (hm t)
  let Y t := Completion (Z t)
  let action (t : (P.originalOpenPairs none).times) :=
    let data := geom t
    closedSlice_signed_completion_of_ambient_orbit_closure F t (V t) (w t) data.2.2.2.1.1
      (fun x => (data.2.2.2.1.2 x).1) (fun x => (data.2.2.2.1.2 x).2)
      (fun γ J op conn curve q hq => data.2.2.2.2 γ J op conn curve q hq
        (reference t (γ q).val)) data.1 (fun a b => (data.2.2.1 (X.futureContinuous _) a b).symm)
  choose φ smooth zero add traj height e chart repr using action
  have coord (t : (P.originalOpenPairs none).times) :=
    closedLine_signed_translation_in_product_coordinates (m t) (w t) (φ t) (zero t) (add t) (e t)
      (fun x => by
        obtain ⟨z,hz,_⟩ := repr t x
        exact ⟨(z : Y t),fun a => by rw [← hz]; exact chart t z a⟩)
  have agree (t : (P.originalOpenPairs none).times) (x : V t) :
      closedLineFactorReal F Y e t (m t x) = u ⟨t,m t x⟩ :=
    ((coord t).1 x).trans (congrArg u (SliceManifold.mk_toSlice t.2 x.val)).symm
  have mass (s t : (P.originalOpenPairs none).times) (hst : s < t) (x : F.Slice t) :
      F.kernel s t hst.le x (range (m s)) = 1 := (geom s).2.1 ⟨t,t.2.2⟩ hst x
  refine ⟨Y,inferInstance,e,φ,?_,mass,
    P.original_completed_slices_gaussian_and_projected_laws dim σ K u Y e
      (fun t => (geom t).1) mass agree gaussian⟩
  intro t
  exact ⟨(geom t).2.2.2.1.1,(geom t).1,smooth t,zero t,add t,traj t,height t,(coord t).1,
    fun a x => by
      change ((e t).symm (m t (φ t a x))).ofLp.1 = ((e t).symm (m t x)).ofLp.1
      rw [(coord t).2 a x]⟩

end RicciFlow.VolumeDichotomy
