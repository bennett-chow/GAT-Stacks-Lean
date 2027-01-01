/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientSliceHeight
import RicciFlow.VolumeDichotomy.ClosedOriginalDensityOnSignedTrajectory
import RicciFlow.VolumeDichotomy.ClosedOriginalDensityOrbitClosure
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

import RicciFlow.VolumeDichotomy.ClosedStrongLineJointHeatHeightOnNativeSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas

/-! # Common spatial distance, Gaussian law and orbit closure on the same original data -/
noncomputable section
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

/-- Before choosing the closed presentation or the time, fix the entropy threshold. On a
single original atlas and a single height, the same-point Gaussian laws, dense isometric
inclusions, and the entropy criterion for closure of its gradient trajectories all hold. -/
theorem closedStrongLine_exists_original_gaussian_geometric_atlas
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
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ),
      let F := (P.originalOpenPairs none).flow
      (∀ (b : ι) (t : (K b).lim.times), t.val ∈ interior (K b).lim.times →
        ∀ (q : (K b).lim.Carrier) (s : (P.originalOpenPairs none).times) (hst : s.val < t.val),
          let z := (K b).lim.toSpaceTime (q,t)
          (F.kernel s z.time hst.le z.point).map (fun y => u ⟨s,y⟩) =
            ProbabilityTheory.gaussianReal (u z) (2 * Real.toNNReal (t.val-s.val))) ∧
      ∀ t : (P.originalOpenPairs none).times,
        let V := P.originalAtlasSliceDomain σ K t 4
        let g' := (SliceManifold.metric F t 4).restrictOpen V
        let w (x : V) := u (x.val : F.regularPart)
        let m (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
        let τ : X.limit.times := ⟨t,t.2.2⟩
        DenseRange m ∧
        (∀ (v : X.limit.times) (htv : τ < v) (a : X.limit.flow.Slice v),
          X.limit.flow.kernel τ v htv.le a (range m) = 1) ∧
        (X.limit.flow.IsFutureContinuousAt τ →
          ∀ x y : V, riemannianEDistOf g' x y = edist (m x) (m y)) ∧
        (ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w ∧ ∀ x, normGradSqFun g' w x = 1 ∧ hessTensorAt g' w x = 0) ∧
        ∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
          IsMIntegralCurveOn γ (gradientFun g' w) J → ∀ q ∈ J,
          (∃ s : (P.originalOpenPairs none).times, ∃ before : s < t,
            let μ := F.kernel s t before.le (m (γ q))
            let k (y : F.Slice s) := F.regularPartHeatKernel ⟨t,m (γ q)⟩ ⟨s,y⟩
            (-ε/2 : ℝ) ≤ (∫ y, -Real.log (k y) - 2 * Real.log
              (4 * Real.pi * ((t : ℝ)-s.val)) ∂μ) - 2) →
          closure ((m ∘ γ) '' J) ⊆ range m := by
  classical
  obtain ⟨ε,hε,regular⟩ := exists_original_threshold_for_closure_of_density_preserving_poles E N
  refine ⟨ε,hε,?_⟩
  intro h L hh g hg p δ hδ hlim H split hN X P
  let Q := X.limit
  have conc := (X.bounds _ Subset.rfl).concentrated
  have hH : Q.flow.IsHConcentrated (bamlerHn 4) := dim ▸ conc
  obtain ⟨σ,hσ,ι,hι,K,stable,cover,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim X.allTimes X.pole hH h17 hthree
  let : Countable ι := hι
  obtain ⟨u,jets,gaussian,heat⟩ := closedStrongLine_exists_joint_gaussian_and_commuting_slice_height
    hh g hg p hδ hlim split hN X σ hσ ι K
  refine ⟨σ,hσ,ι,hι,K,u,?_⟩
  intro F
  refine ⟨fun b t ht q s hst => gaussian b t ht q s hst ?_,?_⟩
  · exact (mass ⟨s.val,s.property.1⟩).2 ⟨t.val,((K b).lim.times_subset t.property).2⟩
      hst ((K b).lim.slice t q)
  intro t V g' w m τ
  let time : Iio h := ⟨t,t.2.1⟩
  have img := P.original_atlas_slice_range σ K t dim
  let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
  let : IsProbabilityMeasure μ := (Q.conjugate.probability τ).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport τ)
  have hit : μ (range m) = 1 := (congrArg μ img).trans (mass time).1
  have op : IsOpen (range m) := ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) t.2 (by decide : 4 ≠ 0)).comp V.isOpenEmbedding').isOpen_range
  have conull : range m ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (μ := μ) (s := range m) op.measurableSet).mpr hit
  refine ⟨μ.dense_of_ae conull,fun v htv a => (congrArg (Q.flow.kernel τ v htv.le a) img).trans
    ((mass time).2 v htv a),?_,?_⟩
  · intro future
    let : SecondCountableTopology (SliceManifold F (t : ℝ) 4) :=
      SliceManifold.secondCountableTopology
      ((P.original_strict_past_setting X.allTimes conc).ordConnected_times none)
      (P.originalOpenPairs_nontrivial X.allTimes none)
    let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) V
    let : SigmaCompactSpace V := inferInstance
    exact P.original_intrinsic_distance_on_stable_atlas X.allTimes dim X.pole hH h17 hthree
      σ hσ K stable cover (fun a => (mass a).1) time future
  obtain ⟨sw,rigid⟩ := jets t 4
  refine ⟨⟨sw,fun x => ⟨(rigid x).1,(rigid x).2.1⟩⟩,?_⟩
  intro γ J hopen connected traj q hq reference
  obtain ⟨s,before,above⟩ := reference
  let s' : Iio h := ⟨s,s.2.1⟩
  let terminal := Classical.choice (Q.nonempty_slice ⟨h,X.allTimes.ge (mem_Iic.mpr le_rfl)⟩)
  let basePoint := Classical.choice (Q.nonempty_slice ⟨s,s.2.2⟩)
  obtain ⟨se,earlier⟩ := jets s 4
  have law := P.original_density_law_along_signed_trajectory dim X.allTimes X.pole conc
    h17 hthree σ hσ stable K cover terminal s' basePoint t before u se
    (fun x => (earlier x).1) (fun x => (earlier x).2.2) sw
    (fun i j hs ht U W => heat i j before hs ht U W) γ J hopen connected traj
  have close := regular P X.allTimes conc X.pole σ hσ K cover s t before
  let condition (n : ℕ) : Prop :=
    let V := P.originalAtlasSliceDomain σ K s n
    let e := SliceManifold.toSlice (F := F) (n := n) s.2 ∘ (Subtype.val : V → _)
    let μ (z : F.Slice t) := F.kernel s t before.le z
    let k (z : F.Slice t) (x : F.Slice s) := F.regularPartHeatKernel ⟨t,z⟩ ⟨s,x⟩
    let A := (n : ℝ)/2 * Real.log (4 * Real.pi * ((t : ℝ)-s.val))
    ∀ (y : F.Slice t) (B : Set (F.Slice t)), μ y (range e) = 1 →
      (∀ z ∈ closure B, μ z (range e) = 1) →
      (∀ z ∈ B, ((μ z).comap e).map (k z ∘ e) = ((μ y).comap e).map (k y ∘ e)) →
      -ε/2 ≤ (∫ x, -Real.log (k y x) - A ∂μ y) - (n : ℝ)/2 →
      let W := P.originalAtlasSliceDomain σ K t n
      closure B ⊆ range (SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : W → _))
  have all₄ : condition 4 := (congrArg condition dim).mp close
  let W := P.originalAtlasSliceDomain σ K s 4
  let e := SliceManifold.toSlice (F := F) (n := 4) s.2 ∘ (Subtype.val : W → _)
  have full (z : F.Slice t) : F.kernel s t before.le z (range e) = 1 := by
    rw [show range e = _ from P.original_atlas_slice_range σ K s dim]
    exact (mass s').2 ⟨t,t.2.2⟩ before z
  apply all₄ (m (γ q)) ((m ∘ γ) '' J) (full _) (fun z _ => full z)
  · rintro z ⟨v,hv,rfl⟩
    have eqn (z : F.Slice t) : (fun x : F.Slice s => F.regularPartHeatKernel ⟨t,z⟩ ⟨s,x⟩) ∘ e =
        fun x : W => F.regularPartHeatKernel ⟨t,z⟩ (x.val : F.regularPart) :=
      funext fun x => congrArg (F.regularPartHeatKernel ⟨t,z⟩) (SliceManifold.mk_toSlice s.2 x.val)
    rw [eqn,eqn]
    exact law v hv q hq
  · simpa only [Nat.cast_ofNat,show (4 : ℝ)/2 = 2 by norm_num] using above

end RicciFlow.VolumeDichotomy
