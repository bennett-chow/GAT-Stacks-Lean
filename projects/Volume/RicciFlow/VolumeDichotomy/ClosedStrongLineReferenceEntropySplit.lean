/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineSelectedCompactCovariance
import RicciFlow.VolumeDichotomy.ClosedOriginalSplitFromCompactCovariance
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyAtAllSlicePoints
import RicciFlow.VolumeDichotomy.ClosedStrongLineCommonGaussianGeometry
import RicciFlow.VolumeDichotomy.ClosedSliceSignedCompletion
import RicciFlow.VolumeDichotomy.ClosedSignedTranslationInProductCoordinates
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianOnCompletedSlices
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas

/-! # Gaussian splitting of the full original strict past from native regular entropy -/
noncomputable section
open UniformSpace ProbabilityTheory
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

/-- Once every regular chart pole admits one earlier near-Euclidean entropy, the actual
closed strong-splitting limit has the full Gaussian product on its strict past. -/
theorem closedStrongLine_strict_past_split_of_regular_chart_entropy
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
    (∀ (φ : F.RegularChart) (q : φ.Carrier) (t : φ.times),
      t.val ∈ φ.openTimes → φ.dim = 4 →
      let z := φ.toSpaceTime (q,t)
      ∃ s : (P.originalOpenPairs none).times, ∃ hst : s < z.time,
        -ε/2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel z ⟨s,y⟩) -
          2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂F.kernel s z.time hst.le z.point) - 2) →
    Nonempty (InteriorGaussianSplit X.strictPast) := by
  classical
  obtain ⟨ε,hε,regular⟩ := exists_original_threshold_for_closure_of_density_preserving_poles E N
  refine ⟨ε,hε,?_⟩
  intro h L hh g hg p δ hδ hlim H split hN X P F ages
  have reference := regular_reference_entropy_of_chart_ages F ε ages
  let Q := X.limit
  have conc := (X.bounds _ Subset.rfl).concentrated
  have hH : Q.flow.IsHConcentrated (bamlerHn 4) := dim ▸ conc
  obtain ⟨σ,hσ,ι,hι,K,stable,cover,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim X.allTimes X.pole hH h17 hthree
  let : Countable ι := hι
  obtain ⟨y,hy,common⟩ := closedStrongLine_rigid_coordinate_on_original_ancient_atlas
    (L := L) hh g hg p hδ hlim split
  obtain ⟨τ,u,v,hτ,_,bands⟩ := common hN X σ hσ ι K
  have joint := closedStrongLine_gaussian_and_heat_for_prescribed_height hh g hg p hlim y hy
    hN X σ hσ ι K τ u v hτ (fun k => ⟨(bands k).1,(bands k).2.1,
      (bands k).2.2.1,(bands k).2.2.2.1⟩)
  obtain ⟨gaussian,heat⟩ := joint
  have cov := closedStrongLine_compact_covariance_of_prescribed_height hh g hg p hlim y hy
    hN X σ hσ ι K τ u v hτ (fun k => ⟨(bands k).1,(bands k).2.1,
      (bands k).2.2.1,(bands k).2.2.2.1⟩)
  let I := (P.originalOpenPairs none).times
  let V (r : I) := P.originalAtlasSliceDomain σ K r 4
  let m (r : I) (x : V r) := SliceManifold.toSlice (F := F) r.2 x.val
  let w (r : I) (x : V r) := u (x.val : F.regularPart)
  let g' (r : I) := (SliceManifold.metric F r 4).restrictOpen (V r)
  have jets (t : I) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (w t) ∧ ∀ x, normGradSqFun (g' t) (w t) x = 1 ∧
      hessTensorAt (g' t) (w t) x = 0 ∧ laplacian (LeviCivita (g' t)) (g' t) (w t) x = 0 := by
    let : SigmaCompactSpace (SliceManifold F t 4) := SliceManifold.sigmaCompactSpace
      ((P.original_strict_past_setting X.allTimes
        (X.bounds _ Subset.rfl).concentrated).ordConnected_times none)
      (P.originalOpenPairs_nontrivial X.allTimes none)
    let : SigmaCompactSpace (V t) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 4) (V t).isOpen)
    apply P.original_rigid_signed_height_on_atlas_slice σ K u t 4
    intro i ht p₀ φ f
    obtain ⟨W, hw⟩ := exists_originalChartTimeWindow φ p₀ ht
      (show t < h from (φ.times_subset (interior_subset ht)).1)
    let k : (i : ι) × OriginalChartTimeWindow (K i).lim h := ⟨i,W⟩
    have val : f = fun x => v k (t,x) := funext fun x =>
      (bands k).2.2.2.1 (x,⟨t,interior_subset ht⟩) ⟨hw,mem_univ _⟩
    rw [val]
    refine ⟨contMDiffOn_univ.mp ((bands k).1.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨hw, mem_univ x⟩)), ?_⟩
    exact fun z => ⟨((bands k).2.2.2.2 t hw z).1, ((bands k).2.2.2.2 t hw z).2.1⟩
  have gaussian' (b : ι) (t : (K b).lim.times) (ht : t.val ∈ interior (K b).lim.times)
      (q : (K b).lim.Carrier) (s : I) (hst : s.val < t.val) :=
    gaussian b t ht q s hst ((mass ⟨s,s.2.1⟩).2 ⟨t,((K b).lim.times_subset t.2).2⟩
      hst ((K b).lim.slice t q))
  have fullMass (s t : I) (hst : s < t) (a : F.Slice t) :
      F.kernel s t hst.le a (range (m s)) = 1 :=
    (congrArg (F.kernel s t hst.le a) (P.original_atlas_slice_range σ K s dim)).trans
      ((mass ⟨s,s.2.1⟩).2 ⟨t,t.2.2⟩ hst a)
  have dense (t : I) : DenseRange (m t) := by
    let t' : Q.times := ⟨t,t.2.2⟩
    let μ := (Q.conjugate.probability t' : Measure (Q.flow.Slice t'))
    let : IsProbabilityMeasure μ := (Q.conjugate.probability t').property
    let : μ.IsOpenPosMeasure :=
      (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport t')
    have hit : μ (range (m t)) = 1 :=
      (congrArg μ (P.original_atlas_slice_range σ K t dim)).trans (mass ⟨t,t.2.1⟩).1
    have op : IsOpen (range (m t)) :=
      ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2 (by decide : 4 ≠ 0)).comp
        (V t).isOpenEmbedding').isOpen_range
    have conull : range (m t) ∈ ae μ :=
      (mem_ae_iff_prob_eq_one (μ := μ) (s := range (m t)) op.measurableSet).mpr hit
    exact μ.dense_of_ae conull
  have exactDistance (t : I) (x y : V t) :
      edist (m t x) (m t y) = riemannianEDistOf (g' t) x y := by
    let : SecondCountableTopology (SliceManifold F (t : ℝ) 4) :=
      SliceManifold.secondCountableTopology
        ((P.original_strict_past_setting X.allTimes conc).ordConnected_times none)
        (P.originalOpenPairs_nontrivial X.allTimes none)
    let : LocallyCompactSpace (V t) := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
    let : SigmaCompactSpace (V t) := inferInstance
    exact (P.original_intrinsic_distance_on_stable_atlas X.allTimes dim X.pole hH h17 hthree
      σ hσ K stable cover (fun a => (mass a).1) ⟨t,t.2.1⟩ (X.futureContinuous _) x y).symm
  have orbit (t : I) (γ : ℝ → V t) (J : Set ℝ) (hopen : IsOpen J) (connected : IsPreconnected J)
      (traj : IsMIntegralCurveOn γ (gradientFun (g' t) (w t)) J) (q : ℝ) (hq : q ∈ J) :
      closure ((m t ∘ γ) '' J) ⊆ range (m t) := by
    obtain ⟨s,before,above⟩ := reference t (γ q).val
    have sw := (jets t).1
    let s' : Iio h := ⟨s,s.2.1⟩
    let terminal := Classical.choice (Q.nonempty_slice ⟨h,X.allTimes.ge (mem_Iic.mpr le_rfl)⟩)
    let basePoint := Classical.choice (Q.nonempty_slice ⟨s,s.2.2⟩)
    obtain ⟨se,earlier⟩ := jets s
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
    apply all₄ (m t (γ q)) ((m t ∘ γ) '' J) (full _) (fun z _ => full z)
    · rintro z ⟨v,hv,rfl⟩
      have eqn (z : F.Slice t) : (fun x : F.Slice s => F.regularPartHeatKernel ⟨t,z⟩ ⟨s,x⟩) ∘ e =
          fun x : W => F.regularPartHeatKernel ⟨t,z⟩ (x.val : F.regularPart) :=
        funext fun x => congrArg (F.regularPartHeatKernel ⟨t,z⟩)
          (SliceManifold.mk_toSlice s.2 x.val)
      rw [eqn,eqn]
      exact law v hv q hq
    · simpa only [Nat.cast_ofNat,show (4 : ℝ)/2 = 2 by norm_num] using above
  let Z t := {x : V t // w t x = 0}
  let hm (t : (P.originalOpenPairs none).times) : _root_.Topology.IsEmbedding (m t) :=
    ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2
      (by decide : 4 ≠ 0)).comp (V t).isOpenEmbedding').isEmbedding
  let (t : (P.originalOpenPairs none).times) : MetricSpace (Z t) :=
    signedZeroSectionMetric _ _ (hm t)
  let Y t := Completion (Z t)
  let action (t : (P.originalOpenPairs none).times) :=
    closedSlice_signed_completion_of_ambient_orbit_closure F t (V t) (w t) (jets t).1
      (fun x => ((jets t).2 x).1) (fun x => ((jets t).2 x).2.1) (orbit t)
      (dense t) (exactDistance t)
  choose φ smooth zero add traj height e chart repr using action
  have coord (t : (P.originalOpenPairs none).times) :=
    closedLine_signed_translation_in_product_coordinates (m t) (w t) (φ t) (zero t) (add t) (e t)
      (fun x => by
        obtain ⟨z,hz,_⟩ := repr t x
        exact ⟨(z : Y t),fun a => by rw [← hz]; exact chart t z a⟩)
  have agree (t : (P.originalOpenPairs none).times) (x : V t) :
      closedLineFactorReal F Y e t (m t x) = u ⟨t,m t x⟩ :=
    ((coord t).1 x).trans (congrArg u (SliceManifold.mk_toSlice t.2 x.val)).symm
  have laws := P.original_completed_slices_gaussian_and_projected_laws dim σ K u Y e
    dense fullMass agree gaussian'
  refine ⟨P.original_interiorGaussianSplit_of_compact_covariance X.allTimes conc σ K Y e w φ
    (fun t => ⟨(jets t).1,dense t,smooth t,zero t,add t,traj t,height t,(coord t).1,
      fun a x => by
        change ((e t).symm (m t (φ t a x))).ofLp.1 = ((e t).symm (m t x)).ofLp.1
        rw [(coord t).2 a x]⟩) fullMass laws.2 ?_⟩
  let estimate (n : ℕ) : Prop :=
    let V (s : I) := P.originalAtlasSliceDomain σ K s n
    let e (s : I) (x : V s) := SliceManifold.toSlice (F := F) s.2 x.val
    let w (s : I) (x : V s) := u (x.val : F.regularPart)
    let g' (s : I) := (SliceManifold.metric F s n).restrictOpen (V s)
    let _ (s : I) : MeasurableSpace (V s) := borel (V s)
    ∀ (s t : I) (hst : s < t) (p₀ : V t),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (w s) → F.kernel s t hst.le (e t p₀) (range (e s)) = 1 →
      let μ := (F.kernel s t hst.le (e t p₀)).comap (e s)
      let law := gaussianReal (w t p₀) (2 * Real.toNNReal ((t : ℝ) - s))
      ∀ k θ : ℝ, ∀ f : V s → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
        |(∫ x, f x ∂μ)*(∫ z, Real.cos (k*z-θ) ∂law) - ∫ x, f x*Real.cos (k*w s x-θ) ∂μ| ≤
          (2 * |k| * ((t : ℝ) - s)) * ∫ x, |(g' s).inner x (gradientFun (g' s) (w s) x)
            (gradientFun (g' s) f x)| ∂μ
  have natural : estimate (Module.finrank ℝ E) := cov
  have four : estimate 4 := (congrArg estimate dim).mp natural
  exact fun s t hst z => four s t hst z (jets s).1 (fullMass s t hst _)

end RicciFlow.VolumeDichotomy
