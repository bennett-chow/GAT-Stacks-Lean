/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualRegularModelCoordinates
import RicciFlow.VolumeDichotomy.ClosedActualUnitModelEmbedding
import RicciFlow.VolumeDichotomy.ClosedActualNativeChartAtModelTime
import RicciFlow.VolumeDichotomy.ClosedActualNativeFiberModelDimension

/-! # The coherent regular action produces the actual fixed-model coordinates -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The actual embeddings, endpoint law, regular metric homotheties and unit
potential trace supply the full geometric coordinate input of the kernel
consumer. No heat equation or kernel regularity is among the hypotheses. -/
theorem actual_model_coordinates_from_coherent_regular_action
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) (f : M.M → ℝ) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let ss := P.original_strict_past_setting full conc
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let pot := coveredDistinguishedPotential S ord charts n W
    let V (r : T) := P.originalAtlasSliceDomain σ K r 4
    let b : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let i (r : T) (y : V r) := SliceManifold.toSlice (F := S.flow)
      (show (r : ℝ) ∈ S.times from ⟨r.2.2,r.2.1⟩) y.val
    ∀ (G : SmoothRiemannianMetric J Y), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G pot
      ∀ (e : (r : T) → V r → Y)
        (_ : ∀ r y, CoveredRegularSpacetime.nativePoint (e r y) = (y.val : S.flow.regularPart))
        (D : (r : T) → V b ≃ₘ⟮𝓡 4,𝓡 4⟯ V r)
        (_ : ∀ r y, e r (D r y) = maximalIntegralCurve Z (e b y) ((r : ℝ)-b))
        (_ : ∀ r y, A.phiInv r (A.phi b (i b y)) = i r (D r y))
        (_ : ∀ (r : T), Diffeomorph.pullbackMetricCross
          ((SliceManifold.metric S.flow r 4).restrictOpen (V r)) (D r) =
          scaleMetric (-(r : ℝ)) (neg_pos.mpr r.2.2)
            ((SliceManifold.metric S.flow b 4).restrictOpen (V b)))
        (_ : V b = ⊤)
        [Nonempty (SliceManifold S.flow b 4)] [SigmaCompactSpace (SliceManifold S.flow b 4)]
        (_ : ∀ x : M.M, j x ∉ bad → ∃ y : V b, A.phi b (i b y) = j x)
        (_ : ∀ (x : M.M) (y : V b), A.phi b (i b y) = j x →
          distinguishedUnitPotential (Q := Q) 4 full (i b y) = f x),
        P.HasActualRegularModelCoordinates full conc σ K W A bad M j f G := by
  classical
  intro T S n charts Y J ss ord pot V b i G prod Z e native D endpoint orbit scale whole instN instS
    regular trace
  let : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
    (ss.hConcentrated none)
  obtain ⟨smooth,_,field⟩ := covered_time_product_characteristic_native_data S ord
    inter_subset_left charts n (ss.hConcentrated none) W G prod
  let bS : S.times := ⟨-1,by change (-1 : ℝ) < 0; norm_num,full.ge (by norm_num)⟩
  let j0 : M.M → S.flow.Slice bS := A.phiInv b ∘ j
  obtain ⟨openRef,metricRef⟩ := actual_unit_model_reference_embedding A b rfl M j hj distances
  have clock (r : T) (y : V r) : CoveredSpacetime.clock (e r y) = r :=
    (congrArg (fun z : S.flow.regularPart => (z.val.time : ℝ)) (native r y)).trans y.val.time_val
  have original (r : T) (y : V r) :
      (CoveredRegularSpacetime.nativePoint (e r y)).val =
        ⟨⟨r,r.2.2,r.2.1⟩,i r y⟩ :=
    (congrArg Subtype.val (native r y)).trans
      (SliceManifold.mk_toSlice (F := S.flow) ⟨r.2.2,r.2.1⟩ y.val).symm
  have unitTrace (x : M.M) (hx : j0 x ∈ range (SliceManifold.toSlice (F := S.flow) (n := 4) bS.2)) :
      distinguishedUnitPotential (Q := Q) 4 full (j0 x) = f x := by
    obtain ⟨y,hy⟩ := hx
    let v : V b := ⟨y,whole.symm ▸ mem_univ _⟩
    have anchor : A.phi b (i b v) = j x := by
      change A.phi b (SliceManifold.toSlice bS.2 y) = j x
      rw [hy]
      exact A.phi_phiInv b (j x)
    have fixed := trace x v anchor
    change distinguishedUnitPotential (Q := Q) 4 full (SliceManifold.toSlice bS.2 y) = f x at fixed
    rwa [hy] at fixed
  intro t band x outside
  let tt : T := ⟨t,full.ge (le_of_lt (band.2.trans (by norm_num))),band.2.trans (by norm_num)⟩
  obtain ⟨y0,anchor⟩ := regular x outside
  have sourcePoint : i b y0 = j0 x := by
    change i b y0 = A.phiInv b (j x)
    rw [← anchor,A.phiInv_phi]
  obtain ⟨φ,hφ,hn,ht,point,pointHit⟩ := actual_native_chart_at_physical_model_time
    S.flow charts n (e tt (D tt y0)) t (clock tt (D tt y0))
  have hd : φ.dim = 4 := hn.trans dim
  have htOpen : t ∈ φ.openTimes := ⟨interior_subset ht,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have nativeHit : φ.toSliceManifold htOpen hd point = (D tt y0).val := by
    apply SliceManifold.ext
    apply Subtype.ext
    exact pointHit.trans (congrArg Subtype.val (native tt (D tt y0)))
  obtain ⟨source,hs,O,sub,k,hk,start,mem,represented,pull,potential⟩ :=
    P.actual_coherent_metric_potential_on_whole_overlap dim full conc vanish good σ mono K W
      Z smooth field M j0 openRef metricRef (V b) whole (e b) (original b)
      ⟨t,tt.2.2,tt.2.1⟩ (V tt) (D tt) (scale tt) (e tt) (original tt) (endpoint tt)
      f unitTrace φ htOpen hd
  let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := S.flow) bS.2 (by decide : 4 ≠ 0)
  let U : Opens M.M := ⟨j0 ⁻¹' range (SliceManifold.toSlice (F := S.flow) (n := 4) bS.2),
    emb.isOpen_range.preimage openRef.continuous⟩
  have inU : x ∈ U := ⟨y0.val,sourcePoint⟩
  let xu : U := ⟨x,inU⟩
  have sourceEq : source xu = y0 := by
    apply Subtype.ext
    apply emb.injective
    exact (start xu).trans sourcePoint.symm
  have inO : x ∈ O := (mem xu).mpr (by
    rw [sourceEq]
    exact ⟨point,nativeHit⟩)
  have actualOrbit (r : T) (y : U) :
      (CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (e b (source y)) ((r : ℝ)-(-1)))).val =
        ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j y.val)⟩ := by
    have unitAnchor : A.phi b (i b (source y)) = j y.val := by
      change A.phi b (SliceManifold.toSlice bS.2 (source y).val) = j y.val
      rw [start y]
      exact A.phi_phiInv b (j y.val)
    rw [← endpoint,original,← unitAnchor,orbit]
  let init (y : M.M) : Y := if h : y ∈ U then e b (source ⟨y,h⟩) else e b (source xu)
  have initOn (y : U) : init y.val = e b (source y) := by
    simp only [init,dite_eq_left y.property]
    rfl
  have included := P.actual_native_fiber_inclusion_at_model_dimension σ K
    (ss.hConcentrated none) (-1) n 4 dim (e b) (native b)
  have restricted : ContMDiff (𝓡 4) J ∞ (fun y : U => init y.val) := by
    have sm := included.comp hs.contMDiff
    exact sm.congr initOn
  have initialSmooth : ContMDiffAt (𝓡 4) J ∞ init x :=
    contMDiffAt_subtype_iff.mp (restricted.contMDiffAt (x := xu))
  have initialClock : CoveredSpacetime.clock (init x) = -1 :=
    (congrArg CoveredSpacetime.clock (initOn xu)).trans (clock b (source xu))
  have alive : t-(-1) ∈ maximalIntegralCurveInterval Z (init x) := by
    rw [show init x = e b (source xu) from initOn xu]
    by_contra missing
    have same := (endpoint tt (source xu)).trans (maximalIntegralCurve_eq_of_not_mem missing)
    have eq := (clock tt (D tt (source xu))).symm.trans
      ((congrArg CoveredSpacetime.clock same).trans (clock b (source xu)))
    exact missing ((sub_eq_zero.mpr eq).symm ▸
      zero_mem_maximalIntegralCurveInterval ((smooth.of_le (by simp)) (e b (source xu))))
  refine ⟨init,U,inU,initialSmooth,initialClock,alive,?_,φ,hd,ht,O,inO,k,hk,pull,?_,potential⟩
  · intro r y hy
    rw [show init y = e b (source ⟨y,hy⟩) from initOn ⟨y,hy⟩]
    exact actualOrbit r ⟨y,hy⟩
  · intro y
    exact (represented y).symm.trans (actualOrbit tt ⟨y.val,sub y.property⟩)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
