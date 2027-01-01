/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualMovingNativeMetricOverlap
import RicciFlow.VolumeDichotomy.ClosedActualCalibratedPotentialOnMetricOverlap

/-! # A coherent regular action supplies both whole-overlap identities -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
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
/-- From the original slice embeddings, the same native vector field, and the
actual regular metric homothety, recover the metric and calibrated potential
identities on the entire open overlap with an arbitrary prescribed native chart. -/
theorem actual_coherent_metric_potential_on_whole_overlap
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let ss := P.original_strict_past_setting full conc
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let pot := coveredDistinguishedPotential S ord A n W
    let b : S.times := ⟨-1,show (-1 : ℝ) < 0 by norm_num,full.ge (by norm_num)⟩
    let d := nonterminalDensity ord S.conjugate
    ∀ (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
      (_ : ∀ (φ : S.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => pot (e (p.1,y))) p.2))
      [Nonempty (SliceManifold S.flow b 4)] [SigmaCompactSpace (SliceManifold S.flow b 4)]
      (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → S.flow.Slice b)
      (hj : Topology.IsOpenEmbedding j)
      (_distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
        edist (j x) (j y) = riemannianEDistOf M.metric x y)
      (V : Opens (SliceManifold S.flow b 4)) (_ : V = ⊤)
      (e : V → X)
      (_ : ∀ y, (CoveredRegularSpacetime.nativePoint (e y)).val =
        ⟨b,SliceManifold.toSlice b.2 y.val⟩)
      (t : S.times) (V' : Opens (SliceManifold S.flow t 4)) (D : V ≃ₘ⟮𝓡 4, 𝓡 4⟯ V')
      (_ : Diffeomorph.pullbackMetricCross ((SliceManifold.metric S.flow t 4).restrictOpen V') D =
        scaleMetric (-(t : ℝ)) (neg_pos.mpr t.2.1)
          ((SliceManifold.metric S.flow b 4).restrictOpen V))
      (e' : V' → X)
      (_ : ∀ y, (CoveredRegularSpacetime.nativePoint (e' y)).val =
        ⟨t,SliceManifold.toSlice t.2 y.val⟩)
      (_ : ∀ y, e' (D y) = maximalIntegralCurve Z (e y) ((t : ℝ)-(-1)))
      (f : M.M → ℝ)
      (_ : ∀ y, j y ∈ range (SliceManifold.toSlice (F := S.flow) (n := 4) b.2) →
        distinguishedUnitPotential (Q := Q) 4 full (j y) = f y)
      (φ : S.flow.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (hd : φ.dim = 4),
      let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := S.flow) b.2
        (by decide : 4 ≠ 0)
      let U : Opens M.M := ⟨j ⁻¹' range (SliceManifold.toSlice (F := S.flow) (n := 4) b.2),
        emb.isOpen_range.preimage hj.continuous⟩
      ∃ (source : U → V) (_ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ source)
        (O : Opens M.M) (sub : (O : Set M.M) ⊆ U) (k : O → φ.Carrier)
        (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k),
        (∀ y : U, SliceManifold.toSlice b.2 (source y).val = j y.val) ∧
        (∀ y : U, y.val ∈ O ↔ (D (source y)).val ∈ range (φ.toSliceManifold ht hd)) ∧
        (∀ y : O, (CoveredRegularSpacetime.nativePoint
          (maximalIntegralCurve Z (e (source ⟨y.val,sub y.property⟩)) ((t : ℝ)-(-1)))).val =
            φ.toSpaceTime (k y,⟨t,ht.1⟩)) ∧
        localPullMetric (φ.metric t) k hk =
          scaleMetric (-(t : ℝ)) (neg_pos.mpr t.2.1) (M.metric.restrictOpen O) ∧
        (fun y : O => -Real.log (pullFun φ id d (t,k y)) -
          (4 : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W) = fun y => f y.val - W := by
  intro S n A X J ss ord pot b d Z smooth field instN instS M j hj distances V whole e initial
    t V' D scale e' target endpoint f trace φ ht hd emb U
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated
    (ss.hConcentrated none)
  obtain ⟨source,hs,O,sub,k,hk,start,mem,hit,pull⟩ := actual_moving_native_metric_overlap
    S.flow b t (by decide : 0 < 4) M j hj distances V whole V' D (-(t : ℝ))
      (neg_pos.mpr t.2.1) scale φ ht hd
  have represented (y : O) : (CoveredRegularSpacetime.nativePoint
      (maximalIntegralCurve Z (e (source ⟨y.val,sub y.property⟩)) ((t : ℝ)-(-1)))).val =
        φ.toSpaceTime (k y,⟨t,ht.1⟩) := by
    rw [← endpoint,target]
    have same := congrArg (SliceManifold.toSlice t.2) (hit y)
    rw [SliceManifold.toSlice_toSliceManifold] at same
    exact congrArg (fun z => (⟨t,z⟩ : S.flow.SpaceTime)) same.symm
  have atStart (y : O) : (CoveredRegularSpacetime.nativePoint
      (e (source ⟨y.val,sub y.property⟩))).val = ⟨b,j y.val⟩ := by
    rw [initial,start]
  have potential := P.actual_calibrated_potential_on_metric_overlap dim full conc vanish good
    σ mono K W Z smooth field (O : Set M.M) (fun y => j y.val)
    (fun y => e (source ⟨y.val,sub y.property⟩)) atStart f
    (fun y => trace y.val (sub y.property)) φ ht.1 k represented
  exact ⟨source,hs,O,sub,k,hk,start,mem,represented,pull,potential⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
