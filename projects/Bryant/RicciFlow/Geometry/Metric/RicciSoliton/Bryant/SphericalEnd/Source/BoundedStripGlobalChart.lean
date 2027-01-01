/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BoundedStripPathSurvival
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGlobalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowCurvature

/-! # A single smooth flow chart on a complete uniformly regular physical strip -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p)
include D in
/-- The four-dimensional smooth slice manifold covers the entire native strict-past metric slice,
including at times where no metric identification was prescribed. -/
theorem RadiusAtlas.surjective_toSlice_of_positive_radius {t : (V).times} (ht : (t : ℝ) < 0)
    (hr : ∀ x, 0 < D.radius ⟨t, x⟩) :
    Function.Surjective (SliceManifold.toSlice (F := (V).flow) (t := t.val) (n := 4) t.2) := by
  intro x
  let z : (V).flow.SpaceTime := ⟨t, x⟩
  let w : (V).flow.regularPart :=
    ⟨z, D.isRegularPoint_of_positive_radius z ht (hr x)⟩
  obtain ⟨j,⟨q,r⟩,hz⟩ := D.mem_chart_of_positive_radius z ht (hr x)
  let φ := (D.chart j).lim
  have ht' : (r : ℝ) = t := congrArg (fun w : (V).flow.SpaceTime => (w.time : ℝ)) hz
  have hd : φ.dim = 4 := by
    let K := D.chart j
    obtain ⟨n,hn,_,hD⟩ := K.eventually_embedding.exists
    have hd := (B.supportedChart_pullMetric (D.index n) (K.chart n) ⟨r,hn r.2⟩
      (ht' ▸ ht) (K.toCarrier n q)).1
    have h := ((hD q).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (Euc K.lim.dim) = Module.finrank ℝ (Euc (K.chart n).dim) at h
    simpa only [finrank_euclideanSpace_fin,hd,K,φ] using h
  have hy := SliceManifold.exists_val_eq_of_toSpaceTime_eq w φ r.2 hz
  rw [hd] at hy
  obtain ⟨y, hy⟩ := hy
  refine ⟨y, ?_⟩
  have hmk : (⟨t, SliceManifold.toSlice t.2 y⟩ : (V).flow.SpaceTime) = ⟨t, x⟩ :=
    (SliceManifold.mk_toSlice t.2 y).trans (congrArg Subtype.val hy)
  exact eq_of_heq (SpaceTime.mk.inj hmk).2

include D in
/-- On a regular bounded-curvature strip, existence of a worldline connecting two negative times
through one point of the initial slice implies survival through every point of that slice. -/
private theorem RadiusAtlas.survival_whole_slice_of_curvature (hf : (V).flow.IsFutureContinuous)
    {t : (V).times} {s : ℝ} (ht : (t : ℝ) < 0) (hs : s < 0)
    (hr : ∀ z : (V).flow.SpaceTime, (z.time : ℝ) ∈ uIcc (t : ℝ) s → 0 < D.radius z)
    {C : ℝ} (hRm : ∀ φ : (V).flow.RegularChart, ∀ v ∈ uIcc (t : ℝ) s,
      v ∈ interior φ.times → ∀ y : φ.Carrier, curvDerivNorm 0 (φ.metric v) y ≤ C)
    (x y : SliceManifold (V).flow t 4)
    (hx : s ∈ ((V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
      (D.compatible none)).survivalTimes (x : (V).flow.regularPart)) :
    s ∈ ((V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
      (D.compatible none)).survivalTimes (y : (V).flow.regularPart) := by
  let j := SliceManifold.toSlice (F := (V).flow) (t := t.val) (n := 4) t.2
  have hjo := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := (V).flow) (t := t.val) t.2
    (by decide : (4 : ℕ) ≠ 0)
  let E := (Equiv.ofBijective j ⟨hjo.injective, D.surjective_toSlice_of_positive_radius ht
    (fun x => hr ⟨t, x⟩ left_mem_uIcc)⟩
    ).toHomeomorphOfContinuousOpen hjo.continuous hjo.isOpenMap
  have hi : IsLengthSpace ((V).flow.Slice t) := D.isIntrinsic hf t
  obtain ⟨γ, hγ⟩ := hi.hasApproxMidpoints.exists_path_lipschitzWith (j x) (j y) zero_lt_one
  let π := projIcc (0 : ℝ) 1 zero_le_one
  let α := E.symm ∘ γ ∘ π
  have hK : LipschitzWith (Real.toNNReal (dist (j x) (j y) + 1)) (j ∘ α) := by
    have hfun : j ∘ α = γ ∘ π := funext fun v => E.apply_symm_apply _
    rw [hfun]
    simpa using hγ.comp (LipschitzWith.projIcc zero_le_one)
  have h0 : α 0 = x := by
    change E.symm (γ (projIcc 0 1 _ 0)) = x
    rw [projIcc_left, show γ ⟨0, _⟩ = E x from γ.source, E.symm_apply_apply]
  have h1 : α 1 = y := by
    change E.symm (γ (projIcc 0 1 _ 1)) = y
    rw [projIcc_right, show γ ⟨1, _⟩ = E y from γ.target, E.symm_apply_apply]
  rw [← h1]
  exact survives_at_end_of_path_of_curvature (D.ordConnected none) (D.nontrivial none)
    (D.compatible none)
    (fun _ h => mem_Iic.mpr h.le)
    α (E.symm.continuous.comp (γ.continuous.comp (LipschitzWith.projIcc zero_le_one).continuous))
    ht hs (fun z hz => D.isRegularPoint_of_positive_radius z (hz.2.trans_lt (max_lt ht hs))
      (hr z hz)) hRm hK (h0.symm ▸ hx)


/-- If all points of a physical negative-time interval have positive original
curvature radius and every regular-chart metric has a uniform curvature bound there,
one four-dimensional regular chart covers every point of every slice of the interval.
The chart follows the actual spacetime worldlines. -/
theorem RadiusAtlas.exists_global_chart_on_bounded_strip (hf : (V).flow.IsFutureContinuous)
    {J : Set ℝ} (hJ : J.OrdConnected) (ho : IsOpen J) (hneg : J ⊆ Iio (0 : ℝ))
    {b : ℝ} (hb : b ∈ J)
    (hr : ∀ z : (V).flow.SpaceTime, (z.time : ℝ) ∈ J → 0 < D.radius z)
    {C : ℝ} (hRm : ∀ φ : (V).flow.RegularChart, ∀ v ∈ J, v ∈ interior φ.times →
      ∀ y : φ.Carrier, curvDerivNorm 0 (φ.metric v) y ≤ C) :
    ∃ φ : (V).flow.RegularChart, φ.dim = 4 ∧ φ.times = J ∧
      ∀ r : φ.times, Function.Bijective (φ.slice r) := by
  let 𝒮 := (V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
    (D.compatible none)
  have hJI : J ⊆ (V).times := fun r h => mem_Iic.mpr (hneg h).le
  have hreg (z : (V).flow.SpaceTime) (h : (z.time : ℝ) ∈ J) :=
    D.isRegularPoint_of_positive_radius z (hneg h) (hr z h)
  have hbase (t : (V).times) (h : (t : ℝ) ∈ J) := D.surjective_toSlice_of_positive_radius
    (t := t) (hneg h) (fun x => hr ⟨t, x⟩ h)
  have hsur (x : (V).flow.regularPart) (hx : (x.val.time : ℝ) ∈ J) : J ⊆ 𝒮.survivalTimes x := by
    apply RicciFlowSpacetime.survival_of_whole_slices (S := 𝒮) hJI ho hJ.isPreconnected _ _ x hx
    · intro r h
      let t : (V).times := ⟨r,hJI h⟩
      let z : (V).flow.SpaceTime := ⟨t,((V).nonempty_slice t).some⟩
      exact ⟨⟨z,hreg z h⟩,rfl⟩
    · intro y z he hy r hy' h
      let t := y.val.time
      have hfull := hbase t hy
      obtain ⟨v,hv⟩ := SliceManifold.exists_val_of_surjective_toSlice hfull y rfl
      obtain ⟨w,hw⟩ := SliceManifold.exists_val_of_surjective_toSlice hfull z he.symm
      have hsub := hJ.uIcc_subset hy hy'
      exact hw ▸ D.survival_whole_slice_of_curvature hf (hneg hy) (hneg hy')
        (fun z hz => hr z (hsub hz)) (fun φ s hs => hRm φ s (hsub hs)) v w (hv.symm ▸ h)
  obtain ⟨φ,hd,ht,hφ⟩ := exists_surjective_regularChart_of_survival (D.ordConnected none)
    (D.nontrivial none) (D.compatible none) hJ ho hJI hb hreg (hbase ⟨b,hJI hb⟩ hb) hsur
  exact ⟨φ,hd,ht,fun r => ⟨φ.injective_slice r,hφ r⟩⟩


include D in
/-- An almost-everywhere interval of round metric slices forces a genuine global smooth
parabolic chart on both sides of its upper endpoint. Every actual slice map is
bijective, including at exceptional times, and the chart has bounded curvature. -/
theorem RadiusAtlas.exists_global_chart_across_round_window (hf : (V).flow.IsFutureContinuous)
    {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hround : ∀ᵐ t : ℝ, ∀ ht : t ∈ Ioo a b,
      ∃ θ : (V).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z)) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∃ φ : (V).flow.RegularChart,
      φ.dim = 4 ∧ φ.times = Ioo (b - δ) (b + δ) ∧ b + δ < 0 ∧
      (∀ r : φ.times, Function.Bijective (φ.slice r)) ∧
      ∀ t ∈ φ.times, ∀ y : φ.Carrier, curvDerivNorm 0 (φ.metric t) y ≤ C := by
  obtain ⟨δ,c,hδ,hc,hneg,hr,hR⟩ := D.exists_bounded_curvature_after_round_window hab hb hround
  let J := Ioo (b-δ/2) (b+δ/2)
  have hsub : J ⊆ Icc (b-δ/2) (b+δ) := fun s hs => ⟨hs.1.le,by linarith [hs.2]⟩
  obtain ⟨φ,hd,ht,hφ⟩ := D.exists_global_chart_on_bounded_strip hf
    (J := J) ordConnected_Ioo isOpen_Ioo (fun s hs => (hsub hs).2.trans_lt hneg)
    (b := b) (show b ∈ J by constructor <;> linarith)
    (fun z hz => (ENNReal.ofReal_pos.mpr hc).trans_le (hr z (hsub hz)).1)
    (fun ψ t hs => hR ψ t (hsub hs))
  refine ⟨δ/2,by positivity,(c/2)⁻¹^2,φ,hd,ht,by linarith,hφ,?_⟩
  intro t h y
  have ho : IsOpen φ.times := ht ▸ isOpen_Ioo
  exact hR φ t (hsub (ht ▸ h)) (ho.interior_eq.symm ▸ h) y

end BryantBlueprint.PhysicalSourceSlabs
