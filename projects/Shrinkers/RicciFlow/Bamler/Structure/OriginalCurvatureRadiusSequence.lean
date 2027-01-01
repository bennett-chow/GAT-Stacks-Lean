/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence
import RicciFlow.Bamler.MetricFlow.SupportPointSelection
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import Mathlib.Topology.LocallyConstant.Basic
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalDistance
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.MeasureTheory.WassersteinOne.AmbientOptimalCoupling
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.Regularity.CurvatureRadiusSequence
import RicciFlow.Bamler.MetricFlow.SingletonTerminalConvergence
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
/-! # Original curvature-radius sequence comparison

III, arXiv2009.03243v2, `Cl_rrm_RRstar_conv_b`. Actual original Ricci flows and
kernels supply the support geometry. Compact convergence supplies the completed-II
Setting after singleton-terminal insertion. Actual smooth convergence gives
spatial proximity through a further-subsequence chart argument; the general
space/time curvature-radius modulus then compares both extended extrema.
The positive-dimensional connected source and closed-end regular-chart interface
qualifications remain explicit; this theorem is not full Section15 acceptance.
-/
universe u v w
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
open DifferentialGeometry.Geometry.Metric in
private theorem chart_spatial_proximity (K : ConvergenceChart P C J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior
    K.lim.times)
    (p : K.lim.Carrier) {q : ℕ → K.lim.Carrier} {t : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : t k ∈ (K.chart k).times,
      edist ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k p))
        ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k (q k))) < ENNReal.ofReal ε := by
  obtain ⟨R, hR, _, δ, hδ, _, hb⟩ := K.exists_local_eventually_edist_le ht₀ p
  have htime : ∀ᶠ k in atTop, t k ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ht.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hqR := hq.eventually (eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr hR))
  have hqε := hq.eventually (eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr (half_pos hε)))
  filter_upwards [hb, htime, hqR, hqε] with k hbk htk hRk hεk hk
  obtain ⟨hw, hh⟩ := hbk
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p (q k) :=
      hh ⟨t k, htk⟩ (q k) hRk
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top hεk
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end Bamler.MetricFlow.SmoothConvergence


namespace Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private theorem original_chart_proximity {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ D k, ∃ s ∈ D k, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k) T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k) := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ (κ : ℕ → ℕ) {A J : Set ℝ}
      (C : Correspondence.{u, v} (fun o => (P (o.map κ)).flow) A)
      (Q : ConvergenceChart (fun o => P (o.map κ)) C J) (p : Q.lim.Carrier) {t₀ : ℝ}
      (ht₀ : t₀ ∈ interior Q.lim.times), t₀ < T →
      ∀ (xs ys : ∀ k, (sources (κ k)).flow.SpaceTime),
      C.PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset
            ht₀⟩)) xs o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset
            ht₀⟩)) xs o).point) J →
      C.PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset
            ht₀⟩)) ys o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset
            ht₀⟩)) ys o).point) J →
      Tendsto (fun k => riemannianEDistOf (g (κ k) (xs k).time)
        (xs k).point.val (ys k).point.val) atTop (𝓝 0) := by
  intro sources domains P κ A J C Q p t₀ ht₀ htT xs ys hx hy
  obtain ⟨qx, hex, hqx⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ xs).mp hx
  obtain ⟨qy, hey, hqy⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ ys).mp hy
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds ht₀) (isOpen_Iio.mem_nhds htT))
  let a := t₀ - δ / 2
  let b := t₀ + δ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hwindow : Icc a b ⊆ interior Q.lim.times ∩ Iio T := by
    intro z hz
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a, b] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hbT : b < T := (hwindow ⟨hab, le_rfl⟩).2
  have hstage : ∀ᶠ k in atTop, Icc a b ⊆ (Q.chart k).openTimes := by
    filter_upwards [Q.eventually_embedding] with k hk z hz
    have hzlim := (hwindow hz).1
    exact ⟨hk.1 (interior_subset hzlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hzlim) hk.1)⟩
  have hhood : Icc a b ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hxtime : ∀ᶠ k in atTop, (qx k).2 ∈ Icc a b := ((continuous_snd.tendsto (p, t₀)).comp
      hqx).eventually hhood
  have hytime : ∀ᶠ k in atTop, (qy k).2 ∈ Icc a b := ((continuous_snd.tendsto (p, t₀)).comp
      hqy).eventually hhood
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨d, -, hd, hdε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hdpos : 0 < d := ENNReal.ofReal_pos.mp hd
  have hpx := chart_spatial_proximity Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqx)
      ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hdpos)
  have hpy := chart_spatial_proximity Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqy)
      ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hdpos)
  filter_upwards [hex, hey, hstage, hxtime, hytime, hpx, hpy] with k hxk hyk hsk hxw hyw hpxk hpyk
  obtain ⟨hkx, -, hxeq⟩ := hxk
  obtain ⟨hky, -, hyeq⟩ := hyk
  have hxt : (qx k).2 = ((xs k).time : ℝ) :=
    congrArg (fun z : (sources (κ k)).flow.SpaceTime => (z.time : ℝ)) hxeq
  have hxp : ((Q.chart k).slice ⟨(qx k).2, hkx⟩ (Q.toCarrier k (qx k).1)).val =
      (xs k).point.val := congrArg (fun z : (sources (κ k)).flow.SpaceTime => z.point.val) hxeq
  have hyp : ((Q.chart k).slice ⟨(qy k).2, hky⟩ (Q.toCarrier k (qy k).1)).val =
      (ys k).point.val := congrArg (fun z : (sources (κ k)).flow.SpaceTime => z.point.val) hyeq
  have hw := original_support_worldline (hi (κ k)) (hleft (κ k)) (hf (κ k)) (hK (κ k))
    (hT (κ k)) (pole (κ k)) (Q.chart k) hsk hbT (Q.toCarrier k (qy k).1)
    ⟨(qx k).2, hxw⟩ ⟨(qy k).2, hyw⟩
  have hyp' : ((Q.chart k).slice ⟨(qx k).2, hkx⟩ (Q.toCarrier k (qy k).1)).val =
      (ys k).point.val := hw.trans hyp
  let center : M (κ k) := ((Q.chart k).slice ⟨(qx k).2, hkx⟩ (Q.toCarrier k p)).val
  have hdx : riemannianEDistOf (g (κ k) (qx k).2) center (xs k).point.val < ENNReal.ofReal (d/2)
      := by
    have hh := hpxk hkx
    change riemannianEDistOf (g (κ k) (qx k).2) center
      ((Q.chart k).slice ⟨(qx k).2, hkx⟩ (Q.toCarrier k (qx k).1)).val < _ at hh
    rwa [hxp] at hh
  have hdy : riemannianEDistOf (g (κ k) (qx k).2) center (ys k).point.val < ENNReal.ofReal (d/2)
      := by
    have hh := hpyk hkx
    change riemannianEDistOf (g (κ k) (qx k).2) center
      ((Q.chart k).slice ⟨(qx k).2, hkx⟩ (Q.toCarrier k (qy k).1)).val < _ at hh
    rwa [hyp'] at hh
  rw [← hxt]
  have htri := riemannianEDistOf_triangle (g (κ k) (qx k).2) (xs k).point.val center (ys
      k).point.val
  rw [riemannianEDistOf_comm (g (κ k) (qx k).2) (xs k).point.val center] at htri
  have hsmall := htri.trans_lt (ENNReal.add_lt_add hdx hdy)
  have hsum : ENNReal.ofReal (d/2) + ENNReal.ofReal (d/2) = ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add (half_pos hdpos).le (half_pos hdpos).le]
    congr 1
    ring
  rw [hsum] at hsmall
  exact hsmall.le.trans hdε.le
end Bamler.MetricFlow.SmoothConvergence


namespace Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
private theorem original_setting_radius {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : IsGreatest Pinf.times T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : Correspondence.{u, v} (fun o => (P o).flow) A)
      {H : ℝ≥0} (_hSetting : Setting P C J H)
      (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : Pinf.flow.SpaceTime),
      IsSmoothAt C J hI hIn hcompat xInf → (xInf.time : ℝ) < T →
      ∀ (xs ys : ∀ k, (sources k).flow.SpaceTime),
      C.PointConvergesWithin
        (fun o => (extend (P := P) xInf xs o).time)
        (fun o => (extend (P := P) xInf xs o).point) J →
      C.PointConvergesWithin
        (fun o => (extend (P := P) xInf ys o).time)
        (fun o => (extend (P := P) xInf ys o).point) J →
      liminf (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time) atTop =
        liminf (fun k => curvatureRadius (S k) (ys k).point.val (ys k).time) atTop ∧
      limsup (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time) atTop =
        limsup (fun k => curvatureRadius (S k) (ys k).point.val (ys k).time) atTop := by
  intro sources domains P A J C H hSetting hI hIn hcompat xInf hSmooth htT xs ys hx hy
  have hbelow : ∃ s ∈ Iinf, (xInf.time : ℝ) < s := ⟨T, Pinf.subset hTInf.1, htT⟩
  have huni := uniformChartAt_of_export hI hIn hcompat
    (lemma923_chart_uniform_bounded hSetting hI hIn hcompat) xInf hSmooth hbelow
  obtain ⟨W, hW, hcharts⟩ := huni
  have hprox : Tendsto (fun k => riemannianEDistOf ((S k).base.metric (xs k).time)
      (xs k).point.val (ys k).point.val) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply eventually_of_forall_subseq
    intro σ hσ
    obtain ⟨ns, hns, Q, hcover, _⟩ := hcharts σ hσ
    let κ := σ ∘ ns
    have hκ : StrictMono κ := hσ.comp hns
    obtain ⟨⟨p, t⟩, hpt⟩ := hcover (mem_of_mem_nhds hW)
    have htime : (t : ℝ) = xInf.time :=
      congrArg (fun z : Pinf.flow.SpaceTime => (z.time : ℝ)) hpt
    have htT' : (t : ℝ) < T := htime.trans_lt htT
    have hti := Q.mem_interior_times (hSetting.comp_strictMono hκ) p t.2 hTInf.1 htT'
    have hxκ := (pointConvergesWithin_congr (C := C.reindex (Option.map κ))
      (extend_comp (P := P) κ xInf xs) J).mp
      (hx.comp_strictMono hκ)
    have hyκ := (pointConvergesWithin_congr (C := C.reindex (Option.map κ))
      (extend_comp (P := P) κ xInf ys) J).mp
      (hy.comp_strictMono hκ)
    rw [← hpt] at hxκ hyκ
    have hd := original_chart_proximity hi hleft hf hK hT pole
      Pinf κ (C.reindex (Option.map κ)) Q p hti htT'
      (fun k => xs (κ k)) (fun k => ys (κ k)) hxκ hyκ
    exact ⟨ns, hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  have hS (k : ℕ) : IsSolutionOn (S k) := by
    obtain ⟨a, ha, haT⟩ := hleft k T (hT k).1
    exact (hf k).isSolutionOn_of_ordConnected (hi k) haT ((hi k).out ha (hT k).1)
  have hgap : Tendsto (fun k => |((ys k).time : ℝ) - (xs k).time|) atTop (𝓝 0) := by
    simpa only [extend, sub_self, abs_zero] using (hy.1.sub hx.1).abs
  exact curvatureRadius_liminf_limsup_eq_of_tendsto S hS hi hreg
    (fun k => (xs k).point.val) (fun k => (ys k).point.val)
    (fun k => (ys k).time) (fun k => (xs k).time)
    (Eventually.of_forall fun k => ⟨(ys k).time.2, (xs k).time.2⟩) hgap hprox
end Bamler.MetricFlow.SmoothConvergence

open DifferentialGeometry RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace Bamler.SmoothFlow
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

private theorem original_terminal_setting {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ D k, ∃ s ∈ D k, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k) T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k) := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
        Setting P C' {T} (bamlerHn n) ∧
        ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
          (t none : ℝ) < T → C.PointConvergesWithin t x ∅ →
            C'.PointConvergesWithin t x {T} := by
  intro sources domains P C hconv
  obtain ⟨C', hSetting, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  refine ⟨C', hSetting, ?_⟩
  intro t x _ht hx
  have he : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      C'.PointConvergesWithin t x {T} ↔ C.PointConvergesWithin t x ∅ := by
    have hh := hiff id
    rw [Option.map_id] at hh
    exact hh
  exact (he t x).mpr hx
end Bamler.SmoothFlow

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.SmoothConvergence
private theorem smoothness_transport {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A
    J J' : Set ℝ}
    (C C' : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (T : ℝ)
    (htrans : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      (t none : ℝ) < T → C.PointConvergesWithin t x J → C'.PointConvergesWithin t x J')
    (xInf : (P none).flow.SpaceTime) (ht : (xInf.time : ℝ) < T)
    (h : IsSmoothAt C J hI hIn hcompat xInf) : IsSmoothAt C' J' hI hIn hcompat xInf := by
  obtain ⟨W⟩ := h
  exact ⟨{
    scale := W.scale
    scale_pos := W.scale_pos
    point := W.point
    converges := htrans _ _ ht W.converges
    regular := W.regular
    unscathed := W.unscathed
    curvature := W.curvature
    volume := W.volume
    terminal := W.terminal }⟩
end Bamler.MetricFlow.SmoothConvergence
namespace Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
private theorem original_supported_radius {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : IsGreatest Pinf.times T)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : Pinf.flow.SpaceTime),
      IsSmoothAt C ∅ hI hIn hcompat xInf → (xInf.time : ℝ) < T →
      ∀ (xs ys : ∀ k, (sources k).flow.SpaceTime),
      C.PointConvergesWithin
        (fun o => (extend (P := P) xInf xs o).time)
        (fun o => (extend (P := P) xInf xs o).point) ∅ →
      C.PointConvergesWithin
        (fun o => (extend (P := P) xInf ys o).time)
        (fun o => (extend (P := P) xInf ys o).point) ∅ →
      liminf (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time) atTop =
        liminf (fun k => curvatureRadius (S k) (ys k).point.val (ys k).time) atTop ∧
      limsup (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time) atTop =
        limsup (fun k => curvatureRadius (S k) (ys k).point.val (ys k).time) atTop := by
  intro sources domains P C hconv hI hIn hcompat xInf hSmooth htT xs ys hx hy
  have hTop : IsGreatest Iinf T := ⟨Pinf.subset hTInf.1, fun t ht => hTInf.2 (hfull ht)⟩
  obtain ⟨C', hSetting, htrans⟩ := original_terminal_setting hi hleft hf hK hT pole Pinf
    hfull hiInf hleftInf hHInf hTop hsingle C hconv
  have hSmooth' := smoothness_transport C C' hI hIn hcompat T htrans xInf htT hSmooth
  have hx' := htrans _ _ htT hx
  have hy' := htrans _ _ htT hy
  exact original_setting_radius S hreg hi hleft hf hK hT pole Pinf hTInf
    C' hSetting hI hIn hcompat xInf hSmooth' htT xs ys hx' hy'
end Bamler.MetricFlow.SmoothConvergence



namespace Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
/-- Original points converging to the same strict-past smooth limit point have
identical extended curvature-radius liminf and limsup. The comparison is on the
original Ricci-flow metrics and original source times. The supported Setting and
terminal-retained correspondence are constructed from actual compact convergence. -/
theorem curvatureRadius_liminf_limsup_eq_of_original_pointConverges {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : IsGreatest Pinf.times T)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hsingle : Pinf.HasSingletonSlice T) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (pole k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full Iinf),
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
            Iinf)).fDistanceWithin (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (C' : Correspondence.{u, v} (fun o => (P o).flow) Iinf),
      HEq C' (C.restrictSourceSupport μ) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : Pinf.flow.SpaceTime),
      IsSmoothAt C' ∅ hI hIn hcompat xInf → (xInf.time : ℝ) < T →
      ∀ (tx ty : ∀ k, (D k).carrier) (x y : ∀ k, M k),
      C.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => tx k)
        (fun o => match o with | none => xInf.point | some k => x k) ∅ →
      C.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => ty k)
        (fun o => match o with | none => xInf.point | some k => y k) ∅ →
      liminf (fun k => curvatureRadius (S k) (x k) (tx k)) atTop =
        liminf (fun k => curvatureRadius (S k) (y k) (ty k)) atTop ∧
      limsup (fun k => curvatureRadius (S k) (x k) (tx k)) atTop =
        limsup (fun k => curvatureRadius (S k) (y k) (ty k)) atTop := by
  intro F μ sources domains P full C hincl hdist C' heC hI hIn hcompat xInf hSmooth htT tx ty x y
      hx hy
  obtain ⟨C0, hC0, _, hconv0, hpoint⟩ := exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have he : C0 = C' := eq_of_heq (hC0.trans heC.symm)
  subst C0
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C' ∅ := by
    apply hconv0 ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simp only [empty_inter]
      convert hdist a b hab using 1
      funext k
      rfl
  have hsupport (k : ℕ) (s : (D k).carrier) (hs : (s : ℝ) < T) :
      (Measure.support ((μ k |>.probability s) : Measure ((F k).Slice s))) = univ := by
    rw [ConjugateHeatFlow.support_eq_sliceSupport (F k) (μ k) s ⟨T, (hT k).1⟩ hs]
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ (hi k) _ _ _
      (t := ⟨T, (hT k).1⟩) hs
  have select (t : ∀ k, (D k).carrier) (z : ∀ k, M k)
      (hz : C.PointConvergesWithin
        (fun o => match o with | none => xInf.time | some k => t k)
        (fun o => match o with | none => xInf.point | some k => z k) ∅) :
      ∃ zs : ∀ k, (sources k).flow.Slice (t k),
        (∀ᶠ k in atTop, (zs k).val = z k) ∧
        C'.PointConvergesWithin
          (fun o => match o with | none => xInf.time | some k => t k)
          (fun o => match o with | none => xInf.point | some k => zs k) ∅ := by
    have hmem : ∀ᶠ k in atTop, z k ∈ ((μ k).probability (t k) : Measure ((F k).Slice (t
        k))).support := by
      filter_upwards [hz.1.eventually (eventually_lt_nhds htT)] with k hk
      exact Set.eq_univ_iff_forall.mp (hsupport k (t k) hk) (z k)
    let times : ∀ o, (P o).times := fun o => match o with | none => xInf.time | some k => t k
    obtain ⟨zs, hzs, hzc⟩ := C.exists_sourceSupport_pointConvergesWithin_of_eventually_mem
      μ times xInf.point z ∅ hz hmem
    refine ⟨zs, hzs, (hpoint times xInf.point zs ∅).mpr ?_⟩
    exact (C.restrictSourceSupport_pointConvergesWithin_iff μ times xInf.point zs ∅).mp hzc
  obtain ⟨xs, hxs, hxc⟩ := select tx x hx
  obtain ⟨ys, hys, hyc⟩ := select ty y hy
  let xs' : ∀ k, (sources k).flow.SpaceTime := fun k => ⟨tx k, xs k⟩
  let ys' : ∀ k, (sources k).flow.SpaceTime := fun k => ⟨ty k, ys k⟩
  have hh := original_supported_radius S hreg hi hleft hf hK hT pole Pinf hTInf
    hfull hiInf hleftInf hHInf hsingle C' hconv hI hIn hcompat xInf hSmooth htT xs' ys' hxc hyc
  have hex : (fun k => curvatureRadius (S k) (xs k).val (tx k)) =ᶠ[atTop]
      (fun k => curvatureRadius (S k) (x k) (tx k)) :=
    hxs.mono fun k hk => congrArg (fun q => curvatureRadius (S k) q (tx k)) hk
  have hey : (fun k => curvatureRadius (S k) (ys k).val (ty k)) =ᶠ[atTop]
      (fun k => curvatureRadius (S k) (y k) (ty k)) :=
    hys.mono fun k hk => congrArg (fun q => curvatureRadius (S k) q (ty k)) hk
  exact ⟨(liminf_congr hex).symm.trans (hh.1.trans (liminf_congr hey)),
    (limsup_congr hex).symm.trans (hh.2.trans (limsup_congr hey))⟩

/-- Actual smooth convergence at a strict-past original limit point implies regularity.
The supported Setting and retained terminal time are constructed from compact convergence. -/
theorem mem_regularPart_of_original_isSmoothAt {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ (D k), ∃ s ∈ (D k), s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k) T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : IsGreatest Pinf.times T)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hsingle : Pinf.HasSingletonSlice T) :
    let F : ∀ k, MetricFlow.{u} (D k) :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (pole k)
    let sources : ∀ k, MetricFlowPair.{u} (D k) :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k))
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full Iinf),
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ (D k)) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
            Iinf)).fDistanceWithin (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (C' : Correspondence.{u, v} (fun o => (P o).flow) Iinf),
      HEq C' (C.restrictSourceSupport μ) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : Pinf.flow.SpaceTime),
      IsSmoothAt C' ∅ hI hIn hcompat xInf → (xInf.time : ℝ) < T →
      xInf ∈ Pinf.flow.regularPart := by
  intro F μ sources domains P full C hincl hdist C' heC hI hIn hcompat xInf hSmooth htT
  obtain ⟨C0, hC0, _, hconv0, _⟩ := exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have he : C0 = C' := eq_of_heq (hC0.trans heC.symm)
  subst C0
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C' ∅ := by
    apply hconv0 ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simp only [empty_inter]
      convert hdist a b hab using 1
      funext k
      rfl
  have hTop : IsGreatest Iinf T := ⟨Pinf.subset hTInf.1, fun t ht => hTInf.2 (hfull ht)⟩
  obtain ⟨C2, hSetting, htrans⟩ := original_terminal_setting hi hleft hf hK hT pole Pinf
    hfull hiInf hleftInf hHInf hTop hsingle C' hconv
  have hSmooth2 := smoothness_transport C' C2 hI hIn hcompat T htrans xInf htT hSmooth
  exact (lemma923_chart_uniform_bounded hSetting hI hIn hcompat xInf hSmooth2
    ⟨T, Pinf.subset hTInf.1, htT⟩).1
end Bamler.MetricFlow.SmoothConvergence

namespace Bamler.MetricFlow.Correspondence
private theorem pointTimeCongr {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    {A J : Set ℝ} (C : Correspondence.{u, v} F A)
    {T U : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)} {y : ∀ o, (F o).Slice (U o)}
    (hT : T = U) (hx : HEq x y) :
    C.PointConvergesWithin T x J ↔ C.PointConvergesWithin U y J := by
  cases hT
  cases hx
  rfl

/-- Compact convergence of original kernels supplies original point representatives,
with the target time eventually unchanged. No representative is assumed. -/
theorem exists_original_pointConvergesWithin_of_compactConvergence {Iinf : Set ℝ} (Pinf :
  MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) (hiInf : Iinf.OrdConnected)
    (hne : ∀ k, (D k).Nonempty) {H : ℝ≥0}
    (hHInf : Pinf.flow.IsHConcentrated H) (hH : ∀ k, (F k).IsHConcentrated H) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full Iinf),
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ D k) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
          Iinf)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ zInf : Pinf.flow.SpaceTime,
      ∃ (t : ∀ k, D k) (x : ∀ k, (F k).Slice (t k)),
        C.PointConvergesWithin (fun o => match o with | none => zInf.time | some k => t k)
          (fun o => match o with | none => zInf.point | some k => x k) ∅ ∧
        ∀ᶠ k in atTop, (t k : ℝ) = zInf.time := by
  intro domains P full C hincl hdist zInf
  obtain ⟨C0, _, _, hconv0, hpoint⟩ := exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ := by
    apply hconv0 ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simp only [empty_inter]
      convert hdist a b hab using 1
      funext k
      rfl
  have hHall : ∀ o, (P o).flow.IsHConcentrated H := by
    intro o
    cases o with
    | none => exact hHInf
    | some k => exact (hH k).restrictSupport (μ k)
  obtain ⟨z, hz0, hz, ht⟩ := hconv.exists_pointConvergesWithin_of_full_times hiInf
    (fun _ => subset_rfl) hne hHall zInf
  subst zInf
  refine ⟨fun k => (z (some k)).time, fun k => (z (some k)).point.val, ?_, ht⟩
  have hs : C0.PointConvergesWithin (fun o => (z o).time)
      (fun o => match o with | none => (z none).point | some k => (z (some k)).point) ∅ :=
    by
      have he : (fun o => (z o).point) =
          (fun o => match o with | none => (z none).point | some k => (z (some k)).point) := by
        funext o
        cases o <;> rfl
      exact (congrArg (fun pts : ∀ o, (P o).flow.Slice (z o).time =>
        C0.PointConvergesWithin (fun o => (z o).time) pts ∅) he).mp hz
  have hc := (hpoint (fun o => (z o).time) (z none).point
    (fun k => (z (some k)).point) ∅).mp hs
  apply (pointTimeCongr C ?_ ?_).mp hc
  · funext o
    cases o <;> rfl
  · apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl
end Bamler.MetricFlow.Correspondence
