/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSmoothConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCanonicalWorldline

/-! # Time-uniform comparisons of the first blowup in the actual canonical gauge -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H hB he in
/-- A single first-limit chart yields simultaneous time-independent spatial embeddings
into the original closed manifolds and into the actual canonical steady flow.
In these common coordinates the spatial metric jets converge uniformly in time. -/
theorem firstBlowup_parabolic_comparison
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    {c d : ℝ} (hcd : Icc c d ⊆ interior K.lim.times) (hd : d < b)
    (x : K.lim.Carrier) (r : Icc c d) :
    letI := H.connected
    let gcan := canonicalMetricFamily g (-f) 0 H.complete H.steady
    let τ : Iio (0 : ℝ) :=
      ⟨r, P.subset (hW (K.lim.times_subset (interior_subset (hcd r.2))))⟩
    let π (z : K.lim.Carrier) := (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady r).symm
      ((e τ).symm (K.lim.slice ⟨r, interior_subset (hcd r.2)⟩ z).val)
    Function.Injective π ∧ ∃ hπ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ π,
      ∀ Z : Set K.lim.Carrier, IsCompact Z → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ (σ : K.lim.Carrier → S.Space)
          (hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ σ), Function.Injective σ ∧
          (∀ q : Icc c d, ∃ hq : (q : ℝ) ∈ (K.chart n).times,
            ∀ z, σ z = ((K.chart n).slice ⟨q, hq⟩ (K.toCarrier n z)).val) ∧
          ∀ q : Icc c d, metricDerivNormSupOn Z m
            (localPullMetric (B.metric (ρ n) q) σ hσ)
            (localPullMetric (gcan q) π hπ) (localPullMetric (gcan q) π hπ) < ε := by
  let := H.connected
  intro gcan τ π
  have hopen : Icc c d ⊆ K.lim.openTimes := fun z hz =>
    ⟨interior_subset (hcd hz), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds (hcd hz)) interior_subset)⟩
  obtain ⟨hi, hπ, hm⟩ := H.firstBlowup_canonical_metric_in_fixed_chart hB hdom e he hb q hW hT
    K.lim hopen hd x r
  refine ⟨hi, hπ, ?_⟩
  intro Z hZ m ε hε
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  have hleft (q : ℝ) (hq : q ∈ Ioc a b) : ∃ v ∈ Ioc a b, v < q := by
    obtain ⟨v, hv, hvq⟩ := exists_between hq.1
    exact ⟨v, ⟨hv, hvq.le.trans hq.2⟩, hvq⟩
  filter_upwards [K.eventually_embedding,
    K.metric_tendsto Z hZ c d (hcd.trans interior_subset) m ε hε] with n hn hclose
  let t' (q : Icc c d) : (K.chart n).times := ⟨q, hn.1 (interior_subset (hcd q.2))⟩
  let F (q : Icc c d) : (K.chart n).Carrier → S.Space := fun z => ((K.chart n).slice (t' q) z).val
  have ho : Icc c d ⊆ (K.chart n).openTimes := fun q hq =>
    ⟨hn.1 (interior_subset (hcd hq)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds (hcd hq)) (interior_subset.trans hn.1))⟩
  have hconst (q : Icc c d) : F r = F q := funext fun y =>
    original_support_worldline ordConnected_Ioc hleft (B.ricci (ρ n)) (B.rescaled (ρ n))
      B.greatest (B.physicalPole (ρ n)) (K.chart n) ho hd y r q
  have hh (q : Icc c d) := B.stageChart_pullMetric B.rescaled (ρ n) (K.chart n) (t' q)
    (q.2.2.trans_lt hd) (K.toCarrier n x)
  let σ := F r ∘ K.toCarrier n
  have hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ σ :=
    isLocalDiffeomorph_comp (hh r).2.2.choose hn.2.2
  refine ⟨σ, hσ, (hh r).2.1.comp hn.2.1, fun q => ⟨(t' q).2,
    fun z => congrFun (hconst q) (K.toCarrier n z)⟩, ?_⟩
  intro q
  have href : localPullMetric (gcan q) π hπ = K.lim.metric q := hm q
  rw [href]
  have heq : σ = F q ∘ K.toCarrier n := congrArg (fun f => f ∘ K.toCarrier n) (hconst q)
  have hstage : localPullMetric (B.metric (ρ n) q) σ hσ =
      localPullMetric ((K.chart n).metric q) (K.toCarrier n) hn.2.2 := by
    revert hσ
    rw [heq]
    intro hσ
    refine (localPullMetric_comp _ (F q) (K.toCarrier n) (hh q).2.2.choose hn.2.2 _).symm.trans ?_
    exact congrArg (fun g => localPullMetric g (K.toCarrier n) hn.2.2) (hh q).2.2.choose_spec
  rw [hstage]
  exact hclose.choose_spec q q.2

end BryantBlueprint.SmoothCylindricalModel
