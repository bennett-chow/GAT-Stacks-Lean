/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartMovingMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import RicciFlow.Geometry.Metric.Convergence.CompactImageDiameter

/-! # Actual closed spatial charts and their distinguished mass at varying times -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint.PhysicalSourceSlabs
open DifferentialGeometry.CheegerGromovCompactness
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K : ConvergenceChart (B.subsequencePairs ρ) C J)
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The physical stage chart map at a chosen time, extended before the eventual
inclusion of that time in the stage chart. -/
def chartPointAt (n : ℕ) (s : ℝ) (x : K.lim.Carrier) : S.Space := by
  classical
  exact if hs : s ∈ (K.chart n).times then ((K.chart n).slice ⟨s,hs⟩ (K.toCarrier n x)).val
    else (S.coords (R.physicalPoleTime (B.index (ρ n)))).symm (R.physicalPole (B.index (ρ n)))

theorem chartPointAt_of_mem (n : ℕ) {s : ℝ} (hs : s ∈ (K.chart n).times)
    (x : K.lim.Carrier) :
    B.chartPointAt K n s x = ((K.chart n).slice ⟨s,hs⟩ (K.toCarrier n x)).val := by
  unfold chartPointAt
  exact dite_eq_left hs

/-- The smooth stage embeddings are physically injective and pull the original
closed metrics at the varying times back to the intrinsic convergence metrics. -/
theorem eventually_chartPointAt_pullMetric {r : ℕ → ℝ} {t : ℝ}
    (ht : t ∈ interior K.lim.times) (hr : Tendsto r atTop (𝓝 t)) (x : K.lim.Carrier) :
    ∀ᶠ n in atTop, Function.Injective (B.chartPointAt K n (r n)) ∧
      ∃ h : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (B.chartPointAt K n (r n)),
        localPullMetric (R.physicalMetricFamily (B.index (ρ n)) (r n))
          (B.chartPointAt K n (r n)) h = K.pulledMetricAt n (r n) := by
  have ht₀ : t < 0 := by
    have hs := interior_mono K.lim.times_subset ht
    change t ∈ interior (Iic (0 : ℝ)) at hs
    simpa only [interior_Iic,mem_Iio] using hs
  filter_upwards [K.eventually_embedding,hr.eventually (isOpen_interior.mem_nhds ht),
    hr.eventually_lt_const ht₀] with n hn hs hneg
  let φ := K.chart n
  let s : φ.times := ⟨r n,hn.1 (interior_subset hs)⟩
  let π : φ.Carrier → S.Space := fun y => (φ.slice s y).val
  obtain ⟨_,hπ,hg⟩ := B.supportedChart_pullMetric (ρ n) φ s hneg (K.toCarrier n x)
  have hloc : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (π ∘ K.toCarrier n) :=
    fun y => IsLocalDiffeomorphAt.comp (K := I₄) (M := K.lim.Carrier) (N := φ.Carrier)
      (P := S.Space) (hn.2.2 y) (hπ _)
  have heq : B.chartPointAt K n (r n) = π ∘ K.toCarrier n := by
    funext y
    exact B.chartPointAt_of_mem K n (hn.1 (interior_subset hs)) y
  rw [heq]
  refine ⟨(Subtype.val_injective.comp (φ.injective_slice s)).comp hn.2.1,hloc,?_⟩
  rw [← localPullMetric_comp _ π (K.toCarrier n) hπ hn.2.2 hloc,hg]
  simp only [ConvergenceChart.pulledMetricAt,dite_eq_left hn.2.2]
  rfl

/-- A compact set inside a relatively compact connected chart region has
uniformly bounded diameter in the genuine closed metrics at the moving times. -/
theorem exists_chartPointAt_diameter_bound {r : ℕ → ℝ} {t : ℝ}
    (ht : t ∈ interior K.lim.times) (hr : Tendsto r atTop (𝓝 t)) (p : K.lim.Carrier)
    (V : TopologicalSpace.Opens K.lim.Carrier) [PathConnectedSpace V]
    (hV : IsCompact (closure (V : Set K.lim.Carrier))) {L : Set V} (hL : IsCompact L) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ L, ∀ y ∈ L,
      riemannianEDistOf (M := S.Space) (R.physicalMetricFamily (B.index (ρ n)) (r n))
        (B.chartPointAt K n (r n) x) (B.chartPointAt K n (r n) y) ≤ ENNReal.ofReal D :=
  eventually_image_diameter_le_of_compact_metric_convergence
    (I := 𝓡 K.lim.dim) (J := I₄) (W := K.lim.Carrier) (X := S.Space) (K.lim.metric t)
    (fun n => K.pulledMetricAt n (r n)) (fun n => R.physicalMetricFamily (B.index (ρ n)) (r n))
    (fun n => B.chartPointAt K n (r n)) (K.metricCInf_at_tendsto_time ht hr)
    ((B.eventually_chartPointAt_pullMetric K ht hr p).mono fun _ h => h.2) V hV hL

/-- A compact chart core with interior has uniformly positive mass in its actual
physical image, measured by the genuine closed source conjugate probability. -/
theorem eventually_chartPointAt_mass {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ interior K.lim.times)
    (hr : Tendsto r atTop (𝓝 t)) (hS : Setting (B.subsequencePairs ρ) C J H)
    {L : Set K.lim.Carrier} (hL : IsCompact L) (hne : (interior L).Nonempty) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∃ h : r n ∈ physicalWindow (ρ n),
      δ < ((B.measures (ρ n)).probability ⟨r n,h⟩).toMeasure (B.chartPointAt K n (r n) '' L) := by
  obtain ⟨δ,hδ,h⟩ := K.eventually_chartImageMass_pos_at_tendsto_time hS ht hr hL hne
  obtain ⟨p,_⟩ := hne
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,K.eventually_embedding,hr.eventually (isOpen_interior.mem_nhds ht),
    B.eventually_chartPointAt_pullMetric K ht hr p] with n hn hf htime hi
  let φ := K.chart n
  let s : φ.times := ⟨r n,hf.1 (interior_subset htime)⟩
  let τ : physicalWindow (ρ n) := ⟨r n,φ.times_subset s.2⟩
  refine ⟨τ.2,?_⟩
  let V := B.chartPointAt K n (r n) '' L
  have hV : MeasurableSet V := (hL.image hi.2.choose.contMDiff.continuous).measurableSet
  rw [← ofConjugateHeatFlowSupport_map_probability (B.measures (ρ n)) τ]
  erw [Measure.map_apply measurable_subtype_coe hV]
  apply hn.trans_le
  rw [chartImageMass,dite_eq_left s.2]
  apply measure_mono
  rintro z ⟨y,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨x,hx,?_⟩
  exact B.chartPointAt_of_mem K n (hf.1 (interior_subset htime)) x

end BryantBlueprint.PhysicalSourceSlabs
