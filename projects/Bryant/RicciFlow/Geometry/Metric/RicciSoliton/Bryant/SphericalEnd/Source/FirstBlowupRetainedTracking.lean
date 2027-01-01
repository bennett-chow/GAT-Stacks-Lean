/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupTrackedLabels
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # Retained-slice alignment implies full convergence of points -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology NNReal
namespace BryantBlueprint.FirstBlowupSlab
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
  {ρ : ℕ → ℕ} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
local notation "Ps" => B.nativePairs B.rescaled ν ρ
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- At a retained slice, genuine convergence of the ambient metric-space marks
to a chart point implies Bamler point convergence of their original closed labels. -/
theorem spatialLabelsConverge_of_ambient_slice (K : ConvergenceChart (Ps) C J)
    (hK : TimewiseTendsto K) {κ : ℕ → ℕ} (hκ : StrictMono κ) (r : Ioo a b)
    (hr : (r : ℝ) ∈ K.lim.times) (p₀ : K.lim.Carrier)
    (htw : ConvergesWithinOnCompacts (fun o => Ps (o.map κ)) (C.reindex (Option.map κ))
      (J ∪ {(r : ℝ)})) (hc : ∀ n, (r : ℝ) ∈ C.commonTimes (some (κ n)) none)
    (x : ℕ → S.Space)
    (hx : Tendsto (fun n => C.embedding (some (κ n)) ⟨r, (hc n).1⟩
      (B.stageSlicePoint (ρ (κ n)) ⟨r, Ioo_subset_Ioc_self r.2⟩ r.2.2 (x n))) atTop
      (𝓝 (C.embedding none ⟨r, (hc 0).2⟩ (K.lim.slice ⟨r, hr⟩ p₀)))) :
    B.SpatialLabelsConverge (C := C) (J := J) κ x (fun _ => r)
      (K.lim.toSpaceTime (p₀, ⟨r, hr⟩)) := by
  classical
  let time : Ioc a b := ⟨r, Ioo_subset_Ioc_self r.2⟩
  let stage (n : ℕ) := B.stageSlicePoint (ρ (κ n)) time r.2.2 (x n)
  have hchoice (n : ℕ) : ∃ m : (Ps (some (κ n))).flow.Slice time,
      ∀ h : (r : ℝ) ∈ (K.chart (κ n)).times, m = (K.chart (κ n)).slice ⟨r, h⟩
        (K.toCarrier (κ n) p₀) := by
    by_cases h : (r : ℝ) ∈ (K.chart (κ n)).times
    · exact ⟨(K.chart (κ n)).slice ⟨r, h⟩ (K.toCarrier (κ n) p₀), fun _ => rfl⟩
    · exact ⟨stage n, fun h' => (h h').elim⟩
  choose m hmRep using hchoice
  let z := K.lim.toSpaceTime (p₀, ⟨r, hr⟩)
  let xs (n : ℕ) : (Ps (some (κ n))).flow.SpaceTime := ⟨time, stage n⟩
  let ms (n : ℕ) : (Ps (some (κ n))).flow.SpaceTime := ⟨time, m n⟩
  let P' := fun o : Option ℕ => Ps (o.map κ)
  let X := extend (P := P') z xs
  let Y := extend (P := P') z ms
  have hMC := (K.converges_iff κ hκ p₀ ⟨r, hr⟩ ms).mpr
    (show ∃ _, _ from ⟨fun _ => (p₀, (r : ℝ)),
      (hκ.tendsto_atTop.eventually K.eventually_embedding).mono
      (fun n hn => ⟨hn.1 hr, hr, congrArg (SpaceTime.mk time) (hmRep n (hn.1 hr)).symm⟩),
      tendsto_const_nhds⟩)
  let T (o : Option ℕ) := (X o).time
  let y (o : Option ℕ) : (P' o).flow.Slice (T o) := by
    cases o with
    | none => exact z.point
    | some n => exact m n
  have hy : (C.reindex (Option.map κ)).PointConvergesWithin T y J :=
    (pointConvergesWithin_congr (X := Y) (Y := fun o => ⟨T o, y o⟩)
      (funext fun o => by cases o <;> rfl) J).mp hMC
  change (C.reindex (Option.map κ)).PointConvergesWithin T (fun o => (X o).point) J
  apply hy.of_tendsto_edist (x' := fun o => (X o).point) rfl
  have hbefore (t : ℝ) (ht : IsGreatest (Ioc a b) t) : (r : ℝ) < t :=
    ht.unique B.greatest ▸ r.2.2
  have hm : Tendsto (fun n => C.embedding (some (κ n)) ⟨r, (hc n).1⟩ (m n)) atTop
      (𝓝 (C.embedding none ⟨r, (hc 0).2⟩ (K.lim.slice ⟨r, hr⟩ p₀))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hK κ hκ r hr htw hbefore {p₀} isCompact_singleton ε hε] with n hn
    obtain ⟨ht, _, he⟩ := hn p₀ (mem_singleton _)
    rw [hmRep n ht]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (by
      simpa only [← edist_dist] using he)
  have hclose := hx.edist hm
  rw [edist_self] at hclose
  apply hclose.congr
  intro n
  exact (C.isometry_embedding (some (κ n)) ⟨r, (hc n).1⟩).edist_eq _ _

end BryantBlueprint.FirstBlowupSlab
