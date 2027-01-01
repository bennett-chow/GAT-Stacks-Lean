/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCompactMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCompactCores
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactSeparation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCoordinateLipschitz

/-! # Compactness and disjointness of the actual physical lifts of the inner tangent cores -/
noncomputable section
open Set Filter MeasureTheory Function Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)

theorem ZoomAtlas.eventually_compact_physicalCore (i : A.chartIndex) {s : ℝ} (hs : s < 0)
    (ht : s ∈ (A.chart i).lim.times) {L : Set (A.chart i).lim.Carrier} (hL : IsCompact L) :
    ∀ᶠ n in atTop, IsCompact (A.physicalCore i s L n) := by
  rcases L.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · subst L
    apply Eventually.of_forall
    intro n
    by_cases hn : s ∈ ((A.chart i).chart n).times
    · simp only [physicalCore,dite_eq_left hn]
      convert (isCompact_empty : IsCompact (∅ : Set S.Space)) using 1
      ext y
      constructor
      · rintro ⟨_,⟨_,⟨z,hz,_⟩,_⟩,_⟩
        exact hz.elim
      · exact False.elim
    · simpa only [physicalCore,dite_eq_right hn] using
        (isCompact_empty : IsCompact (∅ : Set S.Space))
  · filter_upwards [A.eventually_physical_chart_pullMetric i ⟨s,ht⟩ hs x L hL 0 zero_lt_one]
      with n hn
    obtain ⟨hn,_,hd,_⟩ := hn
    simp only [physicalCore,dite_eq_left hn]
    convert hL.image hd.contMDiff.continuous using 1
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩

variable {s : (ofConjugateHeatFlowSupport ν).times} {q : ℝ≥0}

/-- The real mass of each lifted core converges to the real mass of its limit image. -/
theorem ZoomAtlas.CompactCores.tendsto_real_mass (D : A.CompactCores s q) (k : ℕ) :
    Tendsto (fun n => (E.physicalKernelMeasure (A.index n) s).real
      (A.physicalCore (D.chartIndex k) s (D.core k) n)) atTop
      (𝓝 (((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
        ((A.chart (D.chartIndex k)).lim.slice
          ⟨s,interior_subset (D.interior_time k)⟩ '' D.core k))) := by
  have h := A.tendsto_physicalCore_mass _ (D.interior_time k) (D.compact k)
  simp only [chartImageMass,dite_eq_left (interior_subset (D.interior_time k))] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- On any subsequence retaining the time, disjoint limit cores do have disjoint lifts
in the same original four-manifold. -/
theorem ZoomAtlas.CompactCores.eventually_disjoint (D : A.CompactCores s q) (hs : (s : ℝ) < 0)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (hc : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ρ))
      (A.terminalCorrespondence.reindex (Option.map ρ)) ({0} ∪ {(s : ℝ)}))
    {k l : ℕ} (hkl : k ≠ l) :
    ∀ᶠ n in atTop, Disjoint (A.physicalCore (D.chartIndex k) s (D.core k) (ρ n))
      (A.physicalCore (D.chartIndex l) s (D.core l) (ρ n)) := by
  have h := eventually_disjoint_chart_images (A.timewise (D.chartIndex k))
    (A.timewise (D.chartIndex l)) hρ (interior_subset (D.interior_time k))
    (interior_subset (D.interior_time l)) (isLeftAccumulationTime_Iic s.2) hc
    (fun tm hm => (hs.trans_le (hm.2 (mem_Iic.mpr le_rfl)))) (D.compact k) (D.compact l)
    (D.disjoint hkl)
  filter_upwards [h] with n hn
  obtain ⟨hk,hl,hd⟩ := hn
  simp only [physicalCore,dite_eq_left hk,dite_eq_left hl]
  exact disjoint_image_of_injective Subtype.val_injective hd

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
