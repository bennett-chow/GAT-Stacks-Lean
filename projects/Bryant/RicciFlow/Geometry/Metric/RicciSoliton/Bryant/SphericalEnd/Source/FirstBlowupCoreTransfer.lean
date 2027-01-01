/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPotentialCores
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCoreLimitEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.GibbsWindowLimit

/-! # Localized Gibbs comparison in the supported first-blowup slice -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {pole : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t pole l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
variable {q : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩} {D : B.RadiusAtlas ν q}
  {s : (ofConjugateHeatFlowSupport ν).times}
  {W : Set ((ofConjugateHeatFlowSupport ν).flow.Slice s)}
  {H : (ofConjugateHeatFlowSupport ν).flow.Slice s → ℝ}
  {δ : ℝ} {α : ℝ≥0} (C : D.PotentialCores s W H δ α)

/-- The subset of the true slice used by this bin. -/
abbrev RadiusAtlas.PotentialCores.sliceCore (i : ℕ) :
    Set ((ofConjugateHeatFlowSupport ν).flow.Slice s) :=
  (D.2.2.chart (C.index i)).lim.slice ⟨s,interior_subset (C.interior_time i)⟩ '' C.core i

/-- True limiting Riemannian volume before applying any external marking. -/
abbrev RadiusAtlas.PotentialCores.chartVolume (i : ℕ) : ℝ≥0∞ :=
  riemannianVolumeMeasure (𝓡 (D.2.2.chart (C.index i)).lim.dim)
    (D.2.2.chart (C.index i)).lim.Carrier
    ((D.2.2.chart (C.index i)).lim.metric s) (C.core i)

set_option maxHeartbeats 700000 in
-- These slices use dependent normalized kernel coordinates on the physical stages.
theorem RadiusAtlas.PotentialCores.tendsto_mass (i : ℕ) :
    Tendsto (fun n => (conjugateKernelMeasure (B.metric (D.1 n))
      (B.normalizedKernel (D.1 n) (B.kernel (D.1 n))) b (B.physicalPole (D.1 n)) s).real
      (D.physicalCore (C.index i) s (C.core i) n)) atTop
      (𝓝 (((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
        (C.sliceCore i))) := by
  have h := D.tendsto_physicalCore_mass _ (C.interior_time i) (C.compact i)
  simp only [chartImageMass,dite_eq_left (interior_subset (C.interior_time i))] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem RadiusAtlas.PotentialCores.volume_ne_top (i : ℕ) : C.chartVolume i ≠ ⊤ := by
  let φ := (D.2.2.chart (C.index i)).lim
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (φ.metric s)
  exact (C.compact i).measure_lt_top.ne

theorem RadiusAtlas.PotentialCores.tendsto_volume (i : ℕ) (hs : (s : ℝ) < b) :
    Tendsto (fun n => (riemannianVolumeMeasure (𝓡 4) S.Space (B.metric (D.1 n) s)).real
      (D.physicalCore (C.index i) s (C.core i) n)) atTop (𝓝 (C.chartVolume i).toReal) :=
  (ENNReal.tendsto_toReal (C.volume_ne_top i)).comp
    (D.tendsto_physicalCore_volume _ (interior_subset (C.interior_time i)) hs (C.compact i))

theorem RadiusAtlas.PotentialCores.volume_pos_of_mass_pos (i : ℕ)
    (hp : 0 < ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
      (C.sliceCore i)) :
    0 < (C.chartVolume i).toReal := by
  apply ENNReal.toReal_pos _ (C.volume_ne_top i)
  intro hz
  have h := chartImageMass_eq_lintegral (ofConjugateHeatFlowSupport ν).conjugate _
    ordConnected_Ioc
    (C.interior_time i) (C.compact i)
  have hr := Measure.restrict_eq_zero.mpr hz
  rw [hr,lintegral_zero_measure] at h
  simp only [chartImageMass,dite_eq_left (interior_subset (C.interior_time i))] at h
  exact hp.ne' (congrArg ENNReal.toReal h)

theorem RadiusAtlas.PotentialCores.eventually_measurable (i : ℕ) :
    ∀ᶠ n in atTop, MeasurableSet (D.physicalCore (C.index i) s (C.core i) n) := by
  let K := D.2.2.chart (C.index i)
  filter_upwards [K.eventually_embedding] with n hn
  have ht := hn.1 (interior_subset (C.interior_time i))
  let st : Ioc a b := ⟨s,(K.chart n).times_subset ht⟩
  have hm := (B.measure B.rescaled (D.1 n)).restrictSupport_measurableEmbedding st
  have hc := ((C.compact i).image hn.2.2.contMDiff.continuous).image ((K.chart n).continuous_slice
    ⟨s,ht⟩)
  rw [D.physicalCore_eq (C.index i) n ht _]
  exact hm.measurableSet_image.mpr hc.measurableSet

set_option maxHeartbeats 1000000 in
-- Matching the retained correspondence reduces two differently indexed support slices.
theorem RadiusAtlas.PotentialCores.eventually_disjoint (hs : (s : ℝ) < b) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) (hc : ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν D.1 (o.map ρ))
      (D.2.2.terminalCorrespondence.reindex (Option.map ρ)) ({b} ∪ {(s : ℝ)}))
    {k j : ℕ} (hkj : k ≠ j) :
    ∀ᶠ n in atTop, Disjoint (D.physicalCore (C.index k) s (C.core k) (ρ n))
      (D.physicalCore (C.index j) s (C.core j) (ρ n)) := by
  have h := eventually_disjoint_chart_images (D.2.2.timewise (C.index k))
    (D.2.2.timewise (C.index j)) hρ (interior_subset (C.interior_time k))
    (interior_subset (C.interior_time j)) (isLeftAccumulationTime_Ioc s.2) hc
    (fun tm hm => (B.greatest.unique hm) ▸ hs) (C.compact k) (C.compact j) (C.disjoint hkj)
  filter_upwards [h] with n hn
  obtain ⟨hk,hj,hd⟩ := hn
  have hh := disjoint_image_of_injective Subtype.val_injective hd
  rw [D.physicalCore_eq (C.index k) _ hk _,D.physicalCore_eq (C.index j) _ hj _]
  exact hh

end BryantBlueprint.FirstBlowupSlab
