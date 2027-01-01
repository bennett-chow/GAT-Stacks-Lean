/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCoreTransfer

/-! # The sharp Nash floor bounded by a discrete partition in regular chart cores -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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
  {q : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩} {D : B.RadiusAtlas ν q}
  {s : (ofConjugateHeatFlowSupport ν).times} {W : Set ((ofConjugateHeatFlowSupport ν).flow.Slice s)}
  {H : (ofConjugateHeatFlowSupport ν).flow.Slice s → ℝ} {δ : ℝ} {α : ℝ≥0}
  (C : D.PotentialCores s W H δ α)

/-- At a retained time the actual marked physical entropy satisfies the discrete
Gibbs comparison computed solely from limiting core masses and volumes. -/
theorem RadiusAtlas.PotentialCores.entropy_floor_le (hwait : a + 1 < s) (hs : (s : ℝ) < b)
    {W₀ : ℝ} (hfloor : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, W₀ - ε <
      pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n)) s b (B.physicalPole n))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) (hc : ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν D.1 (o.map ρ))
      (D.2.2.terminalCorrespondence.reindex (Option.map ρ)) ({b} ∪ {(s : ℝ)})) :
    let m (i : ℕ) := ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
      (C.sliceCore i)
    let p := ∑ i ∈ C.finite, m i
    W₀ + 2 ≤ (∑ i ∈ C.finite, m i * C.weight i)/p +
      Real.log ((perelmanDensityPrefactor 4 (b-s) *
        ∑ i ∈ C.finite, (C.chartVolume i).toReal * Real.exp (-C.weight i))/p) +
      Real.sqrt ((1-p)/p * (4+4*(b-s))) := by
  intro m p
  let U (n i : ℕ) := D.physicalCore (C.index i) s (C.core i) (ρ n)
  have hp : 0 < p := lt_of_le_of_lt α.2 C.mass
  have hmnn (i : ℕ) (_ : i ∈ C.finite) : 0 ≤ m i := ENNReal.toReal_nonneg
  obtain ⟨k,hk,hk'⟩ := (Finset.sum_pos_iff_of_nonneg hmnn).mp hp
  have hsum : 0 < ∑ i ∈ C.finite, (C.chartVolume i).toReal * Real.exp (-C.weight i) :=
    Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨k,hk,mul_pos (C.volume_pos_of_mass_pos k hk') (Real.exp_pos _)⟩
  have hmeas := (eventually_all_finset C.finite).mpr (fun i _ =>
    hρ.tendsto_atTop.eventually (C.eventually_measurable i))
  have hpair (i j : ℕ) : ∀ᶠ n in atTop, i ≠ j → Disjoint (U n i) (U n j) := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    · exact (C.eventually_disjoint hs hρ hc h).mono fun _ hd _ => hd
  have hd := (eventually_all_finset C.finite).mpr (fun i _ =>
    (eventually_all_finset C.finite).mpr fun j _ => hpair i j)
  apply B.nash_floor_le_core_limit hwait hs hfloor (D.2.1.comp hρ) C.finite U C.weight m
    (fun i => (C.chartVolume i).toReal) hmeas _ _ _ hp hsum
  · exact hd.mono fun n hn i hi j hj hij => hn i hi j hj hij
  · exact fun i _ => (C.tendsto_mass i).comp hρ.tendsto_atTop
  · exact fun i _ => (C.tendsto_volume i hs).comp hρ.tendsto_atTop

end BryantBlueprint.FirstBlowupSlab
