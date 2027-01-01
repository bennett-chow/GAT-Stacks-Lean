/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupGibbsStage

/-! # Passing the physical Gibbs inequality through finitely many measured cores -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Topology Bamler
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {pole : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t pole l a b)

/-- Along every retained subsequence the geometric Nash floor is bounded by the exact
limiting localized Gibbs expression in the heat masses and geometric volumes of its cores. -/
theorem nash_floor_le_core_limit {s : ℝ} (hwait : a + 1 < s) (hs : s < b)
    {W : ℝ} (hfloor : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, W - ε <
      pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n)) s b (B.physicalPole n))
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (I : Finset ℕ) (U : ℕ → ℕ → Set S.Space)
    (w m v : ℕ → ℝ)
    (hmeas : ∀ᶠ n in atTop, ∀ i ∈ I, MeasurableSet (U n i))
    (hdisj : ∀ᶠ n in atTop, (I : Set ℕ).PairwiseDisjoint (U n))
    (hm : ∀ i ∈ I, Tendsto (fun n => (conjugateKernelMeasure (B.metric (κ n))
      (B.normalizedKernel (κ n) (B.kernel (κ n))) b (B.physicalPole (κ n)) s).real (U n i))
        atTop (𝓝 (m i)))
    (hv : ∀ i ∈ I, Tendsto (fun n => (riemannianVolumeMeasure (𝓡 4) S.Space
      (B.metric (κ n) s)).real (U n i)) atTop (𝓝 (v i)))
    (hp : 0 < ∑ i ∈ I, m i) (hz : 0 < ∑ i ∈ I, v i * Real.exp (-w i)) :
    let p := ∑ i ∈ I, m i
    W+2 ≤ (∑ i ∈ I, m i * w i)/p +
      Real.log ((perelmanDensityPrefactor 4 (b-s) * ∑ i ∈ I, v i * Real.exp (-w i))/p) +
      Real.sqrt ((1-p)/p * (4+4*(b-s))) := by
  intro p
  let V := 4+4*(b-s)
  let c := perelmanDensityPrefactor 4 (b-s)
  have hc : 0 < c := prefactor_pos 4 (sub_pos.mpr hs)
  let M (n i : ℕ) := (conjugateKernelMeasure (B.metric (κ n))
    (B.normalizedKernel (κ n) (B.kernel (κ n))) b (B.physicalPole (κ n)) s).real (U n i)
  let L (n i : ℕ) := (riemannianVolumeMeasure (𝓡 4) S.Space (B.metric (κ n) s)).real (U n i)
  let pn (n : ℕ) := ∑ i ∈ I, M n i
  let an (n : ℕ) := ∑ i ∈ I, M n i*w i
  let zn (n : ℕ) := ∑ i ∈ I, L n i*Real.exp (-w i)
  let Z := ∑ i ∈ I, v i*Real.exp (-w i)
  have hp' : Tendsto pn atTop (𝓝 p) := tendsto_finsetSum I hm
  have ha : Tendsto an atTop (𝓝 (∑ i ∈ I, m i*w i)) :=
    tendsto_finsetSum I fun i hi => (hm i hi).mul_const _
  have hz' : Tendsto zn atTop (𝓝 Z) := tendsto_finsetSum I fun i hi => (hv i hi).mul_const _
  have hlog := (((tendsto_const_nhds (x := c)).mul hz').div hp' hp.ne').log
    (div_pos (mul_pos hc hz) hp).ne'
  have hsqrt := ((((tendsto_const_nhds (x := (1:ℝ))).sub hp').div hp' hp.ne').mul_const V).sqrt
  have hlim := ((ha.div hp' hp.ne').add hlog).add hsqrt
  apply le_of_forall_pos_le_add
  intro ε hε
  have hbound : W - ε + 2 ≤ _ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [hκ.tendsto_atTop.eventually (hfloor ε hε),hmeas,hdisj,
      hp'.eventually_const_lt hp]
      with n hn hh hd hpn
    exact (add_le_add_left hn.le 2).trans
      (B.marked_nash_le_finite_core_partition (κ n) hwait hs I (U n) w hh hd hpn))
  linarith only [hbound]

end BryantBlueprint.FirstBlowupSlab
