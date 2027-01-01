/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitPStarSliceMeasureOriginalLimit
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Genuine volume from finite parabolic covers of the same original smooth limit -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal BigOperators
universe u v
namespace RicciFlow.Bamler.Structure

/-- Every finite original-limit Pstar cover gives genuine volume and time-support bounds. -/
theorem volume_le_time_indicator_sum_of_finite_cover_of_original_sequence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Pinf.times)
    (c : Finset Pinf.flow.SpaceTime) {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (hdeep : ∀ q : c, (q.val.time : ℝ) - 3 * (r : ℝ) ^ 2 ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o (by
        cases o with
        | none => exact ⟨T, hTInf⟩
        | some k => exact ⟨T, (hT k).1⟩)
      let hc := hS.regularPartsCompatible'
      let hb : ∀ q : c, (q.val.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times := fun q =>
        (hI none).out (hdeep q) q.val.time.2 ⟨by
          push_cast
          nlinarith only [sq_nonneg (r : ℝ)], sub_le_self _ (NNReal.coe_nonneg _)⟩
      ∀ E : Set Pinf.flow.regularPart,
        (∀ z ∈ E, z.val ∈ smoothSet C J hI hIn hc ∧ (z.val.time : ℝ) < T) →
        (∀ z ∈ E, ∃ q : c,
          z.val ∈ Pinf.flow.parabolicNeighborhood q.val r (r ^ 2) (r ^ 2) (hb q)) →
        let V := transportSliceVolumeConstant n 2 2 2 1 * (r : ℝ) ^ n
        ∀ (t : ℝ) (d : ℕ),
          let : SigmaCompactSpace (SliceManifold Pinf.flow t d) :=
            SliceManifold.sigmaCompactSpace (hI none) (hIn none)
          let μ := riemannianVolumeMeasure (𝓡 d) (SliceManifold Pinf.flow t d)
            (SliceManifold.metric Pinf.flow t d)
          let U :=
            (SliceManifold.val : SliceManifold Pinf.flow t d → Pinf.flow.regularPart) ⁻¹' E
          μ U ≤ ∑ q : c,
            (Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2) ((q.val.time : ℝ) + (r : ℝ) ^ 2)).indicator
              (fun _ : ℝ => ENNReal.ofReal V) t ∧
          μ U ≤ ENNReal.ofReal ((c.card : ℝ) * V) ∧ μ U < ⊤ := by
  classical
  intro sources domains P J H C hS hI hIn hc hb E hs hcover V t d hSigma μ U
  let W : c → Set (SliceManifold Pinf.flow t d) := fun q => {z |
    z.val.val ∈ smoothSet C J hI hIn hc ∧ (z.val.val.time : ℝ) < T ∧
    z.val.val ∈ Pinf.flow.parabolicNeighborhood q.val r (r ^ 2) (r ^ 2) (hb q)}
  have hsub : U ⊆ ⋃ q : c, W q := by
    intro z hz
    obtain ⟨q, hq⟩ := hcover z.val hz
    exact mem_iUnion.mpr ⟨q, (hs z.val hz).1, (hs z.val hz).2, hq⟩
  have hw (q : c) :=
    volume_unit_smooth_parabolicNeighborhood_le_indicator_of_original_sequence
      Q hi hreg hf hK hT pole Pinf hTInf q.val hr (hdeep q) C hS t d
  have hsum : μ U ≤ ∑ q : c, μ (W q) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le μ W)
  have hp : μ U ≤ ∑ q : c,
      (Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2) ((q.val.time : ℝ) + (r : ℝ) ^ 2)).indicator
        (fun _ : ℝ => ENNReal.ofReal V) t :=
    hsum.trans (Finset.sum_le_sum fun q _ => (hw q).1)
  have hcst : μ U ≤ ENNReal.ofReal ((c.card : ℝ) * V) := by
    have h := hsum.trans (Finset.sum_le_sum fun q _ => (hw q).2.1)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using h
  exact ⟨hp, hcst, hcst.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.Bamler.Structure
