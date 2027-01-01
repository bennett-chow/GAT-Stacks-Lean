/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaledPStarSliceMeasureOriginalLimit

/-! # All-time unit-Pstar volume and exact time support in the original limit -/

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

/-- Genuine unit-Pstar slice volume is bounded with its exact closed time support. -/
theorem volume_unit_smooth_parabolicNeighborhood_le_indicator_of_original_sequence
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
    (q : Pinf.flow.SpaceTime) {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (hdeep : (q.time : ℝ) - 3 * (r : ℝ) ^ 2 ∈ Pinf.times) :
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
      let hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times :=
        (hI none).out hdeep q.time.2 ⟨by
          push_cast
          nlinarith only [sq_nonneg (r : ℝ)], sub_le_self _ (NNReal.coe_nonneg _)⟩
      let V := transportSliceVolumeConstant n 2 2 2 1 * (r : ℝ) ^ n
      let E : Set Pinf.flow.regularPart := {z | z.val ∈ smoothSet C J hI hIn hc ∧
        (z.val.time : ℝ) < T ∧
        z.val ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb}
      ∀ (t : ℝ) (d : ℕ),
        let : SigmaCompactSpace (SliceManifold Pinf.flow t d) :=
          SliceManifold.sigmaCompactSpace (hI none) (hIn none)
        let μ := riemannianVolumeMeasure (𝓡 d) (SliceManifold Pinf.flow t d)
          (SliceManifold.metric Pinf.flow t d)
        let U := (SliceManifold.val : SliceManifold Pinf.flow t d → Pinf.flow.regularPart) ⁻¹' E
        μ U ≤ (Icc ((q.time : ℝ) - (r : ℝ) ^ 2) ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator
          (fun _ : ℝ => ENNReal.ofReal V) t ∧ μ U ≤ ENNReal.ofReal V ∧ μ U < ⊤ := by
  classical
  intro sources domains P J H C hS hI hIn hc hb V E t d hSigma μ U
  by_cases hU : U.Nonempty
  · obtain ⟨z, hz⟩ := hU
    have hzE : z.val ∈ E := hz
    have htt : t < T := by
      have hztime := hzE.2.1
      rwa [z.time_val] at hztime
    have hband : t ∈ Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
        ((q.time : ℝ) + (r : ℝ) ^ 2) := by
      obtain ⟨hl, hu, _⟩ := hzE.2.2
      change (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ (z.val.val.time : ℝ) at hl
      rw [z.time_val] at hl hu
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    have hat : (q.time : ℝ) - 3 * (r : ℝ) ^ 2 ≤ t := by
      nlinarith only [hband.1, sq_nonneg (r : ℝ)]
    have hv := volume_scaled_smooth_parabolicNeighborhood_le_of_original_sequence
      Q hi hreg hf hK hT pole Pinf hTInf q hr
      (A₀ := 1) (A₁ := 2) (m₀ := 1) (m₁ := 2) (p₀ := 1) (p₁ := 2)
      (by norm_num) (by norm_num) (by norm_num) (α := 1) (by norm_num)
      (by norm_num; exact hdeep) C hS (by norm_num; linarith only [hat]) htt d
    have hb' : (q.time : ℝ) - (1 * r ^ 2 : ℝ≥0) ∈ Pinf.times := by
      simpa only [one_mul] using hb
    let W : Set (SliceManifold Pinf.flow t d) := {x |
      x.val.val ∈ smoothSet C J hI hIn hc ∧
      x.val.val ∈ Pinf.flow.parabolicNeighborhood q (1 * r) (1 * r ^ 2) (1 * r ^ 2) hb'}
    have hw : μ W ≤ ENNReal.ofReal V := hv.1
    have hnb := Pinf.flow.parabolicNeighborhood_mono q
      (A₁ := r) (A₂ := 1 * r) (Tm₁ := r ^ 2) (Tm₂ := 1 * r ^ 2)
      (Tp₁ := r ^ 2) (Tp₂ := 1 * r ^ 2) (by simp) (by simp) (by simp) hb hb'
    have hUW : U ⊆ W := by
      intro x hx
      exact ⟨hx.1, hnb hx.2.2⟩
    have hbound : μ U ≤ ENNReal.ofReal V := (measure_mono hUW).trans hw
    exact ⟨by rwa [indicator_of_mem hband], hbound, hbound.trans_lt ENNReal.ofReal_lt_top⟩
  · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hU
    simp only [he, measure_empty]
    exact ⟨bot_le, bot_le, ENNReal.zero_lt_top⟩

end RicciFlow.Bamler.Structure
