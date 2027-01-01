/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaledPStarSliceVolumeSupport
import RicciFlow.Bamler.Structure.PStarSliceVolumeLimit
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes

/-! # Scaled slice content at arbitrary centers of the same smooth limit -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- Original convergence constructs the arbitrary-center approximants and scaled volume bound. -/
theorem sliceVolume_scaled_smooth_parabolicNeighborhood_le_of_original_sequence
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
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    {α : ℝ} (hα : 0 < α)
    (hdeep : (q.time : ℝ) - ((m₁ : ℝ) + α) * (r : ℝ) ^ 2 ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      let a : ℝ := (q.time : ℝ) - ((m₁ : ℝ) + α) * (r : ℝ) ^ 2
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o (by
        cases o with
        | none => exact ⟨T, hTInf⟩
        | some k => exact ⟨T, (hT k).1⟩)
      let hc := hS.regularPartsCompatible'
      let 𝓢 := regularSpacetime (P := P) hI hIn hc
      let hb₁ : (q.time : ℝ) - (m₁ * r ^ 2 : ℝ≥0) ∈ Pinf.times :=
        (hI none).out hdeep q.time.2 ⟨by
          change a ≤ (q.time : ℝ) - (m₁ : ℝ) * (r : ℝ) ^ 2
          dsimp only [a]
          nlinarith only [mul_pos hα (sq_pos_of_pos hr)],
          sub_le_self _ (NNReal.coe_nonneg _)⟩
      let hb₀ : (q.time : ℝ) - (m₀ * r ^ 2 : ℝ≥0) ∈ Pinf.times :=
        (hI none).out hb₁ q.time.2 ⟨sub_le_sub_left
          (by exact_mod_cast mul_le_mul_of_nonneg_right hm.le (bot_le : 0 ≤ r ^ 2)) _,
          sub_le_self _ (NNReal.coe_nonneg _)⟩
      let V := transportSliceVolumeConstant n A₁ m₁ p₁ α * (r : ℝ) ^ n
      let E : Set Pinf.flow.regularPart := {z | z.val ∈ smoothSet C J hI hIn hc ∧
        z.val ∈ Pinf.flow.parabolicNeighborhood q (A₀ * r) (m₀ * r ^ 2) (p₀ * r ^ 2) hb₀}
      ∀ {t : ℝ}, a ≤ t → t < T →
        (𝓢 none).sliceVolume t E ≤ ENNReal.ofReal V ∧ (𝓢 none).sliceVolume t E < ⊤ := by
  intro sources domains P J H C hS a hI hIn hc 𝓢 hb₁ hb₀ V E t hat htt
  obtain ⟨x, hx0, hx, hxt⟩ :=
    (hS.converges.mono (empty_subset J)).exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => ⟨T, (hT k).1⟩) hS.hConcentrated q
  have hcompact : Icc a T ⊆ Iinf :=
    (hS.ordConnected none).out (Pinf.subset hdeep) (Pinf.subset hTInf)
  have hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier :=
    (hS.converges a T hcompact).2.1.mono fun _ hk => hk.1
  have hB : ∀ᶠ k in atTop,
      ∃ hb : ((x (some k)).time : ℝ) - (m₁ * r ^ 2 : ℝ≥0) ∈ (P (some k)).times,
      (𝓢 (some k)).sliceVolume t
        (((↑) : (P (some k)).flow.regularPart → (P (some k)).flow.SpaceTime) ⁻¹'
          (P (some k)).flow.parabolicNeighborhood (x (some k))
            (A₁ * r) (m₁ * r ^ 2) (p₁ * r ^ 2) hb) ≤ ENNReal.ofReal V := by
    filter_upwards [hslab, hxt] with k hsk htime
    have hpast : a ≤ ((x (some k)).time : ℝ) - ((m₁ : ℝ) + α) * (r : ℝ) ^ 2 := by
      rw [htime]
    have hb : ((x (some k)).time : ℝ) - (m₁ * r ^ 2 : ℝ≥0) ∈ (D k).carrier :=
      hsk ⟨by
        change a ≤ ((x (some k)).time : ℝ) - (m₁ : ℝ) * (r : ℝ) ^ 2
        nlinarith only [hpast, mul_pos hα (sq_pos_of_pos hr)],
        (sub_le_self _ (NNReal.coe_nonneg _)).trans ((hT k).2 (x (some k)).time.2)⟩
    refine ⟨hb, ?_⟩
    exact sliceVolume_scaled_parabolicNeighborhood_le_originalSupport
      (Q k) (hi k) (hreg k) (hS.leftOpen (some k)) (hf k) (hK k) (hT k) (pole k)
      hsk hr A₁ m₁ p₁ hα (hIn (some k)) (hc (some k)) (x (some k)) hpast
      ⟨t, hsk ⟨hat, htt.le⟩⟩ hat htt
  have hrN : 0 < r := by exact_mod_cast hr
  have hlim : (𝓢 none).sliceVolume t E ≤ ENNReal.ofReal V :=
    sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le hS x hx
      ⟨T, hTInf, htt⟩ (mul_lt_mul_of_pos_right hA hrN)
      (mul_lt_mul_of_pos_right hm (pow_pos hrN 2))
      (mul_lt_mul_of_pos_right hp (pow_pos hrN 2))
      (by simpa only [hx0] using hb₀) (by simpa only [hx0] using hb₁)
      (fun _ hz _ => hz.1) (fun z hz => by
        subst q
        exact hz.2) hB
  exact ⟨hlim, hlim.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.Bamler.Structure
