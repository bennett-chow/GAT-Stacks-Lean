/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeOriginalSupport
import RicciFlow.Bamler.Structure.PStarSliceVolumeLimit

/-! # Actual original-flow P-star volume bounds on the smooth limit

A common original Ricci-flow slab with a positive earlier buffer supplies the
enlarged stage P-star volume bound. Actual compact-packing convergence and the
constructed smooth atlas then bound the literal smaller P-star smooth slice.
The full terminal support pairs and their terminal points are constructed from
the original kernels. No stage-volume or limit-volume estimate is assumed.
-/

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

/-- A shared original-flow slab and past buffer give an explicit finite bound
for the actual smooth limit P-star slice under the same family and correspondence. -/
theorem sliceVolume_smooth_parabolicNeighborhood_le_of_original_sequence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ s ∈ (D k).carrier, ∃ r ∈ (D k).carrier, r < s)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a T t α : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hα : 0 < α) (hpast : a ≤ T - ((m₁ : ℝ) + α)) (hat : a ≤ t) (htt : t < T)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Pinf.times)
    (pInf : Pinf.flow.Slice ⟨T, hTInf⟩) (hbase₁ : T - m₁ ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let x : ∀ o, (P o).flow.SpaceTime := fun o => match o with
      | none => ⟨⟨T, hTInf⟩, pInf⟩
      | some k => ⟨⟨T, (hT k).1⟩,
          Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
      let hb₀ : T - m₀ ∈ Pinf.times := (hS.ordConnected_times none).out hbase₁ hTInf
        ⟨sub_le_sub_left (by exact_mod_cast hm.le) T, sub_le_self _ m₀.coe_nonneg⟩
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o ⟨_, (x o).time.2⟩
      let hc := hS.regularPartsCompatible'
      let 𝓢 := regularSpacetime (P := P) hI hIn hc
      let V := transportSliceVolumeConstant n A₁ m₁ p₁ α
      let E : Set Pinf.flow.regularPart := {z | z.val ∈ smoothSet C J hI hIn hc ∧
        z.val ∈ Pinf.flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hb₀}
      (𝓢 none).sliceVolume t E ≤ ENNReal.ofReal V ∧ (𝓢 none).sliceVolume t E < ⊤ := by
  intro sources domains P x J H C hS hx hb₀ hI hIn hc 𝓢 V E
  have hB : ∀ᶠ k in atTop, ∃ hb : ((x (some k)).time : ℝ) - m₁ ∈ (P (some k)).times,
      (𝓢 (some k)).sliceVolume t
        (((↑) : (P (some k)).flow.regularPart → (P (some k)).flow.SpaceTime) ⁻¹'
          (P (some k)).flow.parabolicNeighborhood (x (some k)) A₁ m₁ p₁ hb) ≤
            ENNReal.ofReal V := by
    filter_upwards [hslab] with k hsk
    have hb : T - m₁ ∈ (D k).carrier :=
      hsk ⟨by linarith only [hpast, hα], sub_le_self _ m₁.coe_nonneg⟩
    refine ⟨hb, ?_⟩
    exact sliceVolume_parabolicNeighborhood_le_originalSupport
      (Q k) (hi k) (hreg k) (hleft k) (hf k) (hK k) (hT k) (pole k) hsk
      A₁ m₁ p₁ hα hpast (hIn (some k)) (hc (some k)) (x (some k)) rfl
      ⟨t, hsk ⟨hat, htt.le⟩⟩ hat htt
  have hlim : (𝓢 none).sliceVolume t E ≤ ENNReal.ofReal V :=
    sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le hS x hx
      ⟨T, hTInf, htt⟩ hA hm hp hb₀ hbase₁ (fun _ hz _ => hz.1) (fun _ hz => hz.2) hB
  exact ⟨hlim, hlim.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.Bamler.Structure
