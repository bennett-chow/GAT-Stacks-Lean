/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaledPStarSliceVolumeOriginalLimit
import RicciFlow.Bamler.Structure.SliceManifoldVolume
import RicciFlow.Bamler.Structure.SmoothSliceOpenness

/-! # Genuine scaled slice measure on the same original smooth limit -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- The same original smooth limit has genuine scaled volume bounds on every slice component. -/
theorem volume_scaled_smooth_parabolicNeighborhood_le_of_original_sequence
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
      ∀ {t : ℝ}, a ≤ t → t < T → ∀ d : ℕ,
        let : SigmaCompactSpace (SliceManifold Pinf.flow t d) :=
          SliceManifold.sigmaCompactSpace (hI none) (hIn none)
        let μ := riemannianVolumeMeasure (𝓡 d) (SliceManifold Pinf.flow t d)
          (SliceManifold.metric Pinf.flow t d)
        let U := (SliceManifold.val : SliceManifold Pinf.flow t d → Pinf.flow.regularPart) ⁻¹' E
        μ U ≤ ENNReal.ofReal V ∧ μ U < ⊤ := by
  intro sources domains P J H C hS a hI hIn hc hb₁ hb₀ V E t hat htt d hSigma μ U
  have ht : t ∈ Pinf.times := (hI none).out hdeep hTInf ⟨hat, htt.le⟩
  have hs : IsOpen {z : SliceManifold Pinf.flow t d |
      z.val.val ∈ smoothSet C J hI hIn hc} := by
    have ho := isOpen_smoothSet_strictPast_of_mem_time C hS hI hIn hc
      (Pinf.subset hTInf)
    have hv : Continuous (fun z : SliceManifold Pinf.flow t d => z.val.val) :=
      continuous_subtype_val.comp SliceManifold.continuous_val
    have ho' := ho.preimage hv
    have he : {z : SliceManifold Pinf.flow t d |
        z.val.val ∈ smoothSet C J hI hIn hc ∧ (z.val.val.time : ℝ) < T} =
        {z : SliceManifold Pinf.flow t d | z.val.val ∈ smoothSet C J hI hIn hc} := by
      ext z
      change (_ ∧ (z.val.val.time : ℝ) < T) ↔ _
      rw [z.time_val]
      exact ⟨And.left, fun hz => ⟨hz, htt⟩⟩
    exact he ▸ ho'
  have hpstar := SliceManifold.isOpen_preimage_parabolicNeighborhood Pinf.flow ht d q
    (A₀ * r) (m₀ * r ^ 2) (p₀ * r ^ 2) hb₀
  have hopen : IsOpen U := hs.inter hpstar
  have hmeasure := SliceManifold.volume_preimage_le_sliceVolume_of_isOpen
    (S := E) (hI none) (hIn none) (hc none) hopen
  have hcontent := sliceVolume_scaled_smooth_parabolicNeighborhood_le_of_original_sequence
    Q hi hreg hf hK hT pole Pinf hTInf q hr hA hm hp hα hdeep C hS hat htt
  have hb : μ U ≤ ENNReal.ofReal V := hmeasure.trans hcontent.1
  exact ⟨hb, hb.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.Bamler.Structure
