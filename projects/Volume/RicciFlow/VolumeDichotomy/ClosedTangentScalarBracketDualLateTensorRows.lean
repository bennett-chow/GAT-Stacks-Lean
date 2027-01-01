/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTensorCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualRowTensorEnergy

/-! # Vanishing of the actual tensor commutator envelope on the original rows

The existing true tensor-energy limit and native forward gradient-energy
balance pay the entire cost against the actual original terminal dual.
No entropy lower bound at varying poles or test-Hessian budget is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On every fixed negative band the actual tensor commutator envelope
against the literal terminal dual vanishes. Its forward Hessian moment is
derived from the true initial C1 cap, not supplied as an independent budget. -/
theorem scalar_source_doob_dual_tensor_cost_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d C A : ℝ} (hcd : c < d) (hd : d < 0)
    (ψ : ℕ → N → ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i))
    (hamp : ∀ i x, |ψ i x| ≤ A)
    (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc c d ×ˢ univ))
    (hheat : ∀ᶠ i in atTop, ∀ t ∈ Ioo c d, ∀ x,
      HasDerivAt (fun r => u i r x) (sliceLaplacian (P.metric i) t (u i t) x) t)
    (hgrad : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let v i := closedTangentDoobDualTest (P.metric i) (K i) 0 (P.pole i) d (ψ i)
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let B i t x := kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x
    let H i t x := normSq0S (P.metric i t) x 2 (hessTensorAt (P.metric i t) (u i t) x)
    let cost i t x := 2* |v i t x| *(0-t)*Real.sqrt (B i t x)*Real.sqrt (H i t x)
    (∀ᶠ i in atTop, (∀ t ∈ Icc c d, Integrable (cost i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, cost i t x ∂ν i t) (Icc c d)) ∧
      Tendsto (fun i => ∫ t in c..d, ∫ x, cost i t x ∂ν i t) atTop (𝓝 0) := by
  intro K v ν B H cost
  have hD := P.scalar_dual_tensor_energy_tendsto_zero hε hgood hcd.le hd
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hbounds : ∀ᶠ i in atTop,
      (∀ t ∈ Icc c d, Integrable (cost i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, cost i t x ∂ν i t) (Icc c d) ∧
      (∫ t in c..d, ∫ x, cost i t x ∂ν i t) ≤
        2*A*(0-c)*Real.sqrt (∫ t in c..d, ∫ x, B i t x ∂ν i t)*Real.sqrt (C/2) := by
    filter_upwards [hψ,hu,hheat,hgrad,hdepth.eventually (eventually_gt_atTop (-c))]
      with i hψi hui hheati hgradi hdepth
    let q := -((P.depth i : ℝ)+1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqc : q ≤ c := by dsimp only [q]; linarith only [hdepth]
    let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
      {base.metric := P.metric i}
    have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq (P.ricciFlow i)
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hg := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hflow : Ioo c d ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).regular :=
      fun t ht => ⟨hqc.trans_lt ht.1,ht.2.trans hd⟩
    have hcarrier : Icc c d ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).carrier :=
      fun t ht => ⟨hqc.trans ht.1,ht.2.trans hd.le⟩
    have hc := closedTangent_doob_dual_tensor_cost_le S hS hg hK hqc hcd hd le_rfl hflow
      hcarrier (P.pole i) hψi (hamp i) (u i) hui hheati hgradi
    exact ⟨hc.1,hc.2.1,hc.2.2.2⟩
  have hlim : Tendsto (fun i => 2*A*(0-c)*
      Real.sqrt (∫ t in c..d, ∫ x, B i t x ∂ν i t)*Real.sqrt (C/2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,zero_mul] using
      (hD.sqrt.const_mul (2*A*(0-c))).mul_const (Real.sqrt (C/2))
  refine ⟨hbounds.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim _
    (hbounds.mono fun _ h => h.2.2)
  apply Eventually.of_forall
  intro i
  apply intervalIntegral.integral_nonneg hcd.le
  intro t ht
  apply integral_nonneg
  intro x
  have hτ : 0 ≤ 0-t := sub_nonneg.mpr (ht.2.trans hd.le)
  dsimp only [cost]
  positivity

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
