/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualCommutatorCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualLateSource
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualRowTensorEnergy

/-! # Vanishing of the true scalar-commutator heat-comparison pairing

All data are the original presenting rows. The scalar error is used by
signed Green cancellation; the tensor error pays a true absolute envelope.
No absolute scalar-source norm or uniqueness on the limit is inferred.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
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

/-- For genuine forward heat tests and genuine terminal tests, the
weighted-Laplacian commutator agrees weakly with the evolution of its
literal initial data in the original almost-selfsimilar row limit. Only
the two true endpoint C1 caps are required, and neither defect is dropped. -/
theorem scalar_commutator_heat_comparison_pairing_abs_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d C A C₁ : ℝ} (hcd : c < d) (hd : d < 0) (hC : 0 ≤ C)
    (ψ : ℕ → N → ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i))
    (hamp : ∀ i x, |ψ i x| ≤ A)
    (hterminal : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i d) (ψ i) x ≤ C₁)
    (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc c d ×ˢ univ))
    (hheat : ∀ᶠ i in atTop, ∀ t ∈ Ioo c d, ∀ x,
      HasDerivAt (fun r => u i r x) (sliceLaplacian (P.metric i) t (u i t) x) t)
    (hgrad : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let f i t := kernelPotential (P.metric i) (K i) t 0 (P.pole i)
    let B i t x := (0-t)*(sliceLaplacian (P.metric i) t (u i t) x-
      (P.metric i t).inner x (gradientFun (P.metric i t) (f i t) x)
        (gradientFun (P.metric i t) (u i t) x))
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    Tendsto (fun i => |(∫ x, B i d x*ψ i x ∂ν i d)-
      (∫ x, kernelEvolution (P.metric i) (K i) c (B i c) d x*ψ i x ∂ν i d)|)
      atTop (𝓝 0) := by
  intro K f B ν
  let v i := closedTangentDoobDualTest (P.metric i) (K i) 0 (P.pole i) d (ψ i)
  let e i t x := P.unitNashAnchor i-
    perelmanDifferentialBracket (P.metric i t) (0-t) (f i t) x
  let R i t := ∫ x, v i t x*(P.metric i t).inner x
    (gradientFun (P.metric i t) (e i t) x) (gradientFun (P.metric i t) (u i t) x) ∂ν i t
  let D i := ∫ t in c..d, ∫ x, kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x ∂ν i t
  have hD := P.scalar_dual_tensor_energy_tendsto_zero hε hgood hcd.le hd
  have hR := P.scalar_source_doob_dual_pairing_abs_tendsto_zero hε hgood hcd hd hC
    ψ hψ hamp hterminal u hu hheat hgrad
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hbound : ∀ᶠ i in atTop,
      |(∫ x, B i d x*ψ i x ∂ν i d)-
        (∫ x, kernelEvolution (P.metric i) (K i) c (B i c) d x*ψ i x ∂ν i d)| ≤
      2*A*(0-c)*Real.sqrt (D i)*Real.sqrt (C/2)+|∫ t in c..d, R i t| := by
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
    have hflow : Ioo q 0 ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).regular := Subset.rfl
    have hcarrier : Icc c d ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).carrier :=
      fun t ht => ⟨hqc.trans ht.1,ht.2.trans hd.le⟩
    have hi := closedTangent_actual_scalar_commutator_dual_cost S hS hflow hg hK hqc hcd
      hd le_rfl hcarrier (P.pole i) (P.unitNashAnchor i) hψi (hamp i) (u i) hui hheati hgradi
    exact hi.2.2
  have hlim : Tendsto (fun i => 2*A*(0-c)*Real.sqrt (D i)*Real.sqrt (C/2)+
      |∫ t in c..d, R i t|) atTop (𝓝 0) := by
    have ht := ((hD.sqrt.const_mul (2*A*(0-c))).mul_const (Real.sqrt (C/2))).add hR.2
    simpa only [Real.sqrt_zero,mul_zero,zero_mul,zero_add] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) hbound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
