/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreExistence
import RicciFlow.Analysis.Heat.Evolving.NormalKernelAdjoint
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr

/-!
# The genuine adjoint under the original local metric hypothesis

Both normal atlases and the common collar are constructed from the original
local metric data. The earlier spatial smoothness and the exact endpoint-safe
adjoint law are transported to the original closed slab, without assumptions
on the total metric family outside that slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- The exact original local coefficient hypothesis produces a classical
kernel core with earlier spatial smoothness and the original adjoint law.
This remains the explicit Euclidean model lane; no full kernel claim is made. -/
theorem exists_classicalHeatKernelCore_with_adjoint
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ K : KernelFunction M, IsClassicalHeatKernelCore g a z K ∧
      (∀ s t, a ≤ s → s < t → t ≤ z → ∀ x,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s)) ∧
      (∀ s t, a ≤ s → s < t → t ≤ z → ∀ x y,
        HasDerivWithinAt (fun r => K x t y r)
          (-sliceLaplacian g s (fun v => K x t v s) y - volumeRateWithin g a z s y * K x t y s)
          (Icc a t) s) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G (fun _ _ => 0) N a z
  have hc : IsClassicalHeatKernelCore g a z K :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  let GR := fun r => G (-r)
  let QR := fun r x => -((1 / 2) * traceTimeDerivMetric I G (-r) x)
  have hGR := contMDiffOn_reverse_metric G hG
  have hQR := contMDiffOn_reverse_adjoint_potential (g a) G isOpen_Ioo hG
  have hcollarR : Icc (-(z + ε / 2)) (-(a - ε / 2)) ⊆
      Neg.neg ⁻¹' Ioo (a - ε) (z + ε) := by
    intro r hr
    exact hcollar ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨dR⟩ := exists_normalParametrixAtlas basis GR
    (isOpen_Ioo.preimage continuous_neg) hGR QR hQR hcollarR
  have hflip : Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2) =
      Ioo (-(z + ε / 2)) (-(a - ε / 2)) := by
    ext r
    change (a - ε / 2 < -r ∧ -r < z + ε / 2) ↔ (-(z + ε / 2) < r ∧ r < -(a - ε / 2))
    constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
  have dR' : NormalParametrixAtlas basis GR QR
      (Neg.neg ⁻¹' Ioo (a - ε) (z + ε)) (Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2)) := by
    rw [hflip]
    exact dR
  refine ⟨K, hc, ?_, ?_⟩
  · intro s t has hst htz x
    exact d.correctedKernel_contMDiff_earlier_space basis (g a) G isOpen_Ioo isOpen_Ioo hG
      dR' hN hKJ (Ioo_subset_Icc_self.trans hcollar) ⟨has, hst.le.trans htz⟩
      ⟨has.trans hst.le, htz⟩ hst x
  · intro s t has hst htz x y
    have hs : s ∈ Icc a z := ⟨has, hst.le.trans htz⟩
    have h := d.correctedKernel_adjoint_hasDerivWithinAt basis (g a) G isOpen_Ioo isOpen_Ioo hG
      dR' hN hKJ (Ioo_subset_Icc_self.trans hcollar) hs ⟨has.trans hst.le, htz⟩ hst y x
    rw [volumeRateWithin_congr_metric he hs y, he s hs] at h
    exact h

/-- Every original classical core has the same earlier spatial smoothness,
under the original local closed-slab metric hypothesis. -/
theorem IsClassicalHeatKernelCore.earlier_spatial_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (s t : ℝ) (has : a ≤ s) (hst : s < t) (htz : t ≤ z) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) := by
  obtain ⟨K₀, hK₀, hsm, _⟩ := exists_classicalHeatKernelCore_with_adjoint g
    (has.trans (hst.le.trans htz)) hg
  apply (hsm s t has hst htz x).congr
  intro y
  exact hK₀.unique hK (show ((t, x), (s, y)) ∈ kernelDomain M a z from ⟨has, hst, htz⟩)

/-- Every original classical core satisfies the exact original adjoint law,
including the earliest endpoint, without assumptions on off-slab metric values. -/
theorem IsClassicalHeatKernelCore.adjoint
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (s t : ℝ) (has : a ≤ s) (hst : s < t) (htz : t ≤ z) (x y : M) :
    HasDerivWithinAt (fun r => K x t y r)
      (-sliceLaplacian g s (fun v => K x t v s) y - volumeRateWithin g a z s y * K x t y s)
      (Icc a t) s := by
  obtain ⟨K₀, hK₀, _, hadj⟩ := exists_classicalHeatKernelCore_with_adjoint g
    (has.trans (hst.le.trans htz)) hg
  have he (r : ℝ) (hr : a ≤ r) (hrt : r < t) (v : M) : K x t v r = K₀ x t v r :=
    hK₀.unique hK (show ((t, x), (r, v)) ∈ kernelDomain M a z from ⟨hr, hrt, htz⟩)
  have hnear : (fun r => K x t y r) =ᶠ[𝓝[Icc a t] s] (fun r => K₀ x t y r) := by
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)]
      with r hr hrt
    exact he r hr.1 hrt y
  have h := (hadj s t has hst htz x y).congr_of_eventuallyEq_of_mem hnear
    (show s ∈ Icc a t from ⟨has, hst.le⟩)
  rw [← funext (he s has hst), ← he s has hst y] at h
  exact h

end RicciFlow.Analysis.Heat.Evolving
