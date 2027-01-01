/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreExistence
import RicciFlow.Analysis.Heat.Evolving.NormalKernelAdjoint
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr

import RicciFlow.Analysis.Heat.Evolving.NormalAdjointTerminalData
import RicciFlow.Analysis.Heat.Evolving.AdjointTerminalDataCongr
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCollar

/-!
# The exact original adjoint terminal-data law

Forward and reverse compact families give actual joint interior smoothness.
A genuine larger-slab kernel and uniqueness provide smooth local extensions
at both original outer endpoints, proving the exact original density field.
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

/-- The exact original local metric hypothesis produces an actual core
with every original adjoint terminal-data field in the inner-product lane. -/
theorem exists_classicalHeatKernelCore_with_adjoint_terminal_data
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ K : KernelFunction M, IsClassicalHeatKernelCore g a z K ∧
      Pseudolocality.AdjointTerminalDataLaw g K a z := by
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
  have hD := d.kernelFunction_adjoint_terminal_data basis (g a) G isOpen_Ioo isOpen_Ioo
    hG dR' hN hKJ (Ioo_subset_Icc_self.trans hcollar)
  exact ⟨K, hc, hD.congr_metric_kernel (fun t ht => (he t ht).symm) (fun _ _ => rfl)⟩

/-- Every original classical core satisfies the entire original adjoint
terminal-data law, including the left endpoint derivative and uniform terminal
trace, with no off-slab coefficient regularity assumed. -/
theorem IsClassicalHeatKernelCore.adjointTerminalDataLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.AdjointTerminalDataLaw g K a b := by
  by_cases hab : a ≤ b
  · obtain ⟨L, hL, hD⟩ := exists_classicalHeatKernelCore_with_adjoint_terminal_data g hab hg
    exact hD.congr_metric_kernel (fun _ _ => rfl) (hL.unique hK)
  · intro T hT
    exact (hab (hT.1.le.trans hT.2)).elim

/-- The exact original additional adjoint-data consumer field for every
full original kernel in the inner-product construction lane. -/
theorem IsEvolvingHeatKernel.adjointTerminalDataLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.AdjointTerminalDataLaw g K a b :=
  hK.classicalCore.adjointTerminalDataLaw hg

end RicciFlow.Analysis.Heat.Evolving
