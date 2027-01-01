/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Parabolic.PotentialExtension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Closed-slab construction of the genuine general-potential kernel

Metric and potential extensions give one common collar for the actual
parametrix construction. Exact coefficient locality returns every classical
field and exact-domain uniqueness on the original closed slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)]

/-- Genuine locally smooth metric and potential coefficients on the closed
slab construct the unique classical potential kernel in an inner-product model.
The atlas, common collar and solutions are constructed, and tangent-bundle
Hausdorffness is derived. Neither connectedness nor zero potential is required. -/
theorem exists_classicalPotentialKernelCore_innerProduct
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ K : KernelFunction M, IsClassicalPotentialKernelCore g Q a z K ∧
      ∀ K' : KernelFunction M, IsClassicalPotentialKernelCore g Q a z K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a z) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG Qext
    hQext.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G Qext N a z
  have hc : IsClassicalPotentialKernelCore g Q a z K :=
    (d.kernelFunction_potential_core basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_coefficients
        (fun t ht => (he t ht).symm) (fun t ht => (heQ ht).symm)
  exact ⟨K, hc, fun _ hK' => hc.unique hK'⟩

end RicciFlow.Analysis.Heat.Evolving
