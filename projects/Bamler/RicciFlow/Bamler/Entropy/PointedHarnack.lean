/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-!
# Pointwise differential Harnack inequality for the actual kernel

The heat-kernel development's actual Perelman density is the scalar bracket
used in Bamler III multiplied by the same positive kernel. Its terminal
entropy law is derived from the actual kernel. The Ricci equation is needed
only before the chosen pole, even when the kernel exists on a longer slab.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The source bracket times the actual kernel is exactly the existing
Perelman density, with the same time, potential and metric normalization. -/
theorem terminalV_eq_kernel_bracket_mul_density
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p x : M) :
    terminalV S K p T (T - s) x =
      perelmanDifferentialBracket (S.base.metric s) (T - s)
        (kernelPotential S.base.metric K s T p) x * K p T x s := by
  rw [terminalV_eq_slicePerelmanV]
  have hu : terminalDensity K p T (T - s) = (fun y => K p T y s) := by
    funext y
    simp only [terminalDensity, sub_sub_cancel]
  rw [hu]
  simp only [sub_sub_cancel]
  unfold slicePerelmanV
  rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p]
  rfl

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

/-- Perelman's pointwise differential Harnack inequality for the actual
conjugate heat kernel, including the earliest slab face. The terminal entropy
law and positive density are consequences of the kernel, not extra inputs. -/
theorem kernel_perelmanDifferentialBracket_nonpos
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p x : M) :
    perelmanDifferentialBracket (S.base.metric s) (T - s)
      (kernelPotential S.base.metric K s T p) x ≤ 0 := by
  have haT := has.trans_lt hsT
  have hK' := hK.restrict hg le_rfl haT hTb
  have hg' := hg.mono le_rfl hTb
  have hE := (analyticOutputs_of_full_kernel hK' haT hg').weightedEntropy
  have hv := terminalV_nonpos S hS hflow hg' hK' hE ⟨haT, le_rfl⟩
    ⟨sub_pos.mpr hsT, sub_le_sub_left has T⟩ p x
  rw [terminalV_eq_kernel_bracket_mul_density S hK has hsT hTb p x] at hv
  exact nonpos_of_mul_nonpos_left hv (hK.positive s T has hsT hTb p x)

end RicciFlow.Bamler.Entropy
