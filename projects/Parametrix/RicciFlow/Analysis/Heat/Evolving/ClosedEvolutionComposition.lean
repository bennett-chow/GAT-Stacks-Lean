/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore

/-! # Composition of the actual signed evolution on the closed time triangle -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Actual signed continuous-data evolution composes through every ordered
intermediate time, including all equal-time and outer endpoint cases. -/
theorem IsClassicalHeatKernelCore.evolution_comp_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) {s r t : ℝ}
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    kernelEvolution g K r (kernelEvolution g K s φ r) t x =
      kernelEvolution g K s φ t x := by
  rcases eq_or_lt_of_le hrt with heq | hrt
  · subst t
    exact kernelEvolution_self g K r (kernelEvolution g K s φ r) x
  have hs : s ∈ Ico a b := ⟨has, hsr.trans_lt (hrt.trans_le htb)⟩
  have hr : r ∈ Ico a b := ⟨has.trans hsr, hrt.trans_le htb⟩
  have hu := hK.solvesContinuousData s hs φ hφ
  have hc : Continuous (kernelEvolution g K s φ r) :=
    hu.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hsr, hr.2.le⟩, mem_univ y⟩)
  have hur : IsHeatSolution g r b (kernelEvolution g K s φ r) (kernelEvolution g K s φ) :=
    { continuous := hu.continuous.mono
        (fun _ hq => ⟨⟨hsr.trans hq.1.1, hq.1.2⟩, hq.2⟩)
      spatialC2 := fun v hv => hu.spatialC2 v ⟨hsr.trans_lt hv.1, hv.2⟩
      equation := fun v hv => hu.equation v ⟨hsr.trans_lt hv.1, hv.2⟩
      initial := fun _ => rfl }
  exact (hK.uniqueContinuousData r hr _ hc _ hur t ⟨hrt.le, htb⟩ x).symm

end RicciFlow.Analysis.Heat.Evolving
