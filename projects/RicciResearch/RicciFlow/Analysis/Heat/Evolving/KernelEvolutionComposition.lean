/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-!
# Composition of the actual scalar heat evolution

Uniqueness of the classical heat solution gives the two-time propagator law
on continuous data, including coinciding time endpoints. No extra semigroup
or differentiability assumption on the initial datum is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual evolution preserves continuity of scalar data, including
its initial value and the terminal endpoint. -/
theorem IsEvolvingHeatKernel.continuous_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) : Continuous (kernelEvolution g K s φ t) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    change Continuous (fun x => kernelEvolution g K s φ s x)
    simpa only [kernelEvolution_self] using hφ
  · have hu := hK.solvesContinuousData s ⟨has, hlt.trans_le htb⟩ φ hφ
    have hc := hu.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun y : M => (t,y)) univ (Icc s b ×ˢ univ) from
        fun _ _ => ⟨⟨hlt.le, htb⟩, mem_univ _⟩)
    exact continuousOn_univ.mp hc

/-- Evolve continuous data from `s` to `r`, then from `r` to `t`. The result
is the same actual scalar evolution from `s` to `t`, including equal times. -/
theorem IsEvolvingHeatKernel.kernelEvolution_comp
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    kernelEvolution g K r (kernelEvolution g K s φ r) t x =
      kernelEvolution g K s φ t x := by
  rcases hrt.eq_or_lt with he | hrt
  · subst t
    rw [kernelEvolution_self]
  have hsb : s < b := hsr.trans_lt (hrt.trans_le htb)
  have hrb : r < b := hrt.trans_le htb
  have hu := hK.solvesContinuousData s ⟨has, hsb⟩ φ hφ
  have hφr := hK.continuous_kernelEvolution has hsr hrb.le φ hφ
  have hur : IsHeatSolution g r b (kernelEvolution g K s φ r)
      (kernelEvolution g K s φ) := {
    continuous := hu.continuous.mono (Set.prod_mono (Icc_subset_Icc hsr le_rfl) Subset.rfl)
    spatialC2 := fun q hq => hu.spatialC2 q ⟨hsr.trans_lt hq.1, hq.2⟩
    equation := fun q hq => hu.equation q ⟨hsr.trans_lt hq.1, hq.2⟩
    initial := fun _ => rfl }
  exact (hK.uniqueContinuousData r ⟨has.trans hsr, hrb⟩ _ hφr _ hur t
    ⟨hrt.le, htb⟩ x).symm
end RicciFlow.Analysis.Heat.Evolving
