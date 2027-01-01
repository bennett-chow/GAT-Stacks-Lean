/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Consuming the shared kernel's existing smooth-extension field

These are consequences of the supplied field, not a construction of a kernel
or a proof of any shared producer target.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Manifold
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The unchanged local-extension field implies joint smoothness on the actual
positive time-separation domain, including its outer slab endpoints. -/
theorem KernelSmoothOn.contMDiffOn {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b) := by
  intro p hp
  obtain ⟨U, hU, F, hF, heq⟩ := hK p hp
  apply (hF.contMDiffAt hU).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, eventually_mem_nhdsWithin] with z hz hzd
  exact (heq ⟨hz, hzd⟩).symm

omit [IsManifold I ∞ M] in
/-- Freezing the later pole leaves a smooth earlier density all the way to the
original initial time. The diagonal time itself is excluded. -/
theorem KernelSmoothOn.contMDiffOn_fixed_pole {K : KernelFunction M} {a b T : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hT : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K p T q.2 q.1) (Ico a T ×ˢ univ) :=
  hK.contMDiffOn.comp (s := Ico a T ×ˢ univ)
    ((contMDiffOn_const (c := (T, p))).prodMk contMDiffOn_id)
    (fun _ hq => ⟨hq.1.1, hq.1.2, hT⟩)

omit [IsManifold I ∞ M] in
/-- Freezing the earlier pole leaves a smooth later density through the
original final time. The diagonal time itself is excluded. -/
theorem KernelSmoothOn.contMDiffOn_fixed_earlier_pole {K : KernelFunction M} {a b s : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (has : a ≤ s) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K q.2 q.1 y s) (Ioc s b ×ˢ univ) :=
  hK.contMDiffOn.comp (s := Ioc s b ×ˢ univ)
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := (s, y))))
    (fun _ hq => ⟨has, hq.1.1, hq.1.2⟩)

end RicciFlow.Analysis.Heat.Evolving
