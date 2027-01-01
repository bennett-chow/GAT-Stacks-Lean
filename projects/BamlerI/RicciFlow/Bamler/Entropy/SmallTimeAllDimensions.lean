/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SmallTimeSmoothUniform
import RicciFlow.Bamler.Entropy.SmallTime
import RicciFlow.Bamler.Entropy.ZeroDimensional
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-!
# Uniform small-time Nash entropy in every dimension

One fixed compact locally smooth metric family and its actual full kernel
give the same uniform limit in every finite dimension. In dimension zero,
the kernel itself supplies preconnectedness and the actual positive-gap
entropy is zero. No connectedness hypothesis is added to the supplied-kernel
theorem. The closed-scale endpoint is the explicit zero extension; arbitrary
supplied-kernel diagonal values are not identified with that extension.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Uniform small-time Nash entropy for one fixed compact locally smooth
metric family in every finite dimension. All poles and both closed terminal
time faces are included; the reference remains the original time `T-τ`.
The modulus can depend on the fixed family and slab. -/
theorem tendstoUniformlyOn_pointedNashEntropy_zero_all_dimensions
    {g : ℝ → SmoothRiemannianMetric I M} {a b c : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a < c) :
    TendstoUniformlyOn (fun τ (p : ℝ × M) => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ univ) := by
  by_cases hn : Module.finrank ℝ E = 0
  · let : PreconnectedSpace M := hK.preconnectedSpace hab
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin] with τ hτ p hp
    have he := pointedNashEntropy_eq_zero_of_finrank_eq_zero hK hn
      (show a ≤ p.1 - τ by linarith [hp.1.1, hτ.2])
      (show p.1 - τ < p.1 by linarith [hτ.1]) hp.1.2 p.2
    simpa only [he, dist_self] using hε
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact tendstoUniformlyOn_pointedNashEntropy_zero hK hab hg hac

/-- The pointwise positive-scale limit includes a pole at the terminal slab
face, without any positive-dimension or connectedness hypothesis. -/
theorem tendsto_pointedNashEntropy_zero_all_dimensions
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (x : M) :
    Tendsto (fun τ => pointedNashEntropy g K (T - τ) T x)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0) := by
  have hu : TendstoUniformlyOn
      (fun τ (p : ℝ × M) => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (T - a)] 0) (Icc T b ×ˢ univ) :=
    tendstoUniformlyOn_pointedNashEntropy_zero_all_dimensions
      (I := I) (g := g) (K := K) (a := a) (b := b) (c := T)
      hK (hT.1.trans_le hT.2) hg hT.1
  have hp : (T, x) ∈ Icc T b ×ˢ (univ : Set M) := ⟨⟨le_rfl, hT.2⟩, mem_univ x⟩
  exact hu.tendsto_at (x := (T, x)) hp

/-- The explicit zero-scale extension is continuous on the entire closed
physical scale interval in every finite dimension. This does not impose a
value on the diagonal of an arbitrary supplied heat kernel. -/
theorem continuousOn_update_pointedNashEntropy_all_dimensions
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (x : M) :
    ContinuousOn (Function.update
      (fun τ => pointedNashEntropy g K (T - τ) T x) 0 0) (Icc 0 (T - a)) := by
  classical
  rw [continuousOn_update_iff, Icc_sdiff_left]
  exact ⟨pointedNashEntropy_continuousOn_scale hK hg hT.2 x,
    fun _ => tendsto_pointedNashEntropy_zero_all_dimensions hK hg hT x⟩

end RicciFlow.Bamler.Entropy
