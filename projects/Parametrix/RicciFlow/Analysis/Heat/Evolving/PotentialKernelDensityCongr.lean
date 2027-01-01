/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore

/-! # Changing only off-domain values of a classical potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equality of densities on the actual positive-gap domain preserves the
identity-extended evolution on its entire closed time triangle. -/
theorem kernelEvolution_congr_density
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} {K L : KernelFunction M}
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (φ : M → ℝ) :
    kernelEvolution g L s φ t = kernelEvolution g K s φ t := by
  funext x
  by_cases h : t = s
  · simp only [kernelEvolution, h, ite_true]
  · have hst' : s < t := lt_of_le_of_ne hst (Ne.symm h)
    simp only [kernelEvolution, h, ite_false]
    apply integral_congr_ae
    filter_upwards with y
    rw [show L x t y s = K x t y s from he (x := ((t, x), (s, y))) ⟨hs, hst', ht⟩]

/-- A classical core depends only on its density on the genuine positive-gap
domain. Equal-time and off-slab scalar values impose no additional condition. -/
theorem IsClassicalPotentialKernelCore.congr_density
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K L : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b)) :
    IsClassicalPotentialKernelCore g Q a b L := by
  have he' (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
      L x t y s = K x t y s := he (x := ((t, x), (s, y))) ⟨has, hst, htb⟩
  have hu (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (t : ℝ) (ht : t ∈ Icc s b) :
      kernelEvolution g L s φ t = kernelEvolution g K s φ t :=
    kernelEvolution_congr_density g he hs.1 ht.1 ht.2 φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb
    exact (hK.continuousPoles s t has hst htb).congr (fun p =>
      (he' s t has hst htb p.2 p.1).symm)
  · intro s t has hst htb y
    exact (hK.spatialSmooth s t has hst htb y).congr (fun x => he' s t has hst htb x y)
  · intro s t has hst htb x y
    rw [he' s t has hst htb x y]
    exact hK.nonnegative s t has hst htb x y
  · intro s t has hst htb x y
    have hn : (fun r => L x r y s) =ᶠ[𝓝[Icc s b] t] (fun r => K x r y s) := by
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Icc s b))
        (Ioi_mem_nhds hst)] with r hr hrs
      exact he' s r has hrs hr.2 x y
    have hd := (hK.forward s t has hst htb x y).congr_of_eventuallyEq hn
      (he' s t has hst htb x y)
    simpa only [funext (fun v => he' s t has hst htb v y)] using hd
  · intro s t has hst htb x φ hφ
    simpa only [he' s t has hst htb] using hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    simpa only [he' s t has hst htb] using hK.integrableLater s t has hst htb y φ hφ
  · intro s r t has hsr hrt htb x y
    simpa only [he' s t has (hsr.trans hrt) htb,
      he' r t (has.trans hsr.le) hrt htb, he' s r has hsr (hrt.le.trans htb)] using
      hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    exact (hK.solvesContinuousData s hs φ hφ).congr hs.2.le
      (fun t ht x => congrFun (hu s hs φ t ht) x)
  · intro s hs φ hφ u hu' t ht x
    rw [hu s hs φ t ht]
    exact hK.uniqueContinuousData s hs φ hφ u hu' t ht x
  · intro s hs φ hφ U hU
    filter_upwards [hK.uniformInitial s hs φ hφ U hU, self_mem_nhdsWithin] with t ht ht'
    intro x
    rw [hu s hs φ t ⟨ht'.1.le, ht'.2⟩]
    exact ht x

end RicciFlow.Analysis.Heat.Evolving
