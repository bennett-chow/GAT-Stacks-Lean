/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCollar

/-!
# Actual continuous-data evolution derivatives through the final face

A constructed coefficient-and-kernel collar gives the genuine original
one-sided generator equation, without hypotheses on off-slab values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual continuous-data evolution has the canonical generator as its
within-time derivative at every positive gap, including the final face. -/
theorem IsClassicalPotentialKernelCore.evolution_hasDerivWithinAt
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b s t : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    HasDerivWithinAt (fun r => kernelEvolution g K s φ r x)
      (laplacianSubPotential (g t) (Q t) (kernelEvolution g K s φ t) x) (Icc s b) t := by
  have hab : a < b := has.trans_lt (hst.trans_le htb)
  have hs : s ∈ Icc a b := ⟨has, hst.le.trans htb⟩
  have ht : t ∈ Icc a b := ⟨has.trans hst.le, htb⟩
  obtain ⟨ε, hε, G, Qext, L, heG, heQ, hQext, hG, hL, heK⟩ :=
    hK.exists_collar hab.le hg hQ
  have he (r : ℝ) (hr : r ∈ Icc s b) (y : M) :
      kernelEvolution g K s φ r y = kernelEvolution G L s φ r y := by
    by_cases hrs : r = s
    · simp [kernelEvolution, hrs]
    · have hsr : s < r := lt_of_le_of_ne hr.1 (Ne.symm hrs)
      simp only [kernelEvolution, ite_eq_right hrs, sliceVolume, heG hs]
      apply integral_congr_ae
      filter_upwards with z
      congr 1
      exact (heK (show ((r, y), (s, z)) ∈ kernelDomain M a b from ⟨has, hsr, hr.2⟩)).symm
  have hd := ((hL.solvesContinuousData s ⟨by linarith, by linarith⟩ φ hφ).equation t
    ⟨hst, by linarith⟩ x).hasDerivWithinAt (s := Icc s b)
  have hd' := hd.congr_of_eventuallyEq_of_mem
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact he r hr x) (show t ∈ Icc s b from ⟨hst.le, htb⟩)
  apply hd'.congr_deriv
  rw [heG ht, heQ ht, ← funext (he t ⟨hst.le, htb⟩)]

end RicciFlow.Analysis.Heat.Evolving
