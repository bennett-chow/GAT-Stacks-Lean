/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Parabolic.PotentialEvolution
import RicciFlow.MeasureTheory.Integral.ContinuousSeparation
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Conditional uniqueness of compact evolving heat kernels

Actual potential heat solutions are unique by the compact comparison theorem.
Continuous kernel densities representing those solutions therefore agree on the
positive time-separation domain. The canonical heat-kernel API is the Q=0 case.
The density argument needs no all-orders bootstrap, mass law, positivity,
or preexisting uniqueness field.

No heat kernel is constructed here. In particular, the full general-potential
classical construction and its choice independence remain separate obligations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Local smooth extensions imply continuity relative to the valid kernel domain. -/
theorem KernelSmoothOn.continuousOn {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) :
    ContinuousOn (kernelUncurry K) (kernelDomain M a b) := by
  intro p hp
  obtain ⟨U, hU, F, hF, heq⟩ := hK p hp
  have hc : ContinuousAt F p := (hF.continuousOn p (mem_of_mem_nhds hU)).continuousAt hU
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hqU hqD
  exact (heq ⟨hqU, hqD⟩).symm

/-- Earlier spatial slices are continuous, including the outer slab endpoints. -/
theorem KernelSmoothOn.continuous_earlier {K : KernelFunction M} {a b s t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) : Continuous (fun y => K x t y s) := by
  exact hK.continuousOn.comp_continuous (f := fun y => ((t, x), (s, y)))
    (by fun_prop)
    (fun _ => ⟨has, hst, htb⟩)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- Two supplied finite-regularity heat solutions with the same initial data agree. -/
theorem IsHeatSolution.unique {g : ℝ → SmoothRiemannianMetric I M} {s b : ℝ}
    {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsHeatSolution g s b φ u) (hv : IsHeatSolution g s b φ v) :
    ∀ t ∈ Icc s b, ∀ x, u t x = v t x := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun r => LeviCivita (g r), fun r => LeviCivita_isMetricCompatible (g r)⟩
  apply compact_potential_solution_unique G s b 0 (fun _ _ => 0) u v
    hu.continuous hv.continuous hu.spatialC2 hv.spatialC2
    (fun t ht x => (hu.equation t ht x).differentiableAt)
    (fun t ht x => (hv.equation t ht x).differentiableAt)
    (by simp)
  · intro t ht x
    rw [(hu.equation t ht x).deriv]
    simp [G, laplacianAt, sliceLaplacian]
  · intro t ht x
    rw [(hv.equation t ht x).deriv]
    simp [G, laplacianAt, sliceLaplacian]
  · exact fun x => (hu.initial x).trans (hv.initial x).symm

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Continuous densities representing actual solutions of the same potential
heat equation agree. This is a finite-regularity engine for arbitrary supplied
classical constructions; it does not assume kernel existence or uniqueness. -/
theorem kernel_eqOn_of_potential_solutions
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {a b c : ℝ}
    {K L : KernelFunction M}
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hK : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x, Continuous (fun y => K x t y s))
    (hL : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x, Continuous (fun y => L x t y s))
    (hKcontinuous : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
      ContinuousOn (Function.uncurry (kernelEvolution g K s φ)) (Icc s b ×ˢ univ))
    (hLcontinuous : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
      ContinuousOn (Function.uncurry (kernelEvolution g L s φ)) (Icc s b ×ˢ univ))
    (hKspace : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ → ∀ t ∈ Ioo s b,
      ContMDiff I 𝓘(ℝ, ℝ) 2 (kernelEvolution g K s φ t))
    (hLspace : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ → ∀ t ∈ Ioo s b,
      ContMDiff I 𝓘(ℝ, ℝ) 2 (kernelEvolution g L s φ t))
    (hKequation : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ → ∀ t ∈ Ioo s b, ∀ x,
      HasDerivAt (fun r => kernelEvolution g K s φ r x)
        (sliceLaplacian g t (kernelEvolution g K s φ t) x -
          Q t x * kernelEvolution g K s φ t x) t)
    (hLequation : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ → ∀ t ∈ Ioo s b, ∀ x,
      HasDerivAt (fun r => kernelEvolution g L s φ r x)
        (sliceLaplacian g t (kernelEvolution g L s φ t) x -
          Q t x * kernelEvolution g L s φ t x) t) :
    EqOn (kernelUncurry K) (kernelUncurry L) (kernelDomain M a b) := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun r => LeviCivita (g r), fun r => LeviCivita_isMetricCompatible (g r)⟩
  rintro ⟨⟨t, x⟩, s, y⟩ ⟨has, hst, htb⟩
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : (sliceVolume g s).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have heq : (fun z => K x t z s) = (fun z => L x t z s) := by
    apply eq_of_continuous_integral_tests (μ := sliceVolume g s)
      (hK s t has hst htb x) (hL s t has hst htb x)
    intro φ hφ
    have hsol := compact_potential_solution_unique G s b c Q
      (kernelEvolution g K s φ) (kernelEvolution g L s φ)
      (hKcontinuous s hs φ hφ) (hLcontinuous s hs φ hφ)
      (hKspace s hs φ hφ) (hLspace s hs φ hφ)
      (fun r hr z => (hKequation s hs φ hφ r hr z).differentiableAt)
      (fun r hr z => (hLequation s hs φ hφ r hr z).differentiableAt)
      (fun r hr z => hQ r ⟨has.trans_lt hr.1, hr.2⟩ z)
      (fun r hr z => by
        rw [(hKequation s hs φ hφ r hr z).deriv]
        simp [G, laplacianAt, sliceLaplacian])
      (fun r hr z => by
        rw [(hLequation s hs φ hφ r hr z).deriv]
        simp [G, laplacianAt, sliceLaplacian])
      (fun z => by simp) t ⟨hst.le, htb⟩ x
    simpa [kernelEvolution, hst.ne'] using hsol
  exact congrFun heq y

/-- Continuous densities representing actual heat solutions agree before any
higher-regularity bootstrap. The earlier slice volume is used for both kernels. -/
theorem kernel_eqOn_of_solvesContinuousData
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} {K L : KernelFunction M}
    (hK : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x, Continuous (fun y => K x t y s))
    (hL : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x, Continuous (fun y => L x t y s))
    (hKsolves : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s b φ (kernelEvolution g K s φ))
    (hLsolves : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s b φ (kernelEvolution g L s φ)) :
    EqOn (kernelUncurry K) (kernelUncurry L) (kernelDomain M a b) := by
  apply kernel_eqOn_of_potential_solutions g (fun _ _ => 0) (c := 0)
    (by simp) hK hL
    (fun s hs φ hφ => (hKsolves s hs φ hφ).continuous)
    (fun s hs φ hφ => (hLsolves s hs φ hφ).continuous)
    (fun s hs φ hφ => (hKsolves s hs φ hφ).spatialC2)
    (fun s hs φ hφ => (hLsolves s hs φ hφ).spatialC2)
  · intro s hs φ hφ t ht x
    simpa using (hKsolves s hs φ hφ).equation t ht x
  · intro s hs φ hφ t ht x
    simpa using (hLsolves s hs φ hφ).equation t ht x

/-- Conditional uniqueness on the genuine kernel domain. This proof uses only
regularity and the actual solution property, never the uniqueness field. -/
theorem IsEvolvingHeatKernel.eqOn {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K L : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hL : IsEvolvingHeatKernel g a b L) :
    EqOn (kernelUncurry K) (kernelUncurry L) (kernelDomain M a b) :=
  kernel_eqOn_of_solvesContinuousData g
    (fun _ _ has hst htb x => hK.smooth.continuous_earlier has hst htb x)
    (fun _ _ has hst htb x => hL.smooth.continuous_earlier has hst htb x)
    hK.solvesContinuousData hL.solvesContinuousData

end RicciFlow.Analysis.Heat.Evolving
