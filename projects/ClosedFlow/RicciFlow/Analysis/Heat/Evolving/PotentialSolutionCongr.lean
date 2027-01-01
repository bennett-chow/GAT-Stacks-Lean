/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolution
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-!
# Exact solution congruence on the original closed time slab

Equality on the original slab transports the actual solution class, and only
that equality is needed. The zero-potential class is exactly the existing
KernelFoundations heat-solution contract, without a changed endpoint or an
extra initial-data derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Equality on the actual closed slab transports the original solution class,
including genuine interior derivatives and the original initial value. -/
theorem IsPotentialHeatSolution.congr
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u) (hab : a ≤ b)
    (he : ∀ t ∈ Icc a b, ∀ x, v t x = u t x) :
    IsPotentialHeatSolution g Q a b φ v where
  continuous := hu.continuous.congr (fun p hp => he p.1 hp.1 p.2)
  spatialC2 := fun t ht => (hu.spatialC2 t ht).congr (he t ⟨ht.1.le, ht.2.le⟩)
  equation := fun t ht x => by
    have hd := (hu.equation t ht x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun r hr => he r hr x))
    rw [funext (he t ⟨ht.1.le, ht.2.le⟩)]
    exact hd
  initial := fun x => (he a ⟨le_rfl, hab⟩ x).trans (hu.initial x)

/-- The actual coefficients need agree only on the original time slab to
transport the equation; no off-slab values are used. -/
theorem IsPotentialHeatSolution.congr_coefficients
    {g g' : ℝ → SmoothRiemannianMetric I M} {Q Q' : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hg : EqOn g' g (Icc a b)) (hQ : EqOn Q' Q (Icc a b)) :
    IsPotentialHeatSolution g' Q' a b φ u where
  continuous := hu.continuous
  spatialC2 := hu.spatialC2
  equation := fun t ht x => by
    rw [hg ⟨ht.1.le, ht.2.le⟩, hQ ⟨ht.1.le, ht.2.le⟩]
    exact hu.equation t ht x
  initial := hu.initial

/-- Zero potential gives precisely the existing original heat-solution
contract, with identical initial trace and finite-regularity requirements. -/
theorem isHeatSolution_iff_potential_zero
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (φ : M → ℝ) (u : ℝ → M → ℝ) :
    IsHeatSolution g a b φ u ↔ IsPotentialHeatSolution g (fun _ _ => 0) a b φ u := by
  constructor
  · intro h
    refine ⟨h.continuous, h.spatialC2, ?_, h.initial⟩
    intro t ht x
    simpa only [laplacianSubPotential, sliceLaplacian, zero_mul, sub_zero] using h.equation t ht x
  · intro h
    refine ⟨h.continuous, h.spatialC2, ?_, h.initial⟩
    intro t ht x
    simpa only [laplacianSubPotential, sliceLaplacian, zero_mul, sub_zero] using h.equation t ht x

end RicciFlow.Analysis.Heat.Evolving
