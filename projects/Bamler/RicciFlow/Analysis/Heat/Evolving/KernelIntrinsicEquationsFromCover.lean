/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationIntrinsicEquations
import RicciFlow.Analysis.Heat.Evolving.KernelObservationLocalEquations
import RicciFlow.Analysis.Heat.Evolving.KernelObservationSmoothness

/-! # Global intrinsic equations from the common observation limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {a b : ℝ}

/-- The same closed-box smooth limit and both actual full-jet equations yield
joint intrinsic within-smoothness and the actual forward and adjoint equations
everywhere on the original positive-gap domain, with one-sided endpoint laws. -/
theorem kernel_intrinsic_equations_of_observation_cover
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (B : ι → KernelObservationBox I M a b)
    (hcover : ∀ w ∈ kernelDomain M a b, ∃ i,
      (B i).pointMap '' (B i).observationSet ∈ 𝓝[kernelDomain M a b] w)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet)
    (heq : ∀ i, ∀ w ∈ (B i).observationSet,
      fullJetOperator (B i).observationSet (kernelUncurry K ∘ (B i).pointMap) w ((1, 0), 0)
        (fun j => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j), 0))
        ((B i).laterPrincipal g w.1.1 w.1.2) ((0, (B i).laterDrift g w.1.1 w.1.2), 0) = 0 ∧
      fullJetOperator (B i).observationSet (kernelUncurry K ∘ (B i).pointMap) w (0, (1, 0))
        (fun j => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)))
        ((B i).earlierPrincipal g w.2.1 w.2.2) (0, (0, (B i).earlierDrift g w.2.1 w.2.2)) =
          (B i).earlierPotential g w.2.1 w.2.2 * (kernelUncurry K ∘ (B i).pointMap) w) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b) ∧
    ∀ q ∈ kernelDomain M a b,
      HasDerivWithinAt (fun r => K q.1.2 r q.2.2 q.2.1)
        (laplacian (LeviCivita (g q.1.1)) (g q.1.1)
          (fun x => K x q.1.1 q.2.2 q.2.1) q.1.2) (Icc q.2.1 b) q.1.1 ∧
      HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
        (-laplacian (LeviCivita (g q.2.1)) (g q.2.1)
          (fun y => K q.1.2 q.1.1 y q.2.1) q.2.2 -
          volumeRateWithin g a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1) q.2.1 := by
  have hK := contMDiffOn_kernel_of_observation_cover K B hcover hsm
  refine ⟨hK, ?_⟩
  intro q hq
  obtain ⟨i, hi⟩ := hcover q hq
  obtain ⟨w, hw, hmap⟩ := mem_of_mem_nhdsWithin hq hi
  have himage : (B i).pointMap '' (B i).observationSet ∈
      𝓝[kernelDomain M a b] (B i).pointMap w := by rw [hmap]; exact hi
  have hcyl := (B i).cylinder_equations_of_box_jets g (hsm i) hw himage
    (heq i w hw).1 (heq i w hw).2
  rw [← hmap]
  exact ⟨(B i).hasDerivWithinAt_forward_of_cylinder g hK
      ((B i).observationSet_subset_derivativeDomain hw) himage hcyl.1,
    (B i).hasDerivWithinAt_adjoint_of_cylinder g hK
      ((B i).observationSet_subset_derivativeDomain hw) himage hcyl.2⟩

end RicciFlow.Analysis.Heat.Evolving
