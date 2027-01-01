/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationCoefficients
import RicciFlow.Analysis.Heat.Evolving.KernelObservationLocalInverse
import RicciFlow.Analysis.Heat.Evolving.KernelWithinRegularity
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Identifying observation operators with the actual original Laplacians -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {a b : ℝ} {K : KernelFunction M}

/-- The later observation cylinder operator is the actual original Laplacian
subtracted from the within-time derivative on the same closed time window. -/
theorem later_cylinderOperator_eq_intrinsic (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain) :
    cylinderOperator B.later b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.laterPrincipal g) (B.laterDrift g)
      (fun t x => (kernelUncurry K ∘ B.pointMap) ((t, x), w.2)) w.1.1 w.1.2 =
    derivWithin (fun t => K (B.pointMap w).1.2 t (B.pointMap w).2.2 (-w.2.1))
      (Icc B.later b) w.1.1 -
    laplacian (LeviCivita (g w.1.1)) (g w.1.1)
      (fun x => K x w.1.1 (B.pointMap w).2.2 (-w.2.1)) (B.pointMap w).1.2 := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  have hs := contMDiff_kernel_later_slice hK hd.1 hd.2.1 hd.2.2 (B.pointMap w).2.2
  have hcore := hs.comp (contMDiff_subtype_val (I := I) (U := B.source))
  have hh := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    B.later b (fun r => (g r).restrictOpen B.source) B.laterChart
    (fun t (x : B.source) => K x.val t (B.pointMap w).2.2 (-w.2.1))
    (parabolicPoint w.1.1 w.1.2) hcore hw.1.2
  simp only [parabolicPoint_time, parabolicPoint_space] at hh
  rw [laplacian_restrictOpen (g w.1.1) B.source
    (fun x => K x w.1.1 (B.pointMap w).2.2 (-w.2.1)) hs] at hh
  exact hh

/-- The reflected earlier cylinder uses the actual earlier metric Laplacian;
the time derivative is with respect to the explicitly reversed original time. -/
theorem earlier_cylinderOperator_eq_intrinsic (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain) :
    cylinderOperator (-B.earlier) (-a) (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.earlierPrincipal g) (B.earlierDrift g)
      (fun t x => (kernelUncurry K ∘ B.pointMap) (w.1, (t, x))) w.2.1 w.2.2 =
    derivWithin (fun r => K (B.pointMap w).1.2 w.1.1 (B.pointMap w).2.2 (-r))
      (Icc (-B.earlier) (-a)) w.2.1 -
    laplacian (LeviCivita (g (-w.2.1))) (g (-w.2.1))
      (fun y => K (B.pointMap w).1.2 w.1.1 y (-w.2.1)) (B.pointMap w).2.2 := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  have hs := contMDiff_kernel_earlier_slice hK hd.1 hd.2.1 hd.2.2 (B.pointMap w).1.2
  have hcore := hs.comp (contMDiff_subtype_val (I := I) (U := B.source))
  have hh := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    (-B.earlier) (-a) (fun r => (g (-r)).restrictOpen B.source) B.earlierChart
    (fun r (y : B.source) => K (B.pointMap w).1.2 w.1.1 y.val (-r))
    (parabolicPoint w.2.1 w.2.2) hcore hw.2.2
  simp only [parabolicPoint_time, parabolicPoint_space] at hh
  rw [laplacian_restrictOpen (g (-w.2.1)) B.source
    (fun y => K (B.pointMap w).1.2 w.1.1 y (-w.2.1)) hs] at hh
  exact hh

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
