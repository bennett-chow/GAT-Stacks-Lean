/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationIntrinsicOperator
import RicciFlow.Analysis.Heat.Evolving.KernelObservationTimeNeighborhood

/-! # Original intrinsic equations from the actual observation cylinders -/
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

/-- The actual later cylinder equation recovers the intrinsic forward heat
law within the full original interval, including its terminal face. -/
theorem hasDerivWithinAt_forward_of_cylinder (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] B.pointMap w)
    (heq : cylinderOperator B.later b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.laterPrincipal g) (B.laterDrift g)
      (fun t x => (kernelUncurry K ∘ B.pointMap) ((t, x), w.2)) w.1.1 w.1.2 = 0) :
    HasDerivWithinAt (fun r => K (B.pointMap w).1.2 r (B.pointMap w).2.2 (-w.2.1))
      (laplacian (LeviCivita (g w.1.1)) (g w.1.1)
        (fun x => K x w.1.1 (B.pointMap w).2.2 (-w.2.1)) (B.pointMap w).1.2)
      (Icc (-w.2.1) b) w.1.1 := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  have hgap := B.earlier_lt_buffer.trans (B.buffers_separated.trans B.buffer_lt_later)
  have hdt := (contDiffWithinAt_kernel_later_time hK hd.1 hd.2.1 hd.2.2
    (B.pointMap w).1.2 (B.pointMap w).2.2).differentiableWithinAt (by simp)
  have hsmall := hdt.mono (show Icc B.later b ⊆ Icc (-w.2.1) b from
    fun r hr => ⟨by linarith [hw.2.1.1, hr.1], hr.2⟩)
  rw [B.later_cylinderOperator_eq_intrinsic g hK hw, sub_eq_zero] at heq
  change derivWithin (fun r => K (B.pointMap w).1.2 r (B.pointMap w).2.2
    (B.pointMap w).2.1) (Icc B.later b) (B.pointMap w).1.1 = _ at heq
  have hder := hsmall.hasDerivWithinAt
  rw [heq] at hder
  exact hder.mono_of_mem_nhdsWithin (B.later_timeWindow_mem_nhdsWithin hw himage)

/-- Reversing the earlier cylinder equation gives the actual adjoint law with
minus Laplacian and minus original volume rate, on the full backward interval. -/
theorem hasDerivWithinAt_adjoint_of_cylinder (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] B.pointMap w)
    (heq : cylinderOperator (-B.earlier) (-a)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.earlierPrincipal g) (B.earlierDrift g)
      (fun t x => (kernelUncurry K ∘ B.pointMap) (w.1, (t, x))) w.2.1 w.2.2 =
        B.earlierPotential g w.2.1 w.2.2 * (kernelUncurry K ∘ B.pointMap) w) :
    HasDerivWithinAt (fun r => K (B.pointMap w).1.2 w.1.1 (B.pointMap w).2.2 r)
      (-laplacian (LeviCivita (g (-w.2.1))) (g (-w.2.1))
        (fun y => K (B.pointMap w).1.2 w.1.1 y (-w.2.1)) (B.pointMap w).2.2 -
        volumeRateWithin g a b (-w.2.1) (B.pointMap w).2.2 *
          K (B.pointMap w).1.2 w.1.1 (B.pointMap w).2.2 (-w.2.1))
      (Icc a w.1.1) (-w.2.1) := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  have hgap := B.earlier_lt_buffer.trans (B.buffers_separated.trans B.buffer_lt_later)
  have hdt := (contDiffWithinAt_kernel_earlier_time hK hd.1 hd.2.1 hd.2.2
    (B.pointMap w).1.2 (B.pointMap w).2.2).differentiableWithinAt (by simp)
  have hrev : DifferentiableWithinAt ℝ
      (fun r => K (B.pointMap w).1.2 w.1.1 (B.pointMap w).2.2 (-r))
      (Icc (-B.earlier) (-a)) w.2.1 :=
    hdt.comp w.2.1
      (hasDerivWithinAt_neg (s := Icc (-B.earlier) (-a)) (x := w.2.1)).differentiableWithinAt
      (fun r hr => by
        change a ≤ -r ∧ -r ≤ w.1.1
        exact ⟨by linarith [hr.2], by linarith [hr.1, hw.1.1.1]⟩)
  rw [B.earlier_cylinderOperator_eq_intrinsic g hK hw, sub_eq_iff_eq_add] at heq
  have hder := hrev.hasDerivWithinAt
  rw [heq] at hder
  have horig := hder.comp_of_eq (-w.2.1)
    (hasDerivWithinAt_neg (s := Icc a B.earlier) (x := -w.2.1))
    (fun r (hr : r ∈ Icc a B.earlier) => ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩)
    (by simp)
  have hfinal := horig.mono_of_mem_nhdsWithin (B.earlier_timeWindow_mem_nhdsWithin hw himage)
  simpa only [Function.comp_def, neg_neg, mul_neg_one, neg_add, earlierPotential,
    parabolicChartPotentialCoefficient, euclideanChartPoint, parabolicPoint_time,
    parabolicPoint_space, kernelUncurry, pointMap, sub_eq_add_neg, add_comm] using hfinal

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
