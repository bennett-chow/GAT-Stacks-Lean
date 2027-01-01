/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationFullJets
import RicciFlow.Analysis.Heat.Evolving.KernelObservationLocalInverse

/-! # Both actual full-jet equations for the same observation-box limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

/-- At a relative image neighborhood, the equations in closed-box jets are
the actual two coordinate cylinder equations on the original derivative domain. -/
theorem cylinder_equations_of_box_jets (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    {v : ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ}
    (hv : ContDiffOn ℝ ∞ v B.observationSet)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.observationSet)
    (himage : B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] B.pointMap w)
    (hl : fullJetOperator B.observationSet v w ((1, 0), 0)
      (fun i => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i), 0))
      (B.laterPrincipal g w.1.1 w.1.2) ((0, B.laterDrift g w.1.1 w.1.2), 0) = 0)
    (he : fullJetOperator B.observationSet v w (0, (1, 0))
      (fun i => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
      (B.earlierPrincipal g w.2.1 w.2.2) (0, (0, B.earlierDrift g w.2.1 w.2.2)) =
        B.earlierPotential g w.2.1 w.2.2 * v w) :
    cylinderOperator B.later b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.laterPrincipal g) (B.laterDrift g) (fun t x => v ((t, x), w.2)) w.1.1 w.1.2 = 0 ∧
    cylinderOperator (-B.earlier) (-a) (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.earlierPrincipal g) (B.earlierDrift g) (fun t x => v (w.1, (t, x))) w.2.1 w.2.2 =
        B.earlierPotential g w.2.1 w.2.2 * v w := by
  have hd := B.observationSet_subset_derivativeDomain hw
  have hs := B.contDiffWithinAt_of_image_neighborhood hv hw himage
  have hj (k : ℕ) := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := v)
    (B.observationSet_eventuallyEq_derivativeDomain hd himage) k
  simp only [fullJetOperator, hj] at hl he
  rw [B.later_cylinderOperator_eq_fullJets g hd hs,
    B.earlier_cylinderOperator_eq_fullJets g hd hs]
  exact ⟨hl, he⟩

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
