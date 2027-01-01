/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationEquations
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxGeometry
import RicciFlow.Analysis.Parabolic.LocalCylinder.FullJetOperator

/-! # Actual observation equations expressed in the retained full joint jets -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff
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

/-- The later actual cylinder operator is the corresponding directional
expression in the full joint within-jets on the original derivative domain. -/
theorem later_cylinderOperator_eq_fullJets (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    {f : ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ}
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain)
    (hf : ContDiffWithinAt ℝ ∞ f B.derivativeDomain w) :
    cylinderOperator B.later b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.laterPrincipal g) (B.laterDrift g) (fun t x => f ((t, x), w.2)) w.1.1 w.1.2 =
    fullJetOperator B.derivativeDomain f w ((1, 0), 0)
      (fun i => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i), 0))
      (B.laterPrincipal g w.1.1 w.1.2) ((0, B.laterDrift g w.1.1 w.1.2), 0) := by
  let φ := (ContinuousLinearMap.id ℝ
    (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ _ w.2)
  exact cylinderOperator_affine_eq_full_jets_at B.uniqueDiffOn_derivativeDomain φ
    B.later_lt_b ((isOpen_extChartAt_target (I := I) B.laterChart).preimage
      (toEuclidean (E := E)).symm.continuous) (fun z hz => ⟨hz, hw.2⟩)
    _ _ _ hw.1.1 hw.1.2 hf

/-- The earlier reversed cylinder operator uses the same full joint jets,
restricted to the other time and spatial directions. -/
theorem earlier_cylinderOperator_eq_fullJets (B : KernelObservationBox I M a b)
    (g : ℝ → SmoothRiemannianMetric I M)
    {f : ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ}
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hw : w ∈ B.derivativeDomain)
    (hf : ContDiffWithinAt ℝ ∞ f B.derivativeDomain w) :
    cylinderOperator (-B.earlier) (-a) (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (B.earlierPrincipal g) (B.earlierDrift g) (fun t x => f (w.1, (t, x))) w.2.1 w.2.2 =
    fullJetOperator B.derivativeDomain f w (0, (1, 0))
      (fun i => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
      (B.earlierPrincipal g w.2.1 w.2.2) (0, (0, B.earlierDrift g w.2.1 w.2.2)) := by
  let φ := (ContinuousAffineMap.const ℝ _ w.1).prod
    (ContinuousLinearMap.id ℝ
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toContinuousAffineMap
  exact cylinderOperator_affine_eq_full_jets_at B.uniqueDiffOn_derivativeDomain φ
    (neg_lt_neg B.a_lt_earlier) ((isOpen_extChartAt_target (I := I) B.earlierChart).preimage
      (toEuclidean (E := E)).symm.continuous) (fun z hz => ⟨hw.1, hz⟩)
    _ _ _ hw.2.1 hw.2.2 hf

/-- Both actual equations hold eventually as full-jet identities for the same
retained sequence. These are the jets selected by the common compactness theorem. -/
theorem eventual_fullJet_equations (B : KernelObservationBox I M a b)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hsm : ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (kernelUncurry (A i).pullbackKernel ∘ B.pointMap) B.derivativeDomain) :
    let f i := kernelUncurry (A i).pullbackKernel ∘ B.pointMap
    ∀ᶠ i in atTop, ∀ w ∈ B.derivativeDomain,
      fullJetOperator B.derivativeDomain (f i) w ((1, 0), 0)
        (fun i => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i), 0))
        (B.laterPrincipal g w.1.1 w.1.2) ((0, B.laterDrift g w.1.1 w.1.2), 0) = 0 ∧
      fullJetOperator B.derivativeDomain (f i) w (0, (1, 0))
        (fun i => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
        (B.earlierPrincipal g w.2.1 w.2.2) (0, (0, B.earlierDrift g w.2.1 w.2.2)) =
          B.earlierPotential g w.2.1 w.2.2 * f i w := by
  dsimp only
  filter_upwards [B.eventual_cylinder_equations L A hcover, hsm] with i he hs
  intro w hw
  rw [← B.later_cylinderOperator_eq_fullJets g hw (hs w hw),
    ← B.earlier_cylinderOperator_eq_fullJets g hw (hs w hw)]
  exact he w hw

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
