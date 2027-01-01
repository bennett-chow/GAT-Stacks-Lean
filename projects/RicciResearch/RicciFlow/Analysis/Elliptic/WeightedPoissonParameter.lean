/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.ContinuousWeightForms
import RicciFlow.Analysis.Elliptic.WeightedPoissonForm
import RicciFlow.Analysis.Manifold.ContinuousMapFamily

/-! # Smooth parameter dependence of the normalized weak Poisson operator

All operators act on the same H1 space of a fixed reference metric. Smooth
positive densities may vary in an arbitrary normed parameter. The inverse is
constructed from the geometric forms; its smoothness is not an input.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Jointly smooth density coefficients give smooth dependence of the actual
normalized weak operator in the fixed-space operator norm. -/
theorem contDiffOn_weightedPoissonForm (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (ρ : V → C^∞⟮I, M; ℝ⟯)
    (hρ : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : V × M => ρ p.1 p.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => weightedPoissonForm g (ρ p)) U := by
  have hc := ContinuousMap.contDiffOn_of_joint_contMDiff hU
    (fun p => (ρ p : C(M, ℝ))) hρ
  have hd := (continuousWeightDirichletForm g).contDiff.comp_contDiffOn hc
  have hm := (continuousWeightMean g).contDiff.comp_contDiffOn hc
  have hprod := ((ContinuousLinearMap.smulRightL ℝ (H1Compl g)
    (StrongDual ℝ (H1Compl g))).contDiff.comp_contDiffOn hm).clm_apply hm
  apply (hd.add hprod).congr
  intro p _
  change weightedPoissonForm g (ρ p) = continuousWeightDirichletForm g (ρ p : C(M, ℝ)) +
    (continuousWeightMean g (ρ p : C(M, ℝ))).smulRight
      (continuousWeightMean g (ρ p : C(M, ℝ)))
  rw [continuousWeightDirichletForm_smooth, continuousWeightMean_smooth]
  rfl

variable [Nonempty M]

/-- Positive probability weights and Poincaré imply smooth dependence of the
actual inverse H1-dual operator, with no uniform Poincaré constant assumed. -/
theorem contDiffOn_weightedPoissonForm_inverse (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (ρ : V → C^∞⟮I, M; ℝ⟯)
    (hρ : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : V × M => ρ p.1 p.2) (U ×ˢ univ))
    (hpos : ∀ p ∈ U, ∀ x, 0 < ρ p x)
    (hmass : ∀ p ∈ U, (∫ x, ρ p x ∂riemannianVolumeMeasure I M g) = 1)
    (hP : ∀ p ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Compl g,
      weightedMean g (ρ p) u = 0 →
        weightedL2Form g (ρ p) u u ≤ C * weightedDirichletForm g (ρ p) u u) :
    ContDiffOn ℝ ∞ (fun p => ContinuousLinearMap.inverse (weightedPoissonForm g (ρ p))) U := by
  have hb := contDiffOn_weightedPoissonForm g hU ρ hρ
  intro p hp
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (ρ p).contMDiff.continuous.continuousOn
  obtain ⟨C, hC, hCP⟩ := hP p hp
  let e := weightedPoissonFormEquiv g (ρ p) (hmass p hp) (hpos p hp x)
    (fun y => hx (mem_univ y)) hC hCP
  have he : (e : H1Compl g →L[ℝ] StrongDual ℝ (H1Compl g)) = weightedPoissonForm g (ρ p) := by
    ext u v
    exact weightedPoissonFormEquiv_apply g (ρ p) (hmass p hp) (hpos p hp x)
      (fun y => hx (mem_univ y)) hC hCP u v
  have hi := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at hi
  exact hi.comp_contDiffWithinAt p (hb p hp)

end RicciFlow.Analysis
