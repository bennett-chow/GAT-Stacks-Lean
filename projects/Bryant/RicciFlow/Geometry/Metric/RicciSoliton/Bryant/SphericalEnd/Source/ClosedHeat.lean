/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ClosedFlow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TestConvergence

/-! # Identifying the transition measures of the closed source

If a family of probability rows solves the forward heat equation on nonnegative smooth
tests, minimality of the presented flow gives domination of its integrals. On a compact
manifold the complementary test converts domination into equality. Smooth approximation
then identifies the actual two probability rows.
-/

open Set MeasureTheory Bamler Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology

noncomputable section
namespace BryantBlueprint
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J} {X : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A transition probability pulled back to physical coordinates on the source slice. -/
def transitionProbabilityIn (e : SliceCoordinates X F) (s t : J) (hst : s ≤ t)
    (x : X) : ProbabilityMeasure X :=
  (F.kernelProbability s t hst (e t x)).map (e s).symm.toMeasurableEquiv

theorem integral_transitionProbabilityIn (e : SliceCoordinates X F)
    (s t : J) (hst : s ≤ t) (x : X) {φ : X → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y ∂(transitionProbabilityIn e s t hst x : Measure X) =
      kernelEvolutionIn e s φ t x := by
  change ∫ y, φ y ∂((F.kernelProbability s t hst (e t x)).toMeasure.map (e s).symm) = _
  rw [integral_map (e s).symm.continuous.measurable.aemeasurable
    hφ.stronglyMeasurable.aestronglyMeasurable]
  unfold kernelEvolutionIn
  rw [dite_eq_left (show (t : ℝ) ∈ J ∧ (s : ℝ) ≤ t from ⟨t.property, hst⟩)]
  rfl

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- A normalized candidate kernel solving the smooth forward heat Cauchy problem on
nonnegative tests is the actual transition row of the source in Definition 1.1. -/
theorem ClosedFlowSource.transitionProbabilityIn_eq_of_solves (S : ClosedFlowSource)
    (s t : Ico 0 S.endTime) (hst : s < t)
    (ν : ℝ → S.Space → ProbabilityMeasure S.Space)
    (hν : ∀ φ : S.Space → ℝ, ContMDiff I₄ 𝓘(ℝ) ∞ φ → (∀ x, 0 ≤ φ x) →
      HeatSolutionOn (fun ψ => ContMDiff I₄ 𝓘(ℝ) ∞ ψ)
        (fun r ψ y => laplacian (LeviCivita (S.solution.base.metric r))
          (S.solution.base.metric r) ψ y) s t φ
        (fun r x => ∫ y, φ y ∂(ν r x : Measure S.Space)))
    (x : S.Space) : transitionProbabilityIn S.coords s t hst.le x = ν t x := by
  let μ := transitionProbabilityIn S.coords s t hst.le x
  let : MetrizableSpace S.Space := (S.coords t).isEmbedding.metrizableSpace
  have hle (φ : S.Space → ℝ) (hφ : ContMDiff I₄ 𝓘(ℝ) ∞ φ) (hp : ∀ y, 0 ≤ φ y) :
      ∫ y, φ y ∂(μ : Measure S.Space) ≤ ∫ y, φ y ∂(ν t x : Measure S.Space) := by
    rw [show (μ : Measure S.Space) = transitionProbabilityIn S.coords s t hst.le x from rfl,
      integral_transitionProbabilityIn _ _ _ _ _ hφ.continuous]
    exact S.presentation.minimal s t hst
      (fun _ hr => ⟨s.property.1.trans hr.1, hr.2.trans_lt t.property.2⟩)
      φ hφ (HasCompactSupport.of_compactSpace φ) hp _ (hν φ hφ hp)
      (fun _ _ _ => integral_nonneg hp) t (right_mem_Icc.mpr hst.le) x
  have hint (φ : S.Space → ℝ) (hφ : ContMDiff I₄ 𝓘(ℝ) ∞ φ) (hp : ∀ y, 0 ≤ φ y) :
      ∫ y, φ y ∂(μ : Measure S.Space) = ∫ y, φ y ∂(ν t x : Measure S.Space) := by
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hφ.continuous.continuousOn
    have hcomp := hle (fun y => C - φ y) (contMDiff_const.sub hφ)
      (fun y => sub_nonneg.mpr (hC ⟨y, mem_univ _, rfl⟩))
    have hi (ρ : ProbabilityMeasure S.Space) : Integrable φ (ρ : Measure S.Space) :=
      hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
    rw [integral_sub (integrable_const C) (hi μ),
      integral_sub (integrable_const C) (hi (ν t x))] at hcomp
    simp at hcomp
    exact le_antisymm (hle φ hφ hp) (by linarith)
  have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 (ν t x)) := by
    apply SphericalEnd.tendsto_probabilityMeasure_of_contMDiff_tests I₄
    intro φ hφ _ hp
    rw [← hint φ hφ hp]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end BryantBlueprint
