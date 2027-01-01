/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentSplitStatic

/-! # The independent codimension-two regularity input

This is the dimension-four unit specialization of Bamler III v2 §16,
`Prop_eps_reg_codim_2` (RF-30-arxiv-2.tex:5862). It is deliberately separate
from h17, whose frozen interface supplies only static one-splitting.
No staticity or selfsimilarity occurs in this input.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Precise remaining geometric input from codimension-two regularity.
The entire splitting window through the pole is contained in the Ricci-flow
domain. The threshold is chosen before the actual flow, kernel and pole. -/
def ClosedPastThreeSplitUnitRegularity (E N : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] : Prop :=
  ∀ [CompactSpace N] [ConnectedSpace N], Module.finrank ℝ E = 4 → ∀ A : ℝ, 0 ≤ A →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0:ℝ) η₀, ∀ {D : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
      D.carrier.OrdConnected → interior D.carrier ⊆ D.regular →
      ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
        Icc (splittingStart T η 1) T ⊆ D.carrier →
        a ≤ splittingStart T η 1 → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
        IsStronglySplit S.base.metric K T η 1 p 3 →
        ENNReal.ofReal (η/2) ≤ curvatureRadius S p T

/-- A unit geometric interface used only to combine the two independent
inputs and normalize their physical application. -/
def ClosedPastUnitTwoBranchRadius (E N : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] (A η : ℝ) : Prop :=
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
    D.carrier.OrdConnected → interior D.carrier ⊆ D.regular →
    ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
      Icc (splittingStart T η 1) T ⊆ D.carrier →
        a ≤ splittingStart T η 1 → IsEvolvingHeatKernel S.base.metric a T K →
      -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
      (IsStronglySplit S.base.metric K T η 1 p 3 ∨
        (IsStronglySplit S.base.metric K T η 1 p 1 ∧ IsAlmostStatic S K T η 1 p)) →
      ENNReal.ofReal (η/2) ≤ curvatureRadius S p T

/-- Choose one common threshold, before any flow, for the two geometric alternatives. -/
theorem closedPast_exists_unit_twoBranch_radius
    {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N]
    (h17 : BamlerUnitSplitStaticStatement E N) (h3 : ClosedPastThreeSplitUnitRegularity E N)
    (hdim : Module.finrank ℝ E = 4) {A : ℝ} (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0:ℝ) η₀, ClosedPastUnitTwoBranchRadius E N A η := by
  obtain ⟨η₁,hη₁,H₁⟩ := closedPast_unit_splitStatic_radius h17 hdim hA
  obtain ⟨η₃,hη₃,H₃⟩ := h3 hdim A hA
  refine ⟨min η₁ η₃,lt_min hη₁ hη₃,?_⟩
  intro η hη D S hS hD hreg K a T p hwindow ha hK hN halt
  rcases halt with H | ⟨H,Hstatic⟩
  · exact H₃ η ⟨hη.1,hη.2.trans (min_le_right _ _)⟩ S hS hD hreg K a T p hwindow ha hK hN H
  · exact H₁ η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩ S hS hD hreg K a T p ha hK hN H Hstatic

end RicciFlow.VolumeDichotomy
