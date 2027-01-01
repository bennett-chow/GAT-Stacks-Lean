/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatTarget
import OriginalDiscHeatLevelsSources

/-! # Local holomorphic energy on the original moving metric -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Holomorphic functions on any open of the actual flow have a
jointly smooth physical energy and subcaloric log one plus energy. -/
def nativeDiscFlatEvolutionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a b : ℝ, a < b → Ioo a b ⊆ D.regular →
    (∀ t ∈ Ioo a b, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      (V : TopologicalSpace.Opens M) (f : V → F),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
      let g := fun t => (S.family.metric t).restrictOpen V
      let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
      let h := euclideanMetric (E := F)
      let e := fun t => CurvedMapEnergy.energy (g t) h f
      let u := fun t y => Real.log (1 + e t y)
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => e p.1 p.2) (Ioo a b ×ˢ univ) ∧
      ∀ t ∈ Ioo a b, ∀ y : V, deriv (fun r => u r y) t -
        laplacian (LeviCivita (g t)) (g t) (u t) y ≤ 0

open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

/-- Restrict the solution itself. Its metric variation cancels the
source Ricci contraction in the holomorphic map evolution. -/
theorem native_disc_flat_evolution {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscFlatEvolutionContract S := by
  intro hS a b hab hr hk F _ _ _ V f hf g hreal h e u
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
  let G := solutionOnRestrictOpen S V
  have hG : IsSolutionOn G := isSolutionOn_restrictOpen S hS V
  have hg (t) (ht : t ∈ Ioo a b) : CanonicalKahlerPotential.IsKahler (g t) :=
    kahler_open _ (hk t ht) V
  obtain ⟨hh, hc⟩ := native_disc_flat_target (F := F)
  constructor
  · apply SchwarzPotential.energy_joint_contMDiffOn g h f hf hh _ isOpen_Ioo
    intro z i j
    exact hG.smoothMetric.chartGramMatrix_contDiffOn (G := G.family) hr z i j
  have hm : CurvedMapEnergy.MetricEvolution g (Ioo a b) := by
    intro t ht x v w
    change HasDerivAt (fun s => (G.family.metric s).inner x v w)
      (-2 * ricciTensor (G.family.metric t) x v w) t
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt G hG ⟨t, hr ht⟩ x v w
  let JM := fun t (ht : t ∈ Ioo a b) =>
    CanonicalKahler.parallelComplexStructure (g t) (hg t ht).1 (hg t ht).2
  let JN := CanonicalKahler.parallelComplexStructure h hh.1 hh.2
  have he := CurvedMapEnergy.evolutionContract a b hab g h f JM JN hm
    (fun t ht => SchwarzPotential.isHolomorphicFor_canonical (g t) h (hg t ht) hh f hf)
  intro t ht y
  have hle := ((he.2.2.2.2 0 hc t ht y).2).trans (sub_le_self _
    (div_nonneg (CurvedMapEnergy.jetEnergy_nonneg (g t) h f y) (sq_nonneg _)))
  simpa only [mul_zero, zero_mul] using hle

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_flat_evolution))

end DifferentialGeometry.PDE.RicciFlow
end
