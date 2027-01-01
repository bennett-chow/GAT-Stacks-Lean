/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarGenerator
import RicciFlow.Analysis.Normed.Group.ActionContinuity
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity
import RicciFlow.Geometry.Operator.GeneratorContinuity

/-!
# The canonical generator along a finite spatially regular curve

Continuous actual Cm+2 observations give continuous actual Cm observations
of the canonical time-dependent generator on the same closed time interval.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter ChartedSpace
open scoped ContDiff Topology Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


/-- The actual two-derivative-loss generator preserves continuity in the
corresponding finite observation spaces, including both time endpoints. -/
theorem continuousOn_scalarGenerator_chart_family
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (Icc a b ×ˢ univ))
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M) (m : ℕ)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (u t))
    (hc : ContinuousOn (finiteChartJetFamily K (m + 2) (Icc a b) u hu) (Icc a b)) :
    ∃ hA : ∀ t ∈ Icc a b,
      ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g t) (Q t) (u t)),
      ContinuousOn (finiteChartJetFamily K m (Icc a b)
        (fun t => laplacianSubPotential (g t) (Q t) (u t)) hA) (Icc a b) := by
  let P := Icc a b
  have hf (t : P) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (u t.val) := hu t.val t.property
  have hobs : Continuous (fun t : P => finiteChartJetObservation K (m + 2) (u t.val) (hf t)) := by
    have h := hc.comp_continuous (f := fun t : P => t.val)
      continuous_subtype_val (fun t : P => t.property)
    exact h.congr (fun t => finiteChartJetFamily_eq K (m + 2) (Icc a b) u hu t.property (hf t))
  obtain ⟨hA, hcA⟩ := continuousOn_scalarGenerator_observation g Q isCompact_Icc (convex_Icc a b)
    hg hQ K m (univ : Set P) (fun t => u t.val) hf hobs.continuousOn
  let hAt (t : ℝ) (ht : t ∈ Icc a b) := hA ⟨t, ht⟩ t ht
  refine ⟨hAt, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := hcA.comp_continuous (f := fun t : P => (t.val, t))
    (continuous_subtype_val.prodMk continuous_id) (fun t => ⟨t.property, mem_univ t⟩)
  apply hh.congr
  intro t
  change finiteChartJetFamily K m (Icc a b)
      (fun r => laplacianSubPotential (g r) (Q r) (u t.val)) (hA t) t.val =
    finiteChartJetFamily K m (Icc a b)
      (fun r => laplacianSubPotential (g r) (Q r) (u r)) hAt t.val
  exact (finiteChartJetFamily_eq K m (Icc a b)
    (fun r => laplacianSubPotential (g r) (Q r) (u t.val)) (hA t) t.property
    (hAt t.val t.property)).trans
    (finiteChartJetFamily_eq K m (Icc a b)
      (fun r => laplacianSubPotential (g r) (Q r) (u r)) hAt t.property (hAt t.val t.property)).symm

end RicciFlow.Geometry.Operator
