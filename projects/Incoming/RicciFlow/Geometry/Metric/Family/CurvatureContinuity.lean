/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# Actual curvature continuity for smooth metric families

These adapters derive joint scalar and Ricci-pair continuity from the actual
joint metric regularity and the pinned chart-curvature identities.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
omit [I.Boundaryless] [T2Space M] in
private theorem joint_metric (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (univ : Set M)) :=
  fun _ hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt

/-- Actual scalar curvature is jointly continuous on the regular set of a smooth metric family. -/
theorem metricScalar_continuousOn (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2)
      (D.regular ×ˢ (univ : Set M)) :=
  DifferentialGeometry.PDE.RicciFlow.scalarCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn (chartGramMatrix_joint_contMDiffOn g D.regular
      (joint_metric hg))

/-- The actual Ricci pairing of fixed smooth fields is jointly continuous. -/
theorem ricciPair_continuousOn (hg : MetricFamilySmoothOn D g)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (fun p : ℝ × M => ricciTensor (g p.1) p.2 (U p.2) (W p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  have hric := DifferentialGeometry.PDE.RicciFlow.ricciCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn (chartGramMatrix_joint_contMDiffOn g D.regular
      (joint_metric hg))
  rw [continuousOn_iff_continuous_domRestrict]
  let P := D.regular ×ˢ (univ : Set M)
  have ht : Continuous (fun p : P => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : P => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hv : ∀ i : Fin 2, Continuous (fun p : P =>
      (⟨p.1.2, (![U, W] i) p.1.2⟩ : TangentBundle I M)) := by
    intro i
    exact (![U, W] i).contMDiff.continuous.comp hx
  have he := hric.eval_continuous ht (fun p : P => p.2.1) hx hv
  apply he.congr
  intro p
  have hvv : (fun i : Fin 2 => (![U, W] i) p.1.2) =
      vec2 (U p.1.2) (W p.1.2) := by
    funext i
    fin_cases i <;> rfl
  rw [hvv]
  exact metricRicciAt_apply_eq_ricciTensor (g p.1.1) p.1.2 (U p.1.2) (W p.1.2)
end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
end
