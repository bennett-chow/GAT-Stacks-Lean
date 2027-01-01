/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! Continuity of the genuine metric connection on a fixed smooth section,
including a one-sided initial-time boundary. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Joint smoothness of actual metric coefficients gives time continuity of
its Levi-Civita derivative of every fixed smooth section. The time set may be closed. -/
theorem metricFamily_LeviCivita_section_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2,(g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M))) (hJ : UniqueDiffOn ℝ J)
    (σ : Cₛ^∞⟮I; E, TangentSpace I⟯) (x : M) (v : TangentSpace I x) :
    ContinuousOn (fun t => (LeviCivita (g t)) σ x v) J := by
  classical
  have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
  have htarget := chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
  have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun t => chartChristoffel (g t) x i j k (extChartAt I x x)) J :=
    (chartChristoffelOnE_continuousOn_of_contMDiffOn g hg hJ x i j k).comp
      (f := fun t : ℝ => (t,extChartAt I x x))
      ((continuous_id : Continuous (fun t : ℝ => t)).prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht,htarget⟩)
  have hcor : ContinuousOn (fun t => christoffelCorrection (g t) x x
      (chartESectionRepr (I := I) x σ x) v) J := by
    simp_rw [christoffelCorrection_apply]
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro k _
    exact (continuousOn_const.mul (hΓ i j k)).smul continuousOn_const
  let D := fderiv ℝ (chartESectionRepr (I := I) x σ ∘ (extChartAt I x).symm)
    (extChartAt I x x) (trivToE (I := I) x x v)
  have ht : ContinuousOn (fun t => trivFromE (I := I) x x
      (D + christoffelCorrection (g t) x x (chartESectionRepr (I := I) x σ x) v)) J :=
    (trivFromE (I := I) x x).continuous.comp_continuousOn
      (continuousOn_const.add hcor)
  apply ht.congr
  intro t _
  dsimp only [D]
  rw [LeviCivita_chart_apply (g t) x hx σ.mdifferentiableAt v,
    chartLeviCivita_apply (g t) x σ hx v]

/-- The actual native Ricci flow supplies the metric smoothness at the initial
endpoint; no completeness at any later time is used. -/
theorem nativeWorldline_LeviCivita_section_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) (σ : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (x : M) (v : TangentSpace I x) :
    ContinuousOn (fun t => (LeviCivita (g t)) σ x v) (Icc a b) :=
  metricFamily_LeviCivita_section_continuousOn g
    ((hg.locallySmooth a (hsub (left_mem_Icc.mpr hab.le))
      b (hsub (right_mem_Icc.mpr hab.le)) hab.le).contMDiffOn)
    (uniqueDiffOn_Icc hab) σ x v

end RicciFlow.VolumeDichotomy
