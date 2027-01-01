/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityUnitCoordinate

/-! # Native integrability of the unit-normalized Gram defect -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {μ : ℝ → Measure M}

/-- Both native integrability clauses survive the exact unit normalization.
No joint coordinate regularity or coordinate moment is introduced. -/
theorem SingleHeatCoordinateTest.unit_defect_integrability
    (hY : SingleHeatCoordinateTest hn μ ε r Y) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t / q) x
    let ν := fun t => μ (t / q)
    let J := Icc (-ε⁻¹) (-ε)
    (∀ t ∈ J, Integrable (fun x => |normGradSqFun (G t) (v t) x - 1|) (ν t)) ∧
      IntegrableOn (fun t => ∫ x, |normGradSqFun (G t) (v t) x - 1| ∂ν t) J := by
  intro q G v ν J
  let J' := Icc (-ε⁻¹ * r ^ 2) (-ε * r ^ 2)
  let F := fun s => ∫ x,
    |normGradSqFun (scalarCanonicalMetric hn s) (Y s) x - 1| ∂μ s
  let F' := fun t => ∫ x, |normGradSqFun (G t) (v t) x - 1| ∂ν t
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have htime {t : ℝ} (ht : t ∈ J) : t / q ∈ J' := by
    rw [show t / q = t * r ^ 2 by dsimp only [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)⟩
  have he (t : ℝ) (ht : t ∈ J) : F' t = F (t / q) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z : ℝ => |z - 1|)
      (((hY.unit_tests).1 t ht).2 x).2
  constructor
  · intro t ht
    apply (hY.defect_integrable _ (htime ht)).congr
    exact Eventually.of_forall fun x => congrArg (fun z : ℝ => |z - 1|)
      ((((hY.unit_tests).1 t ht).2 x).2.symm)
  · have hi : Integrable (J'.indicator F) :=
      (integrable_indicator_iff measurableSet_Icc).mpr hY.defect_time_integrable
    have hiq := hi.comp_div hq.ne'
    exact hiq.integrableOn.congr_fun (fun t ht =>
      (indicator_of_mem (htime ht) F).trans (he t ht).symm) measurableSet_Icc

end RicciFlow.VolumeDichotomy
