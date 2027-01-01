/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedChartSoliton
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedVelocity

/-! # Physical tensor identities in a genuine level chart -/

open Set Filter Manifold Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart
local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private def levelParam {q : S} (d : CenteredLevelChart q) (s : Ioi C.start) (x : E₃) : M :=
  C.levelSphereMap s (d.chart x)

omit [T3Space M] in
private theorem levelParam_deriv {q : S} (d : CenteredLevelChart q) (s : Ioi C.start)
    (x v : E₃) : mfderiv I₃ I₄ (C.levelParam d s) x v =
      mfderiv I₃ I₄ (C.levelSphereMap s) (d.chart x) (mfderiv I₃ I₃ d.chart x v) := by
  let k := fun z : E₃ => (d.chart z : S)
  have hk : ContMDiff I₃ I₃ ∞ k := contMDiff_subtype_val.comp d.chart.contMDiff
  change mfderiv I₃ I₄ (C.levelSphereMap s ∘ k) x v = _
  rw [mfderiv_comp x ((C.levelSphereMap_smooth s.prop).mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp))]
  have hdk : mfderiv I₃ I₃ k x v = mfderiv I₃ I₃ d.chart x v := by
    change mfderiv I₃ I₃ (Subtype.val ∘ d.chart) x v = _
    rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (d.chart.contMDiff.mdifferentiableAt (by simp))]
    exact mfderiv_subtype_val_apply d.domain (d.chart x) (mfderiv I₃ I₃ d.chart x v)
  exact congrArg (mfderiv I₃ I₄ (C.levelSphereMap s) (d.chart x)) hdk

omit [T3Space M] in
private theorem marked_metric_apply {q : S} (d : CenteredLevelChart q) (s : Ioi C.start)
    (x v w : E₃) : (d.pullMetric (C.normalizedLevelMetric s)).inner x v w =
    (4 * (s : ℝ))⁻¹ * g.inner (C.levelParam d s x)
      (mfderiv I₃ I₄ (C.levelParam d s) x v) (mfderiv I₃ I₄ (C.levelParam d s) x w) := by
  rw [C.levelParam_deriv, C.levelParam_deriv]
  erw [CenteredLevelChart.pullMetric, DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
    ((C.normalizedLevelMetric s).restrictOpen d.domain) d.chart x v w]
  exact C.normalizedLevelMetric_pullback_inner s.prop _ _ _

private theorem marked_ricci_apply {q : S} (d : CenteredLevelChart q) (s : Ioi C.start)
    (x v w : E₃) : (d.pullTensor (C.tangentialRicci s)) x (vec2 (I := I₃) v w) =
    ricciTensor g (C.levelParam d s x)
      (mfderiv I₃ I₄ (C.levelParam d s) x v) (mfderiv I₃ I₄ (C.levelParam d s) x w) := by
  rw [C.levelParam_deriv, C.levelParam_deriv, CenteredLevelChart.pullTensor,
    pullbackTensor02FieldCross_apply, restrictOpenTensor02Field_apply]
  have hvec : (fun i => mfderiv I₃ I₃ d.chart x ((vec2 (I := I₃) v w) i)) =
      vec2 (I := I₃) (mfderiv I₃ I₃ d.chart x v) (mfderiv I₃ I₃ d.chart x w) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact pullbackRicciField_apply _ _ _ _ _ _

/-- The normalized Gram matrix, the true tangential Ricci, and the physical
scalar are read from the spatial chart metric along the same graph; the
factors of the spatial homothety occur only in the metric and scalar. -/
theorem level_forms_from_spatial_graph {q : S} (d : CenteredLevelChart q) (s : Ioi C.start)
    (c : ℝ) (hc : 0 < c) (φ : V → M) (hφ : IsLocalDiffeomorph J I₄ ∞ φ)
    (j : E₃ → V) (hj : ContDiff ℝ ∞ j)
    (hf : ∀ x, C.levelSphereMap s (d.chart x) = φ (j x)) (x v w : E₃) :
    let G := spatialChartMetric g c hc φ hφ
    let D := fderiv ℝ j x
    (d.pullMetric (C.normalizedLevelMetric s)).inner x v w =
      (4 * (s : ℝ) * c ^ 2)⁻¹ * pullbackForm (coordinateInner G (j x), D) v w ∧
    (d.pullTensor (C.tangentialRicci s)) x (vec2 (I := I₃) v w) =
      pullbackForm (coordinateRicci G (j x), D) v w ∧
    C.centeredLevelScalar d s x = c^2 * metricScalarAt G (j x) := by
  let G := spatialChartMetric g c hc φ hφ
  let H := scaleMetric (c^2) (sq_pos_of_pos hc) g
  have hmap : C.levelParam d s = φ ∘ j := funext hf
  have hder (u : E₃) : mfderiv I₃ I₄ (C.levelParam d s) x u =
      mfderiv J I₄ φ (j x) (fderiv ℝ j x u) := by
    rw [hmap, mfderiv_comp x (hφ.contMDiff.mdifferentiableAt (by simp))
      (hj.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [C.marked_metric_apply, hder, hder]
    change (4 * (s : ℝ))⁻¹ * g.inner (C.levelParam d s x) _ _ =
      (4 * (s : ℝ) * c ^ 2)⁻¹ * G.inner (j x) (fderiv ℝ j x v) (fderiv ℝ j x w)
    erw [hmap, localPullMetric_inner H φ hφ (j x), scaleMetric_inner (c^2) (sq_pos_of_pos hc) g]
    dsimp only [Function.comp_apply]
    field_simp [hc.ne', (C.start_pos.trans s.prop).ne']
  · rw [C.marked_ricci_apply, hder, hder]
    change _ = ricciTensor G (j x) (fderiv ℝ j x v) (fderiv ℝ j x w)
    rw [hmap]
    exact ((ricciTensor_localPull H φ hφ (j x) (fderiv ℝ j x v) (fderiv ℝ j x w)).trans
      (ricciTensor_scaleMetric (c^2) (sq_pos_of_pos hc) g (φ (j x)) _ _)).symm
  · change metricScalarAt g (C.levelParam d s x) = c^2 * metricScalarAt G (j x)
    have hr : metricScalarAt G (j x) = (c^2)⁻¹ * metricScalarAt g (φ (j x)) :=
      (metricScalarAt_localPull H φ hφ (j x)).trans
        (metricScalarAt_scaleMetric (c^2) (sq_pos_of_pos hc) g (φ (j x)))
    rw [hmap, hr]
    dsimp only [Function.comp_apply]
    field_simp [hc.ne']

end BryantBlueprint.NormalEndChart
