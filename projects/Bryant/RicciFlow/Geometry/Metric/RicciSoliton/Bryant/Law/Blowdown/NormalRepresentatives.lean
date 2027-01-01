/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalChartAxis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingTensorForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricGermRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarGramModel

/-! # Choice of actual finite-scale Euclidean representatives

Only the values on an open neighborhood of each tested point are used.
The arbitrary choice on scales outside the chart domain is discarded by
the filter in every convergence statement.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
local notation "EuTwo" => Tensor0SField (I := I₄) (M := Cart) ∞ 2

private def chooseNormalGerm (C : NormalEndChart g f) (r m t : ℝ) (A : Two) (y : Cart)
    (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r) :
    PullbackGerm (normalMovingChart C r t h.1) (scaleMetric r⁻¹ (inv_pos.mpr h.1) g) (m • A) {y} :=
  (nonempty_pullbackGerm _ _ _ isCompact_singleton (singleton_subset_iff.mpr
    ((normalMovingChart_source_iff C h.1).mpr h.2))).some

/-- A global smooth representative of the moving chart germ at a valid point, with
an arbitrary smooth metric and the zero tensor chosen outside the chart domain. -/
def normalEuclideanData (C : NormalEndChart g f) (r m t : ℝ) (A : Two) (y : Cart) :
    SmoothRiemannianMetric I₄ Cart × EuTwo := by
  classical
  exact if h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r then
    let P := chooseNormalGerm C r m t A y h
    (P.metric,P.tensor)
  else ((Geometry.nonempty_smoothRiemannianMetric (I := I₄) (M := Cart)).some,0)

theorem normalEuclideanData_eq (C : NormalEndChart g f) (r m t : ℝ) (A : Two) (y : Cart)
    (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r) :
    ∃ P : PullbackGerm (normalMovingChart C r t h.1) (scaleMetric r⁻¹ (inv_pos.mpr h.1) g)
        (m • A) {y}, normalEuclideanData C r m t A y = (P.metric,P.tensor) := by
  exact ⟨chooseNormalGerm C r m t A y h, by simp [normalEuclideanData,h]⟩

set_option backward.isDefEq.respectTransparency false in
theorem normalEuclideanData_germs (C : NormalEndChart g f) {r m t : ℝ} {A : Two} {y : Cart}
    (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r) :
    let d := normalEuclideanData C r m t A y
    (euclideanGram d.1 =ᶠ[𝓝 y] polarGramModel C r t) ∧
      ∀ v : Fin 2 → Cart, (fun z => d.2 z v) =ᶠ[𝓝 y] fun z =>
        normalMovingForm C r m t A z (v 0) (v 1) := by
  obtain ⟨P,hP⟩ := normalEuclideanData_eq C r m t A y h
  dsimp only
  rw [hP]
  have hy := P.covers (mem_singleton y)
  constructor
  · filter_upwards [P.region.isOpen.mem_nhds hy] with z hz
    ext v w
    exact (P.metric_eq z hz v w).trans (polarGramModel_pullback C h.1 (P.inside hz) v w)
  · intro v
    filter_upwards [P.region.isOpen.mem_nhds hy] with z hz
    rw [normalMovingForm_apply,P.normal_tensor C h.1 hz]
    exact congrArg (P.tensor z) (funext fun j => by fin_cases j <;> rfl)

set_option backward.isDefEq.respectTransparency false in
theorem normalEuclideanData_ricci (C : NormalEndChart g f) {r m t : ℝ} {A : Two} {y : Cart}
    (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r) (u v : Cart) :
    ricciTensor (normalEuclideanData C r m t A y).1 y u v =
      normalMovingForm C r 1 t (metricRicci g) y u v := by
  obtain ⟨P,hP⟩ := normalEuclideanData_eq C r m t A y h
  rw [hP, normalMovingForm_apply,normalMovingTensor,one_mul]
  have he := P.ricci_apply (P.covers (mem_singleton y)) u v
  rw [ricciTensor_scaleMetric] at he
  exact he.trans (metricRicciAt_apply_eq_ricciTensor g _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem normalEuclideanData_equation [SigmaCompactSpace M] (C : NormalEndChart g f)
    {r m t : ℝ} {A : Two} {y : Cart} (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r)
    (hs : gradientRicciSoliton g (-f) 0) (hA : SteadyStabilityEquation g (-f) A) (u v : Cart) :
    let d := normalEuclideanData C r m t A y
    HasDerivAt (fun s => normalMovingForm C r m s A y u v)
      (normalClockRhs d.1 d.2 r y y u v) t := by
  obtain ⟨P,hP⟩ := normalEuclideanData_eq C r m t A y h
  dsimp only
  rw [hP]
  simp only [normalMovingForm_apply]
  exact normalChart_lichnerowicz_equation C h.1 hs hA P ⟨y,P.covers (mem_singleton y)⟩ u v

set_option backward.isDefEq.respectTransparency false in
theorem normalEuclideanData_axis (C : NormalEndChart g f) {r m t : ℝ} {A : Two} {y : Cart}
    (h : 0 < r ∧ (t, y) ∈ normalSpacetimeDomain C r)
    (hA : SteadyStabilityEquation g (-f) A) (u v : Cart) :
    let d := normalEuclideanData C r m t A y
    covStep d.1 2 d.2 y (Fin.cons (-(1 - metricScalarAt d.1 y / r) • y) (vec2 (I := I₄) u v)) =
      (Real.sqrt r)⁻¹ * roughCurvatureValue d.1 d.2 y u v := by
  obtain ⟨P,hP⟩ := normalEuclideanData_eq C r m t A y h
  dsimp only
  rw [hP]
  exact normalChart_axial_derivative C h.1 hA P ⟨y,P.covers (mem_singleton y)⟩ u v

end BryantLaw
