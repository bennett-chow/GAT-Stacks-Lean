/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.SheetMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.OpenFieldExtension
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PuncturedExtension

/-! # Lifting regular-locus harmonic fields to unpunctured orbifold charts -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A) (f : SmoothFunction A)
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

/-- The regular sheet pullback extended by the zero value at any omitted center.
No smoothness of that particular value is required. -/
def Atlas.rawChartField (p : X) (W : RV) (z : (A.chart p).Domain) : TangentSpace model z := by
  classical
  exact if hz : z ∈ A.regularSheet p then pullTangent (A.sheetMap p) (A.sheetMap_local p) W ⟨z, hz⟩
    else 0

omit [T3Space X] [SecondCountableTopology X] in
theorem Atlas.rawChartField_sheet (p : X) (W : RV) (z : A.regularSheet p) :
    A.rawChartField p W z.val = pullTangent (A.sheetMap p) (A.sheetMap_local p) W z := by
  exact dite_eq_left z.property

/-- At a regular chart lift, the raw field has an ambient smooth representative
satisfying the full chart-level homogeneous equation. -/
theorem Atlas.rawChartField_harmonic_germ (W : RV)
    (hW : ∀ y, weightedVectorLaplacian g.regularMetric (-f.regularPotential) W y = 0)
    (p : X) (z : A.regularSheet p) :
    ∃ S : Cₛ^∞⟮model; V, (TangentSpace model : (A.chart p).Domain → Type _)⟯,
      (∀ᶠ w in 𝓝 z.val, A.rawChartField p W w = S w) ∧
        weightedVectorLaplacian (g.lift p) (-(f.lift p)) S z.val = 0 := by
  let R := A.regularSheet p
  let i : R → (A.chart p).Domain := Subtype.val
  let hi := isLocalDiffeomorph_subtype_val (I := model) R
  let P := pullTangent (A.sheetMap p) (A.sheetMap_local p) W
  obtain ⟨S, hS⟩ := exists_tangent_image_representative i hi P (A.rawChartField p W) (fun y =>
    (A.rawChartField_sheet p W y).trans (mfderiv_subtype_val_apply R y (P y)).symm) z
  refine ⟨S, hS, ?_⟩
  let m := (g.lift p).restrictOpen R
  let b : C^∞⟮model, R; ℝ⟯ := ⟨f.regularPotential ∘ A.sheetMap p,
    f.regularPotential.contMDiff.comp (A.sheetMap_local p).contMDiff⟩
  let T := pullTangent i hi S
  have hn (y : R) : T y = S (i y) :=
    (mfderiv_subtype_val_apply R y (T y)).symm.trans (mfderiv_pullTangent i hi S y)
  have he : ∀ᶠ y in 𝓝 z, T y = P y := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hS] with y hy
    exact (hn y).trans (hy.symm.trans (A.rawChartField_sheet p W y))
  have hm (y : R) (u v : V) : m.inner y u v =
      (g.lift p).inner (i y) (mfderiv model model i y u) (mfderiv model model i y v) := by
    rw [show mfderiv model model i y u = u from mfderiv_subtype_val_apply R y u,
      show mfderiv model model i y v = v from mfderiv_subtype_val_apply R y v]
    rfl
  have H := local_isometry_weightedVector m (g.lift p) i hi hm (-b) (-(f.lift p))
    (fun _ => rfl) T S (mfderiv_pullTangent i hi S) z
  have h := g.weightedVector_sheet f p W z
  change mfderiv model model (A.sheetMap p) z (weightedVectorLaplacian m (-b) P z) =
    weightedVectorLaplacian g.regularMetric (-f.regularPotential) W (A.sheetMap p z) at h
  have hzero := h.trans (hW _)
  have hz := ((A.sheetMap_local p z).mfderivToContinuousLinearEquiv (by simp)).injective
  have hP : weightedVectorLaplacian m (-b) P z = 0 := hz (hzero.trans (map_zero _).symm)
  rw [weightedVectorLaplacian_congr_locally (g := m) (-b) T P he, hP, map_zero] at H
  exact H.symm

/-- At any regular lift, the metric length of the raw field is exactly the
length of the original field at its image. -/
theorem RiemannianMetric.rawChartField_length (W : RV) (p : X) (z : A.regularSheet p) :
    (g.lift p).inner z.val (A.rawChartField p W z.val) (A.rawChartField p W z.val) =
      g.regularMetric.inner (A.sheetMap p z) (W (A.sheetMap p z)) (W (A.sheetMap p z)) := by
  let v := A.rawChartField p W z.val
  have hv : mfderiv model model (A.sheetMap p) z v = W (A.sheetMap p z) :=
    (congrArg (mfderiv model model (A.sheetMap p) z) (A.rawChartField_sheet p W z)).trans
      (mfderiv_pullTangent _ _ _ _)
  exact (g.regularMetric_sheet p z v v).trans (congrArg₂ (fun a b : V =>
    g.regularMetric.inner (A.sheetMap p z) a b) hv hv)

/-- The entire centered orbifold ball has a smooth harmonic lift. A bound on
the regular field is required only near the chart center. -/
theorem SolitonEquations.exists_chart_harmonic_lift (hs : SolitonEquations g f) (W : RV)
    (hW : ∀ y, weightedVectorLaplacian g.regularMetric (-f.regularPotential) W y = 0)
    (p : X) {K : ℝ} (hb : ∀ᶠ z in 𝓝 (A.chart p).origin,
      √((g.lift p).inner z (A.rawChartField p W z) (A.rawChartField p W z)) ≤ K) :
    ∃ S : Cₛ^∞⟮model; V, (TangentSpace model : (A.chart p).Domain → Type _)⟯,
      (∀ z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) S z = 0) ∧
      ∀ z ≠ (A.chart p).origin, S z = A.rawChartField p W z := by
  apply (A.chart p).removable_punctured_drift (g.lift p) (f.lift p) (hs p)
    (A.rawChartField p W) 0 (.of_forall fun _ => rfl) hb
  intro z hz
  have hr := A.regular_off_center p z (fun h => hz (Subtype.ext h))
  exact A.rawChartField_harmonic_germ g f W hW p ⟨z, hr⟩

end BryantOrbifold
