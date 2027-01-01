/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.ExteriorVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Coordinates

/-! # Exterior coordinates of the metric on an orbifold

Compose a smooth Euclidean chart with the regular exterior. The ADM tensor components
and the Riemannian volume density are computed from precisely this composed chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace BryantOrbifold.SmoothExterior

variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
  {f : SmoothFunction A} {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
  [IsManifold model ∞ N] (E : SmoothExterior g f N)
  (χ : PartialDiffeomorph model model V N ∞)

/-- The topological end chart in the underlying orbifold space. -/
def composite : OpenPartialHomeomorph V X := χ.toOpenPartialHomeomorph.trans E.project

@[simp] theorem source_composite : (E.composite χ).source = χ.source := by
  rw [composite, OpenPartialHomeomorph.trans_source, E.full_source, preimage_univ, inter_univ]
  rfl

theorem mem_composite_target {x : X} :
    x ∈ (E.composite χ).target ↔ x ∈ E.project.target ∧ E.project.symm x ∈ χ.target := Iff.rfl

/-- Promote the composite to the actual Euclidean end of the orbifold. -/
def euclideanEnd (r : ℝ) (hr : 0 < r) (hχ : χ.source = {y | r < ‖y‖})
    (hcore : IsCompact (E.composite χ).targetᶜ) : EuclideanEnd A where
  chart := E.composite χ
  radius := r
  radius_pos := hr
  source_eq := (E.source_composite χ).trans hχ
  compact_core := hcore
  regular x hx := E.regular x ((E.mem_composite_target χ).mp hx).1
  smooth_coordinates p z hz := by
    obtain ⟨hp, hy⟩ := (E.mem_composite_target χ).mp hz
    exact (E.coordinates p z hp).comp model V (χ.symm.isLocalDiffeomorphAt model model ∞ hy)

/-- Cartesian double expansion of the two smooth metric slots. -/
theorem chartForm_axes (h : SmoothRiemannianMetric model N) (y v w : V) :
    chartForm h χ y v w = ∑ i, ∑ j,
      chartForm h χ y (coordinateAxis i) (coordinateAxis j) *
        Inner.inner ℝ (coordinateAxis i) v * Inner.inner ℝ (coordinateAxis j) w := by
  calc
    _ = ∑ i, ∑ j, v i * w j * chartForm h χ y (coordinateAxis i) (coordinateAxis j) :=
      bilinear_coordinate_sum (pullbackMetricCoefficients h χ y) v w
    _ = _ := by
      simp only [coordinateAxis, EuclideanSpace.inner_single_left, map_one, one_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The coordinate density of the orbifold tensor agrees with the smooth exterior
density, including the Haar-basis normalization. -/
theorem coordDensity_eq (h : SmoothRiemannianMetric model N) (y : V) :
    EuclideanEnd.coordDensity (fun i j z => chartForm h χ z (coordinateAxis i) (coordinateAxis j))
      y = paramDensity h χ y := by
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  exact (chartForm_axes χ h y ((chartModelBasis V) i) ((chartModelBasis V) j)).symm

/-- The smooth coordinate tensor really pulls back the orbifold metric under the
composite exterior parametrization in both slots. -/
theorem end_components (r : ℝ) (hr : 0 < r) (hχ : χ.source = {y | r < ‖y‖})
    (hcore : IsCompact (E.composite χ).targetᶜ) :
    (E.euclideanEnd χ r hr hχ hcore).Components g
      (fun i j y => chartForm E.metric χ y (coordinateAxis i) (coordinateAxis j)) := by
  intro p z hz v w
  let F := E.project.symm ∘ (A.chart p).project
  let H : (A.chart p).Domain → V := χ.symm ∘ F
  obtain ⟨hp, hy⟩ := (E.mem_composite_target χ).mp hz
  have hF := E.coordinates p z hp
  have hH := hF.comp model V (χ.symm.isLocalDiffeomorphAt model model ∞ hy)
  have hn : χ ∘ H =ᶠ[𝓝 z] F := by
    filter_upwards [hF.contMDiffAt.continuousAt.preimage_mem_nhds
      (χ.open_target.mem_nhds hy)] with u hu
    exact χ.right_inv hu
  have he := hn.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z (χ.mdifferentiableAt (by simp) (χ.map_target hy))
    (hH.mdifferentiableAt (by simp))] at he
  have hvec (a : TangentSpace model z) :
      mfderiv model model χ (H z) (mfderiv model model H z a) = mfderiv model model F z a :=
    DFunLike.congr_fun he a
  change _ = ∑ i, ∑ j, chartForm E.metric χ (H z) _ _ *
    Inner.inner ℝ (coordinateAxis i) (mfderiv model model H z v) *
    Inner.inner ℝ (coordinateAxis j) (mfderiv model model H z w)
  refine Eq.trans ?_ (chartForm_axes χ E.metric (H z) (mfderiv model model H z v)
    (mfderiv model model H z w))
  change (g.lift p).inner z v w = E.metric.inner (χ (H z))
    (mfderiv model model χ (H z) (mfderiv model model H z v))
    (mfderiv model model χ (H z) (mfderiv model model H z w))
  rw [hvec, hvec]
  have hbase : χ (H z) = F z := χ.right_inv hy
  rw [hbase]
  exact E.inner p z hp v w

end BryantOrbifold.SmoothExterior
