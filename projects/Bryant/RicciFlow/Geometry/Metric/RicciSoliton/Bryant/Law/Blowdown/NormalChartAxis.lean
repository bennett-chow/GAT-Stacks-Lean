/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalChartEquation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.AxialLimit

/-! # The axial stability identity in the explicit normal chart

The rescaled potential direction on the coordinate domain is
`−(1−scal/r)y`. On each finite-scale chart its derivative of the stable
tensor has a factor `1/√r` multiplying the rough heat and Riemann terms.
-/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "MTwo" => Tensor0SField (I := I₄) (M := M) (n := ∞) 2

set_option backward.isDefEq.respectTransparency false in
private theorem roughCurvatureValue_restrictOpen (G : SmoothRiemannianMetric I₄ (Euc 4))
    (A : Tensor0SField (I := I₄) (M := Euc 4) (n := ∞) 2) (O : Opens (Euc 4)) (x : O)
    (u v : Euc 4) : roughCurvatureValue (G.restrictOpen O) (restrictOpen0S 2 (V := O) A) x u v =
      roughCurvatureValue G A (x : Euc 4) u v := by
  let m := G.restrictOpen O
  let U := restrictOpen0S 2 (V := O) A
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis G (x : Euc 4)
  have hbr (i j) : m.inner x (b i) (b j) = if i = j then 1 else 0 := hb i j
  have hRm (a b c d : Euc 4) : metricRm04StandardAt m x a b c d =
      metricRm04StandardAt G (x : Euc 4) a b c d := by
    simpa only [mfderiv_subtype_val_apply] using metricRm04StandardAt_restrictOpen G O x a b c d
  rw [← roughCurvatureHeat_eq_value m U x b hbr, ← roughCurvatureHeat_eq_value G A (x : Euc 4) b hb]
  simp only [roughCurvatureHeat_eq, hRm, zero_drift_roughLaplacian,
    rough_tensor_trace_in_basis m b hbr, rough_tensor_trace_in_basis G b hb]
  simp only [m, U, Tensor.cov_step_restrict_open]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normalChart_axial_derivative (C : NormalEndChart g f) {r t m : ℝ} (hr : 0 < r)
    {B : MTwo} {K : Set (Euc 4)} (hB : SteadyStabilityEquation g (-f) B)
    (P : PullbackGerm (normalMovingChart C r t hr)
      (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) (y : P.region) (u v : Euc 4) :
    let z := (y : Euc 4)
    covStep P.metric 2 P.tensor z
      (Fin.cons (-(1 - metricScalarAt P.metric z / r) • z) (vec2 (I := I₄) u v)) =
      (Real.sqrt r)⁻¹ * roughCurvatureValue P.metric P.tensor z u v := by
  let G := P.metric.restrictOpen P.region
  let U := restrictOpen0S 2 (V := P.region) P.tensor
  let p := (-f : C^∞⟮I₄, M; ℝ⟯).comp ⟨P.regionMap, P.regionMap_localDiffeomorph.contMDiff⟩
  have hB' := steadyStability_scaled g (-f) B hB (inv_pos.mpr hr) m
  have hs := P.steadyStability (-f) hB'
  obtain ⟨e,he⟩ := Tensor0SBundle.exists_orthonormal_basis G y
  have h₀ : covStep G 2 U y (Fin.cons (gradFun G p y) (vec2 (I := I₄) u v)) =
      roughCurvatureValue G U y u v := by
    rw [← roughCurvatureHeat_eq_value G U y e he, roughCurvatureHeat_eq]
    exact SteadyStabilityEquation.generator_derivative hs y e he u v
  have hgrad : gradFun G p y =
      restrictOpenTangentSection P.region (canonicalNormalVector P.metric r) y :=
    P.normal_gradient C hr y
  rw [hgrad] at h₀
  dsimp only [G,U] at h₀
  rw [Tensor.cov_step_restrict_open, restrictOpenTangentSection_apply,
    roughCurvatureValue_restrictOpen] at h₀
  let z := (y : Euc 4)
  let a := 1 - metricScalarAt P.metric z / r
  let V := -a • z
  let D := covStep P.metric 2 P.tensor z
  let s := vec2 (I := I₄) (x := z) u v
  have hV : canonicalNormalVector P.metric r z = Real.sqrt r • V := by
    change (1 - r⁻¹ * metricScalarAt P.metric z) • (-Real.sqrt r • z) = Real.sqrt r • (-a • z)
    rw [show a = 1 - r⁻¹ * metricScalarAt P.metric z by simp [a,div_eq_inv_mul],
      smul_smul, smul_smul]
    congr 1
    ring
  change D (Fin.cons (canonicalNormalVector P.metric r z) s) = _ at h₀
  rw [hV, ← tensor0S_curry_apply_cons, map_smul] at h₀
  change Real.sqrt r * (tensor0SCurry 2 z D V s) = _ at h₀
  rw [tensor0S_curry_apply_cons] at h₀
  change D (Fin.cons V s) = (Real.sqrt r)⁻¹ * _
  rw [← h₀]
  field_simp [(Real.sqrt_pos.mpr hr).ne']

end BryantLaw
