/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CurvatureJets

/-! # Radial derivative of the pulled-back level Ricci tensor

The two differentiated angular slots include the derivative of the factor of the
radius in the differential of the sphere parametrization.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem covComponent_Ricci_eval (v : Fin 2 → E₄) (x : E₄) :
    C.covComponent (metricRicci g) 0 v x = C.chartRicci (v 0) (v 1) x := by
  let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  have heq : (fun j => π (v j)) = vec2 (I := I₄) (π (v 0)) (π (v 1)) := by
    funext j; fin_cases j <;> rfl
  change metricRicciAt g (C.chart x) (fun j => π (v j)) = _
  rw [heq, metricRicciAt_apply_eq_ricciTensor]
  rfl

/-- Ordinary differentiation of the chart Ricci coefficients. -/
theorem fderiv_chartRicci_apply (v w u : E₄) {x : E₄} (hx : x ∈ C.chart.source) :
    let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
    fderiv ℝ (C.chartRicci v w) x u =
      metricNabla0S g (metricRicci g) (C.chart x)
        (Fin.cons (π u) (vec2 (I := I₄) (π v) (π w))) +
      (C.chartRicci (coordinateConnection C.gram u v x) w x +
        C.chartRicci v (coordinateConnection C.gram u w x) x) := by
  let S : Fin 2 → E₄ := vec2 (I := I₄) (x := (0 : E₄)) v w
  have heq : C.covComponent (metricRicci g) 0 S = C.chartRicci v w :=
    funext fun y => C.covComponent_Ricci_eval S y
  rw [← heq, C.fderiv_covComponent C.ricci_hasTensorGerms 0 S u hx, Fin.sum_univ_two,
    C.covComponent_Ricci_eval, C.covComponent_Ricci_eval]
  congr 1
  · let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
    change metricNabla0S g (metricRicci g) (C.chart x)
      (fun i => π (Fin.cons (α := fun _ => E₄) u S i)) = _
    apply congrArg (metricNabla0S g (metricRicci g) (C.chart x))
    funext i; fin_cases i <;> rfl

/-- The logarithmic-radius variation of the angular Ricci tensor in normal gauge. -/
theorem hasDerivAt_angularRicciForm {s : ℝ} (hs : C.start < s) {θ : E₄}
    (hθ : ‖θ‖ = 1) (v w : E₄) :
    let x := s • θ
    let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
    let v' := angularPart θ v
    let w' := angularPart θ w
    let H := fun z => coordinateConnection C.gram x z x + z
    HasDerivAt (fun t => C.angularRicciForm t θ v w) (s * (
      metricNabla0S g (metricRicci g) (C.chart x)
        (Fin.cons (π x) (vec2 (I := I₄) (π v') (π w'))) +
      C.chartRicci (H v') w' x + C.chartRicci v' (H w') x)) s := by
  dsimp only
  let x := s • θ
  let V := angularPart θ v
  let W := angularPart θ w
  let F := C.chartRicci V W
  have hx : x ∈ C.chart.source := C.ray_mem hs hθ
  have ht : HasDerivAt (fun t : ℝ => t • θ) θ s := by simpa using (hasDerivAt_id s).smul_const θ
  have hd := ((C.chartRicci_smoothAt V W hx).differentiableAt (by simp)).hasFDerivAt
  have hh := (hasDerivAt_pow 2 s).mul (hd.comp_hasDerivAt s ht)
  apply hh.congr_deriv
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
  let π : E₄ →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  let Rc := ricciTensor g (C.chart x)
  let D := metricNabla0S g (metricRicci g) (C.chart x)
    (Fin.cons (π x) (vec2 (I := I₄) (π V) (π W)))
  let G := coordinateConnection C.gram x
  have hmul : fderiv ℝ F x x = s * fderiv ℝ F x θ := by simp [x, map_smul]
  have hD := C.fderiv_chartRicci_apply V W x hx
  change fderiv ℝ F x x = D + (Rc (π (G V x)) (π W) + Rc (π V) (π (G W x))) at hD
  change 2*s*(Rc (π V) (π W)) + s^2*fderiv ℝ F x θ =
    s*(D+Rc (π (G V x+V)) (π W)+Rc (π V) (π (G W x+W)))
  rw [hmul] at hD
  rw [π.map_add (G V x) V, π.map_add (G W x) W, Rc.map_add, add_apply,
    (Rc (π V)).map_add]
  linear_combination s*hD

end BryantBlueprint.NormalEndChart
