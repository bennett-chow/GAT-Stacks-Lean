/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalCurvatureSlots

/-! # Curvature with two normal slots

Differentiating the contracted soliton identity replaces the derivative of Ricci with
one radial tensor slot by the Hessian of scalar curvature and a quadratic Ricci term.
Codazzi controls the two-normal components at order `f^(-2)`.
-/

noncomputable section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
open NormalEndChart

/-- Differentiating `dR = -2 Ric(∇f,·)` as an equality of smooth covector fields. -/
theorem PositiveSolitonChart.hessianScalar_potential (hs : PositiveSolitonChart g f)
    (x : M) (v w : TangentSpace I₄ x) :
    let X := gradFun g f x
    let D := metricNabla0S g (metricRicci g) x
    iterCov g 0 (scalarCurvatureTensor g) 2 x (vec2 (I := I₄) v w) =
      -2 * (D (vec3 (I := I₄) v X w) + ricciTensor g x (ricEndoRaisedFib g x v) w) := by
  let X := gradG g f
  have hR : metricNabla0S g (scalarCurvatureTensor g) =
      (-2 : ℝ) • partialEval0SField (metricRicci g) X := by
    apply DFunLike.ext _ _ fun y => tensor0SSpace_ext (I := I₄) 1 y fun vs => ?_
    have hvs : vs = fun _ : Fin 1 => vs 0 := by funext i; fin_cases i; rfl
    have hslt : Fin.cons (X y) (fun _ : Fin 1 => vs 0) = vec2 (I := I₄) (X y) (vs 0) := by
      funext i; fin_cases i <;> rfl
    rw [hvs]
    change iterCov g 0 (scalarCurvatureTensor g) 1 y (fun _ => vs 0) =
      -2 * partialEval0SField (metricRicci g) X y (fun _ => vs 0)
    rw [scalarCurvatureTensor_covStep_apply,partialEval0SField_apply,tensor0S_curry_apply_cons,
      hslt,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
    exact BryantComparison.Local.scalar_differential hs y (vs 0)
  have hcov : (LeviCivita g) X x v = ricEndoRaisedFib g x v := by
    apply tangentFlatLinear_injective g x
    ext z
    change g.inner x ((LeviCivita g) X x v) z = g.inner x (ricEndoRaisedFib g x v) z
    rw [inner_ricEndoRaisedFib, ← metricNabla_metricDualOneForm]
    have hh := hs.metricNabla_potentialDual x v z
    have hvs : Fin.cons v (fun _ : Fin 1 => z) = vec2 (I := I₄) v z := by
      funext i; fin_cases i <;> rfl
    rwa [hvs] at hh
  have hprod := metricNabla_partialEval g (metricRicci g) X x v (fun _ : Fin 1 => w)
  have hslt (u : TangentSpace I₄ x) : Fin.cons u (fun _ : Fin 1 => w) = vec2 (I := I₄) u w := by
    funext i; fin_cases i <;> rfl
  have ht : metricTraceInput (I := I₄) v (X x) (fun _ : Fin 1 => w) = vec3 (I := I₄) v (X x) w := by
    funext i; fin_cases i <;> rfl
  rw [hslt,ht,hslt,hcov,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at hprod
  change metricNabla0S g (metricNabla0S g (scalarCurvatureTensor g)) x (vec2 (I := I₄) v w) = _
  rw [hR,metricNabla0S_smul]
  exact congrArg ((-2 : ℝ)*·) hprod

namespace NormalEndChart
variable (C : NormalEndChart g f)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- The double-normal curvature estimate before dividing by the normal speed. -/
theorem ScaledCurvatureEstimates.curvature_double_gradient (hc : C.ScaledCurvatureEstimates)
    (hs : PositiveSolitonChart g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v w : TangentSpace I₄ (C.chart x),
      g.inner (C.chart x) v v = 1 → g.inner (C.chart x) w w = 1 →
      let X := gradFun g f (C.chart x)
      ‖x‖ ^ 2 * |metricRm04StandardAt g (C.chart x) v X w X| ≤ K := by
  obtain ⟨B,hB,hRc⟩ := hc.ricci_decay C
  obtain ⟨H,hH,hH'⟩ := hc.scalar_covariant_decay C 2
  obtain ⟨L,hL,hL'⟩ := hc.gradRicci_radial_decay C hs.toSteadySolitonEquations
  refine ⟨L+√H/2+4*B,by positivity,?_⟩
  filter_upwards [hRc,hH',hL',tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hb hh hl hr
  intro v w hv hw
  let y := C.chart x
  let X := gradFun g f y
  let r := ‖x‖
  let D := metricNabla0S g (metricRicci g) y
  let N := normSq0S g y 2 (metricRicciAt g y)
  let S := iterCov g 0 (scalarCurvatureTensor g) 2 y
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g y finrank_euclideanSpace_fin
  have hu (i) : g.inner y (e i) (e i) = 1 := by rw [he]; simp
  have hn : 0 ≤ N := normSq0S_nonneg ..
  have hb' : r^2 * N ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < r^2)).mp hb
  have hS : r^2 * |S (vec2 (I := I₄) v w)| ≤ √H := by
    have ha := abs_apply_le_sqrt_normSq0S g y 2 e he S (vec2 (I := I₄) v w)
    have ha' : |S (vec2 (I := I₄) v w)| ≤ √(normSq0S g y 2 S) := by
      simpa [vec2,Fin.prod_univ_two,hv,hw,y] using ha
    apply (mul_le_mul_of_nonneg_left ha' (sq_nonneg r)).trans
    apply (Real.le_sqrt (by positivity) hH).mpr
    rw [mul_pow,Real.sq_sqrt (normSq0S_nonneg ..),← pow_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < r^(2*2))).mp hh
  have hQ : r^2 * |ricciTensor g y (ricEndoRaisedFib g y v) w| ≤ 4*B := by
    rw [ricEndoRaisedFib_eq_sum_orthonormal g y e he]
    let A := ricciTensor g y
    have heq : A (∑ j, A v (e j) • e j) w = ∑ j, A v (e j) * A (e j) w := by
      rw [map_sum]
      simp only [map_smul]
      rfl
    change r^2 * |A (∑ j, A v (e j) • e j) w| ≤ _
    rw [heq]
    have hrc (a b : TangentSpace I₄ y) (ha : g.inner y a a = 1) (hb : g.inner y b b = 1) :
        |A a b| ≤ √N := by
      dsimp only [A,N]
      rw [← metricRicciAt_apply_eq_ricciTensor]
      simpa [vec2,Fin.prod_univ_two,ha,hb] using
        abs_apply_le_sqrt_normSq0S g y 2 e he (metricRicciAt g y) (vec2 (I := I₄) a b)
    have hsum : |∑ j, A v (e j) * A (e j) w| ≤ 4*N := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin 4, N := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, ← Real.mul_self_sqrt hn]
          exact mul_le_mul (hrc v (e j) hv (hu j)) (hrc (e j) w (hu j) hw)
            (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by simp
    linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg r),hb']
  have hgrad := hs.hessianScalar_potential y v w
  have hcurv := hs.curvature_gradient y v X w
  let F := D (vec3 (I := I₄) X v w)
  let G := D (vec3 (I := I₄) v X w)
  let Q := ricciTensor g y (ricEndoRaisedFib g y v) w
  let P := S (vec2 (I := I₄) v w)
  have hF : r^2 * |F| ≤ L := by
    have hv' : Fin.cons X (vec2 (I := I₄) v w) = vec3 (I := I₄) X v w := by
      funext i; fin_cases i <;> rfl
    simpa only [F,← hv'] using hl v w hv hw
  change P = -2*(G+Q) at hgrad
  change metricRm04StandardAt g y v X w X = F-G at hcurv
  have hz : F-G = F+P/2+Q := by linarith only [hgrad]
  have ht : |F+P/2+Q| ≤ |F|+|P|/2+|Q| := by
    calc
      _ ≤ |F+P/2|+|Q| := abs_add_le ..
      _ ≤ (|F|+|P/2|)+|Q| := add_le_add_left (abs_add_le ..) _
      _ = _ := by rw [abs_div,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  change r^2 * |metricRm04StandardAt g y v X w X| ≤ _
  rw [hcurv,hz]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg r),hF,hS,hQ]

end NormalEndChart
end BryantBlueprint
