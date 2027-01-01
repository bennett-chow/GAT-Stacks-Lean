/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.CurvatureContractions

/-! # The drift Laplacian of the derivative of a harmonic dual one-form

The two Ricci-endomorphism terms cancel by the steady soliton equation. The two
zeroth-order curvature terms cancel by the weighted contracted Bianchi identity.
The two surviving curvature actions on the derivative coincide.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

section Slots
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
variable {x : M} (a b c d f : TangentSpace I x)

private theorem consOne : Fin.cons a (fun _ : Fin 1 => b) = vec2 (I := I) a b := by
  funext i; fin_cases i <;> rfl
private theorem consTwo : Fin.cons a (vec2 (I := I) b c) = vec3 (I := I) a b c := by
  funext i; fin_cases i <;> rfl
private theorem consThree : Fin.cons a (vec3 (I := I) b c d) = vec4 (I := I) a b c d := by
  funext i; fin_cases i <;> rfl
private theorem consFour : Fin.cons a (vec4 (I := I) b c d f) = vec5 (I := I) a b c d f := by
  funext i; fin_cases i <;> rfl
private theorem prependOne : metricTraceInput (I := I) a b (fun _ : Fin 1 => c) =
    vec3 (I := I) a b c := by funext i; fin_cases i <;> rfl
private theorem prependTwo : metricTraceInput (I := I) a b (vec2 (I := I) c d) =
    vec4 (I := I) a b c d := by funext i; fin_cases i <;> rfl
private theorem updateFirst : Function.update (vec2 (I := I) a b) 0 c = vec2 (I := I) c b := by
  funext i; fin_cases i <;> rfl
private theorem updateLast : Function.update (vec2 (I := I) a b) 1 c = vec2 (I := I) a c := by
  funext i; fin_cases i <;> rfl

end Slots

/-- Ricci commutation for a two-tensor, displaying separately its two curvature actions. -/
theorem metricNabla2_comm_two (g : SmoothRiemannianMetric I M) (A : Field 2) (x : M)
    (a b c d : TangentSpace I x) :
    let C := metricNabla0S g (metricNabla0S g A) x
    C (vec4 (I := I) a b c d) - C (vec4 (I := I) b a c d) =
      -(A x (vec2 (I := I) (riemannOp (LeviCivita g) x a b c) d) +
        A x (vec2 (I := I) c (riemannOp (LeviCivita g) x a b d))) := by
  have hc := metricNabla2_comm_apply g A x a b (vec2 (I := I) c d)
  simp only [prependTwo, Fin.sum_univ_two, updateFirst, updateLast] at hc
  simpa only [show vec2 (I := I) c d 0 = c by rfl,
    show vec2 (I := I) c d 1 = d by rfl] using hc

variable [NeZero (Module.finrank ℝ E)]

/-- A vector drift-harmonic field has a genuinely drift-harmonic metric dual. -/
theorem weightedRoughLaplacian_metricDual_zero {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} {U : Vec} (hU : ∀ x, weightedVectorLaplacian g p U x = 0) (x : M) :
    weightedRoughLaplacian0S g p (metricDualOneForm g U) x = 0 := by
  apply tensor0SSpace_ext (I := I) 1 x
  intro vs
  have hvs : vs = (fun _ : Fin 1 => vs 0) := funext fun i => congrArg vs (Subsingleton.elim i 0)
  rw [hvs, weightedRoughLaplacian_metricDualOneForm, hU, map_zero]
  rfl

/-- The unsymmetrized derivative of the dual of a drift-harmonic vector satisfies the
intertwining identity. This is the local tensor calculation for Law's Theorem 3.2. -/
theorem weightedRoughLaplacian_nabla_dual_of_harmonic {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} (hs : gradientRicciSoliton g p 0) {U : Vec}
    (hU : ∀ x, weightedVectorLaplacian g p U x = 0)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (v z : TangentSpace I x) :
    let A := metricNabla0S g (metricDualOneForm g U)
    weightedRoughLaplacian0S g p A x (vec2 (I := I) v z) =
      -2 * ∑ i, ∑ j, metricRm04StandardAt g x v (e i) (e j) z *
        A x (vec2 (I := I) (e i) (e j)) := by
  classical
  let α := metricDualOneForm g U
  let A := metricNabla0S g α
  let B := metricNabla0S g A
  let C := metricNabla0S g B
  let T (a b : TangentSpace I x) := A x (vec2 (I := I) a b)
  let D (a b c : TangentSpace I x) := B x (vec3 (I := I) a b c)
  let J (a b c d : TangentSpace I x) := C x (vec4 (I := I) a b c d)
  let Q i := metricNabla0S g (metricRm04 g) x (vec5 (I := I) (e i) (e i) v z (U x))
  let K i := ∑ j, metricRm04StandardAt g x (e i) v z (e j) * T (e i) (e j)
  let V i := riemannOp (LeviCivita g) x (e i) v (e i)
  let G := gradFun g p x
  have hstep (i : Fin n) :
      J (e i) (e i) v z = J v (e i) (e i) z - Q i - K i - T (V i) z - K i := by
    have h₁ := metricNabla3_metricDual_comm_inner g U x (e i) (e i) v z
    simp only [consThree, consFour] at h₁
    rw [curvature_last_cov_vector_eq_sum g x e he] at h₁
    change J (e i) (e i) v z - J (e i) v (e i) z = -(Q i + K i) at h₁
    have h₂ := metricNabla2_comm_two g A x (e i) v (e i) z
    have hV : T (e i) (riemannOp (LeviCivita g) x (e i) v z) = K i := by
      rw [show T (e i) _ = _ from
        (twoTensorSecond_apply (A x) (e i) (riemannOp (LeviCivita g) x (e i) v z)).symm,
        riemannOp_eq_sum_orthonormal g x e he, map_sum]
      simp only [map_smul, smul_eq_mul, twoTensorSecond_apply, K, T]
    change J (e i) v (e i) z - J v (e i) (e i) z =
      -(T (V i) z + T (e i) (riemannOp (LeviCivita g) x (e i) v z)) at h₂
    rw [hV] at h₂
    linarith only [h₁, h₂]
  have hc := congrArg (fun a : Fin n → ℝ => ∑ i, a i) (funext hstep)
  simp only [Finset.sum_sub_distrib] at hc
  have hdiv : (∑ i, Q i) = metricRm04StandardAt g x G v z (U x) :=
    gradientRicciSoliton_weighted_divergence_Rm hs x e he v z (U x)
  have htr : (∑ i, T (V i) z) = -T (ricEndoRaisedFib g x v) z := by
    change (∑ i, A x (vec2 (I := I) (V i) z)) = _
    rw [show (∑ i, A x (vec2 (I := I) (V i) z)) = ∑ i, twoTensorFirst (A x) z (V i) from
      Finset.sum_congr rfl (fun i _ => (twoTensorFirst_apply _ _ _).symm)]
    rw [← map_sum, show (∑ i, V i) = _ from sum_riemannOp_eq_neg_ricEndo g x e he v, map_neg,
      twoTensorFirst_apply]
  have hderiv := derivative_trace_of_weightedRoughLaplacian_zero g p α
    (weightedRoughLaplacian_metricDual_zero hU) x e he v (fun _ : Fin 1 => z)
  simp only [prependOne, consThree, consOne, steady_cov_grad_eq_neg_ricEndo hs] at hderiv
  have hneg : T (-ricEndoRaisedFib g x v) z = -T (ricEndoRaisedFib g x v) z := by
    exact (twoTensorFirst_apply (A x) _ z).symm.trans
      ((twoTensorFirst (A x) z).map_neg _ |>.trans (congrArg Neg.neg (twoTensorFirst_apply _ _ _)))
  change (∑ i, J v (e i) (e i) z) = D v G z + T (-ricEndoRaisedFib g x v) z at hderiv
  have hcomm : D G v z - D v G z = -metricRm04StandardAt g x G v z (U x) :=
    metricNabla2_metricDual_comm g U x G v z
  change weightedRoughLaplacian0S g p A x (vec2 (I := I) v z) = _
  rw [weightedRoughLaplacian0S_frame g p A x e he]
  simp only [prependTwo, consTwo]
  have hK (i : Fin n) : (∑ j, metricRm04StandardAt g x v (e i) (e j) z * T (e i) (e j)) =
      K i := by
    unfold K
    apply Finset.sum_congr rfl
    intro j _
    rw [metricRm04_swap_both g x v (e i) (e j) z]
  change (∑ i, J (e i) (e i) v z) - D G v z =
    -2 * ∑ i, ∑ j, metricRm04StandardAt g x v (e i) (e j) z * T (e i) (e j)
  simp_rw [hK]
  rw [hdiv, htr, hderiv, hneg] at hc
  linarith only [hc, hcomm]

end BryantBlueprint
