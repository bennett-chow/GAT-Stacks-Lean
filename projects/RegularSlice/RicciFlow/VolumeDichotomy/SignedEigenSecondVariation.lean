/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopEigenRotation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The second variation of the upper horizontal curvature eigenvalue

Along a twice differentiable eigencurve, each transverse line contributes
twice its spectral gap times the squared first derivative of its coordinate.
-/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.VolumeDichotomy

private theorem second_product {a b : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (hb : ContDiffAt ℝ 2 b t) :
    iteratedDeriv 2 (fun s => a s * b s) t =
      iteratedDeriv 2 a t * b t + 2 * deriv a t * deriv b t + a t * iteratedDeriv 2 b t := by
  rw [iteratedDeriv_fun_mul (n := 2) ha hb]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, Nat.choose]
  ring

/-- The second derivative differs from the principal diagonal second derivative
by twice the weighted eigenline rotation. The two lower eigenvalues may agree. -/
theorem eigenvalue_second_derivative_at_principal_frame
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ} {w : ℝ → ℝ}
    {μ : Fin 3 → ℝ} {t : ℝ} (k : Fin 3)
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun s => A s i j) t)
    (hv : ∀ j, ContDiffAt ℝ 2 (fun s => v s j) t) (hw : ContDiffAt ℝ 2 w t)
    (hsym : ∀ s i j, A s i j = A s j i)
    (he : ∀ᶠ s in 𝓝 t, ∀ i, ∑ j, A s i j * v s j = w s * v s i)
    (hdiag : A t = Matrix.diagonal μ) (hv0 : v t = fun j => if j = k then 1 else 0)
    (hw0 : w t = μ k) :
    iteratedDeriv 2 w t = iteratedDeriv 2 (fun s => A s k k) t +
      2 * ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (deriv (fun s => v s j) t)^2 := by
  classical
  let D := fun i j => deriv (fun s => A s i j) t
  let p := fun j => deriv (fun s => v s j) t
  have dA i j : HasDerivAt (fun s => A s i j) (D i j) t :=
    ((hA i j).differentiableAt (by norm_num)).hasDerivAt
  have dv j : HasDerivAt (fun s => v s j) (p j) t :=
    ((hv j).differentiableAt (by norm_num)).hasDerivAt
  have dw := (hw.differentiableAt (by norm_num)).hasDerivAt
  have hfirst := eigenvalue_derivative_at_principal_frame k dA dv dw he hdiag hv0 hw0
  have hrot := eigenline_rotation_gap k dA dv dw he hdiag hv0 hw0
  have hentry j : D k j = D j k := by
    exact congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun s => hsym s k j)
  have hcross : ∑ j : Fin 3, 2 * D k j * p j =
      2 * ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (p j)^2 + 2 * D k k * p k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hentry j, ← hrot j (Finset.mem_erase.mp hj).1]
    ring
  have hg : (fun s => ∑ j, A s k j * v s j) =ᶠ[𝓝 t] (fun s => w s * v s k) :=
    he.mono fun _ hs => hs k
  have hsecond := hg.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_sum (n := 2) (fun j _ => (hA k j).mul (hv j)),
      second_product hw (hv k)] at hsecond
  simp_rw [second_product (hA k _) (hv _)] at hsecond
  have hcomponent : iteratedDeriv 2 (fun s => A s k k) t + (∑ j, 2 * D k j * p j) =
      iteratedDeriv 2 w t + 2 * deriv w t * p k := by
    simpa [D, p, Finset.sum_add_distrib, hv0, hdiag, hw0, Matrix.diagonal_apply,
      mul_ite, ite_mul] using hsecond
  rw [hcross, hfirst] at hcomponent
  change _ = _ + 2 * ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (p j)^2
  linarith only [hcomponent]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The curvature matrix is evaluated on the adapted frame along the curve.
Its entry regularity follows from smoothness of the curvature tensor. -/
theorem horizontal_eigenvalue_second_variation
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c t)
    (b : Fin 3 → TangentSpace I (c t)) (G : PotentialSynchronousFrameAt g f (c t) b)
    (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ) (μ : Fin 3 → ℝ) (k : Fin 3)
    (hv : ∀ j, ContDiffAt ℝ 2 (fun s => v s j) t) (hw : ContDiffAt ℝ 2 w t)
    (he : ∀ᶠ s in 𝓝 t, ∀ i, ∑ j, horizontalHodgeSectionalMatrix g G.horizontal (c s) i j *
      v s j = w s * v s i)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal (c t) = Matrix.diagonal μ)
    (hv0 : v t = fun j => if j = k then 1 else 0) (hw0 : w t = μ k) :
    iteratedDeriv 2 w t = iteratedDeriv 2
      (fun s => horizontalHodgeSectionalMatrix g G.horizontal (c s) k k) t +
      2 * ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (deriv (fun s => v s j) t)^2 := by
  apply eigenvalue_second_derivative_at_principal_frame k _ hv hw _ he hdiag hv0 hw0
  · intro i j
    have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
        G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1] (c t)
    exact contMDiffAt_iff_contDiffAt.mp ((h.of_le (by simp)).comp t hc)
  · intro s i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (c s)
      (fun a => G.horizontal a (c s))).apply j i

end RicciFlow.VolumeDichotomy
