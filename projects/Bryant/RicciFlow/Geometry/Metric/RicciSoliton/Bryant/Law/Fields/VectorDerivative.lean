/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ForcedDerivative

/-! # Covariant derivative of the genuine vector correction on the end -/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

omit [T3Space M] in
/-- Lowering a tangent index is an isometry for the tensor Hilbert--Schmidt norm. -/
theorem tensorSquare_metricDual (U : Vec) (x : M) :
    tensorSquare g (metricDualOneForm g U) x = g.inner x (U x) (U x) := by
  let b := smoothOrthoFrameBasis g x
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x
  change normSq0S g x 1 _ = _
  rw [normSq0S_identity_eq_sum_sq g x 1 b (metricInverseInBasis_of_orthonormal g b hb),
    g_inner_eq_orthonormal_parseval_sum g x (U x) (U x) b hb]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) _)
  intro σ
  let i := (Equiv.funUnique (Fin 1) _) σ
  have he : (fun a => b (σ a)) = (fun _ : Fin 1 => b i) := funext fun a =>
    congrArg (fun j => b (σ j)) (Subsingleton.elim a default)
  change (metricDualOneForm g U x (fun a => b (σ a)))^2 =
    g.inner x (U x) (b i) * g.inner x (b i) (U x)
  rw [he, metricDualOneForm_apply, g.symm x (b i) (U x), pow_two]

/-- The pointwise drift equation identifies the entire smooth covector source. -/
theorem weightedRoughField_metricDual_of_eq (p : C^∞⟮I₄, M; ℝ⟯) {S Q : Vec}
    (h : ∀ x, weightedVectorLaplacian g p S x = Q x) :
    weightedRoughField g p (metricDualOneForm g S) = metricDualOneForm g Q := by
  ext x σ
  let v := σ 0
  have he : σ = (fun _ : Fin 1 => v) := funext fun i => congrArg σ (Subsingleton.elim i 0)
  rw [he, weightedRoughField_apply, weightedRoughLaplacian_metricDualOneForm,
    metricDualOneForm_apply, h]

/-- Uniform boundedness of the correction and its source, together with bounded
curvature and source derivative on the end, gives a uniform first derivative
there. Only fixed-width potential bands enter this consequence. -/
theorem NormalEndChart.vector_correction_derivative_bounded (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (S Q : Vec)
    (heq : ∀ x, weightedVectorLaplacian g (-f) S x = Q x)
    {t U B D R : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hv : ∀ x, t ≤ f x → √(g.inner x (S x) (S x)) ≤ U)
    (hq : ∀ x, t ≤ f x → √(g.inner x (Q x) (Q x)) ≤ B)
    (hd : ∀ x, t ≤ f x → √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D)
    (hr : ∀ x, t ≤ f x → √(tensorSquare g (metricRm04 g) x) ≤ R) :
    ∃ K ≥ 0, ∀ x, max C.start t + 2 ≤ f x →
      tensorSquare g (metricNabla0S g (metricDualOneForm g S)) x ≤ K := by
  let c : ℝ := √(Fintype.card (Fin (1+1) → Fin 4) : ℝ) * (8*(1:ℝ))
  let A := ((2*c*R+1) + (4/1 + 4/1^2) + 2*(16/1^2) + 1)/2
  let K := 2*(A*U^2 + (D^2/1 + A*(2*B*U))/1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨K, by dsimp [K]; positivity, fun x hx => ?_⟩
  have hhigh : t ≤ f x - 1 := by linarith [le_max_right C.start t]
  have hlow : C.start < f x - 1 := by linarith [le_max_left C.start t]
  have H := forced_tensor_derivative_on_band C hs (metricDualOneForm g S) (metricDualOneForm g Q)
    (weightedRoughField_metricDual_of_eq (-f) heq) (f x) (r := 1) (by norm_num) hlow
    hU hB hR (δ := 1) zero_lt_one
    (fun y hl _ => by rw [tensorSquare_metricDual]; exact hv y (hhigh.trans hl))
    (fun y hl _ => by rw [tensorSquare_metricDual]; exact hq y (hhigh.trans hl.le))
    (fun y hl _ => hd y (hhigh.trans hl.le)) (fun y hl _ => hr y (hhigh.trans hl.le))
    x (by linarith) (by linarith)
  simpa only [K, A, c, Nat.cast_one] using H

end BryantBlueprint
