/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorInterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CommutatorBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicReplacement

/-! # First covariant derivative bounds for an inhomogeneous drift equation

The rank-dependent steady commutator and the Bernstein estimate on a middle
band give this estimate directly from the value, forcing, derivative of the
forcing and curvature bounds on the larger band.
-/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Quantitative `C¹` estimate on a middle band for the forced rough equation.
Young's parameter `δ` may be chosen inversely proportional to the band width. -/
theorem forced_tensor_derivative_on_band (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    {k : ℕ} (T Q : Field k) (heq : weightedRoughField g (-f) T = Q) (m : ℝ) {r : ℝ}
    (hr : 0 < r) (ha : C.start < m - r) {U B D R δ : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hV : ∀ x, m - r ≤ f x → f x ≤ m + r → √(tensorSquare g T x) ≤ U)
    (hQ : ∀ x, m - r < f x → f x < m + r → √(tensorSquare g Q x) ≤ B)
    (hDer : ∀ x, m - r < f x → f x < m + r → √(tensorSquare g (metricNabla0S g Q) x) ≤ D)
    (hRm : ∀ x, m - r < f x → f x < m + r → √(tensorSquare g (metricRm04 g) x) ≤ R) :
    let c := √(Fintype.card (Fin (k+1) → Fin 4) : ℝ) * (8*k)
    let K := 2*c*R + δ
    let A := (K + (4/r + 4/r^2) + 2*(16/r^2) + δ)/2
    ∀ x, m-r/2 ≤ f x → f x ≤ m+r/2 →
      tensorSquare g (metricNabla0S g T) x ≤ 2*(A*U^2 + (D^2/δ + A*(2*B*U))/δ) := by
  let c := √(Fintype.card (Fin (k+1) → Fin 4) : ℝ) * (8*k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv (x) (hl : m-r ≤ f x) (hh : f x ≤ m+r) : tensorSquare g T x ≤ U^2 := by
    have H := (sq_le_sq₀ (Real.sqrt_nonneg _) hU).mpr (hV x hl hh)
    rwa [Real.sq_sqrt (show 0 ≤ tensorSquare g T x from normSq0S_nonneg ..)] at H
  have h₀ (x) (hl : m-r < f x) (hh : f x < m+r) :
      -(2*B*U) ≤ 2*inner0S g x k (weightedRoughLaplacian0S g (-f) T x) (T x) := by
    have he : weightedRoughLaplacian0S g (-f) T x = Q x := congrArg (fun S : Field k => S x) heq
    rw [he]
    have h1 := (abs_inner0S_le g x k (Q x) (T x)).trans (mul_le_mul (hQ x hl hh)
      (hV x hl.le hh.le) (Real.sqrt_nonneg _) hB)
    linarith only [(abs_le.mp h1).1]
  have h₁ (x) (hl : m-r < f x) (hh : f x < m+r) :
      let T' := covStep g k T
      0 - ((2*c*R+δ)*tensorSquare g T' x + D^2/δ) ≤
        2*inner0S g x (k+1) (weightedRoughLaplacian0S g (-f) T' x) (T' x) := by
    let T' := metricNabla0S g T
    let P := weightedRoughLaplacian0S g (-f) T' x
    let q := metricNabla0S g Q x
    let n := √(tensorSquare g T' x)
    have hn : 0 ≤ n := Real.sqrt_nonneg _
    have hn2 : n^2 = tensorSquare g T' x := Real.sq_sqrt (normSq0S_nonneg ..)
    have hcom := steady_weighted_commutator_bound hs.soliton T x
    rw [heq] at hcom
    have hG : √(normSq0S g x (k+1) (P - q)) ≤ c*R*n :=
      hcom.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRm x hl hh) hc) hn)
    have hE := (abs_inner0S_le g x (k+1) (P-q) (T' x)).trans
      (mul_le_mul_of_nonneg_right hG hn)
    have hF := (abs_inner0S_le g x (k+1) q (T' x)).trans
      (mul_le_mul_of_nonneg_right (hDer x hl hh) hn)
    rw [inner0S_sub_left] at hE
    change |_ - _| ≤ c*R*n*n at hE
    change |_| ≤ D*n at hF
    change 0 - ((2*c*R+δ)*tensorSquare g T' x + D^2/δ) ≤ 2*inner0S g x (k+1) P (T' x)
    have hyoung : 2*D*n ≤ δ*n^2 + D^2/δ := by
      apply (mul_le_mul_iff_of_pos_right hδ).mp
      rw [add_mul, div_mul_cancel₀ _ hδ.ne']
      nlinarith only [sq_nonneg (δ*n-D)]
    rw [← hn2]
    nlinarith only [(abs_le.mp hE).1, (abs_le.mp hF).1, hyoung]
  exact tensor_derivative_on_middle_band C hs T m hr ha
    (show 0 ≤ 2*c*R+δ by positivity) (show 0 ≤ 2*B*U by positivity)
    (show 0 ≤ D^2/δ by positivity) hδ hv h₀ h₁

end BryantBlueprint
