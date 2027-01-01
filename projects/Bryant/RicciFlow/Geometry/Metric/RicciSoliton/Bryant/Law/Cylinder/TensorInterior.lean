/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PotentialCutoff

/-! # Interior derivative bounds for covariant tensors on potential bands

The scalar Bernstein argument applies to the squared norm of an arbitrary
smooth covariant tensor and its first covariant derivative. The hypotheses on
their drift - rough Laplacians are pointwise and use the intrinsic fiber metric. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- The norm of the first covariant derivative, on the middle half of a band.
At width `r ≫ 1`, choosing `δ = r⁻¹` and `K = O(r⁻¹)` gives `A = O(r⁻¹)`. -/
theorem tensor_derivative_on_middle_band (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    {k : ℕ} (T : Field k) (m : ℝ) {r : ℝ} (hr : 0 < r) (ha : C.start < m - r)
    {K E F U δ : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hF : 0 ≤ F) (hδ : 0 < δ)
    (hu : ∀ x, m - r ≤ f x → f x ≤ m + r → tensorSquare g T x ≤ U)
    (h₀ : ∀ x, m - r < f x → f x < m + r →
      -E ≤ 2 * inner0S g x k (weightedRoughLaplacian0S g (-f) T x) (T x))
    (h₁ : ∀ x, m - r < f x → f x < m + r →
      let D := covStep g k T
      0 - (K * tensorSquare g D x + F) ≤
        2 * inner0S g x (k + 1) (weightedRoughLaplacian0S g (-f) D x) (D x)) :
    let A := (K + (4 / r + 4 / r ^ 2) + 2 * (16 / r ^ 2) + δ) / 2
    ∀ x, m - r / 2 ≤ f x → f x ≤ m + r / 2 →
      tensorSquare g (covStep g k T) x ≤ 2 * (A * U + (F + A * E) / δ) := by
  let D := covStep g k T
  have he (x : M) (hxl : m - r < f x) (hxr : f x < m + r) :
      2 * tensorSquare g D x - E ≤ weightedLaplacian g (-f) (tensorSquare g T) x ∧
      2 * tensorSquare g (covStep g (k + 1) D) x - K * tensorSquare g D x - F ≤
        weightedLaplacian g (-f) (tensorSquare g D) x := by
    have hT := weightedLaplacian_normSq0S g (-f) T x
    have hD := weightedLaplacian_normSq0S g (-f) D x
    change weightedLaplacian g (-f) (tensorSquare g T) x =
      2 * inner0S g x k (weightedRoughLaplacian0S g (-f) T x) (T x) +
        2 * tensorSquare g D x at hT
    change weightedLaplacian g (-f) (tensorSquare g D) x =
      2 * inner0S g x (k + 1) (weightedRoughLaplacian0S g (-f) D x) (D x) +
        2 * tensorSquare g (covStep g (k + 1) D) x at hD
    exact ⟨by linarith only [h₀ x hxl hxr, hT], by linarith only [h₁ x hxl hxr, hD]⟩
  have h := bernstein_on_band C (b := m + r) ha (tensorSquare g T) (tensorSquare g D)
    (potentialBandCutoff f m r) (tensorSquare g (covStep g (k + 1) D)) hK
    (show 0 ≤ 4 / r + 4 / r ^ 2 by positivity) (show 0 ≤ 16 / r ^ 2 by positivity) hE hF hδ
    (fun x hl hr' => ⟨normSq0S_nonneg .., hu x hl hr'⟩)
    (fun x => normSq0S_nonneg g x (k + 1) (D x))
    (fun x => normSq0S_nonneg g x (k + 1 + 1) (covStep g (k + 1) D x))
    (fun x => potentialBandCutoff_range m hr x) (fun x => potentialBandCutoff_boundary m hr x)
    he (fun x _ _ => by
      have h := grad_tensorSquare_sq_le g D x
      change _ ≤ 4 * tensorSquare g D x * normSq0S g x (k + 1 + 1) (covStep g (k + 1) D x)
      linarith only [h])
    (fun x hxl hxr => potentialBandCutoff_derivatives hs m hr x hxl.le hxr.le)
  intro A x hl hr'
  have hlo := potentialBandCutoff_interior m hr x hl hr'
  have hv : 0 ≤ tensorSquare g D x := normSq0S_nonneg ..
  have hb := h x (by linarith) (by linarith)
  change potentialBandCutoff f m r x * tensorSquare g D x ≤ A * U + (F + A * E) / δ at hb
  change tensorSquare g D x ≤ _
  linarith only [hb, mul_le_mul_of_nonneg_right hlo hv]

end BryantLaw
