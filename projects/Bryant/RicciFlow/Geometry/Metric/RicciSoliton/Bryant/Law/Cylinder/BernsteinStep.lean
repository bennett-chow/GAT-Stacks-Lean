/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetBochner
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.BernsteinScale

/-! # One scale-sharp interior gain for a stable section

On the middle half of a compact potential band this gives one additional
spatial derivative. All geometric bounds on the right use the original
soliton metric, including curvature derivatives and the width of the band. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Constant in one square-norm Bernstein step. -/
def interiorGainConstant (j : ℕ) (K D : ℝ) : ℝ :=
  let P₀ := stableJetConstant j 0 * K
  let P₁ := stableJetConstant (j + 1) 0 * K
  let a := bandCoefficient D P₁
  √(2 * (a + P₁ + 4 * a * P₀))

/-- Scale-sharp gain of one derivative from uniform control of all lower jets. -/
theorem stable_derivative_gain (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    {A : Field 2} (hA : SteadyStabilityEquation g (-f) A) (j : ℕ) (m : ℝ)
    {r w D K B : ℝ} (hr : 0 < r) (hend : C.start < m - r) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) (hwid : r⁻¹ ≤ D * w ^ 2)
    (hR : ∀ x, m - r ≤ f x → f x ≤ m + r → ScaleJetBound g (metricRm04 g) x (j + 1) 2 w K)
    (hT : ∀ x, m - r ≤ f x → f x ≤ m + r → ScaleJetBound g A x j 0 w B)
    (x : M) (hxl : m - r / 2 ≤ f x) (hxr : f x ≤ m + r / 2) :
    covariantJetSize g A (j + 1) x ≤ interiorGainConstant j K D * B * w ^ (j + 1) := by
  let T := iterCov g 2 A j
  let U := (B * w ^ j) ^ 2
  let q := w ^ 2
  let P₀ := stableJetConstant j 0 * K
  let P₁ := stableJetConstant (j + 1) 0 * K
  have hq : 0 < q := sq_pos_of_pos hw
  have hU : 0 ≤ U := sq_nonneg _
  have hP₀ : 0 ≤ P₀ := mul_nonneg (stableJetConstant_nonneg ..) hK
  have hP₁ : 0 ≤ P₁ := mul_nonneg (stableJetConstant_nonneg ..) hK
  have hbound (y : M) (hl : m - r ≤ f y) (hu : f y ≤ m + r) : tensorSquare g T y ≤ U := by
    have hb := hT y hl hu j le_rfl
    rw [Nat.zero_add] at hb
    have h := pow_le_pow_left₀ (covariantJetSize_nonneg g A j y) hb 2
    exact (Real.sq_sqrt (normSq0S_nonneg ..)).ge.trans h
  have h₀ (y : M) (hl : m - r < f y) (hu : f y < m + r) :
      -(4*P₀*q*U) ≤ 2*inner0S g y (2+j) (weightedRoughLaplacian0S g (-f) T y) (T y) := by
    have hc := stable_inner_top_jet hs.soliton hA j y hw hK hB
      ((hR y hl.le hu.le).mono (by omega))
      (fun i hi => by simpa only [Nat.zero_add] using hT y hl.le hu.le i hi.le)
    simp only [zero_sub] at hc
    change -(P₀ * q * (3 * tensorSquare g T y + U)) ≤ _ at hc
    apply le_trans _ hc
    nlinarith only [mul_le_mul_of_nonneg_left (hbound y hl.le hu.le) (mul_nonneg hP₀ hq.le)]
  have h₁ (y : M) (hl : m - r < f y) (hu : f y < m + r) :
      0 - (3 * P₁ * q * tensorSquare g (covStep g (2 + j) T) y + P₁ * q * (U * q)) ≤
        2 * inner0S g y (2 + j + 1) (weightedRoughLaplacian0S g (-f) (covStep g (2 + j) T) y)
          (covStep g (2 + j) T y) := by
    have hc := stable_inner_top_jet hs.soliton hA (j + 1) y hw hK hB (hR y hl.le hu.le)
      (fun i hi => by simpa only [Nat.zero_add] using hT y hl.le hu.le i (by omega))
    obtain hpow : (B * w ^ (j + 1)) ^ 2 = U * q := by dsimp [U,q]; rw [pow_succ]; ring
    rw [hpow] at hc
    simp only [zero_sub] at hc
    change -(P₁ * q * (3 * tensorSquare g (covStep g (2 + j) T) y + U * q)) ≤ _ at hc
    apply le_trans (b := -(P₁ * q * (3 * tensorSquare g (covStep g (2 + j) T) y + U * q))) _ hc
    exact le_of_eq (by ring)
  have ht := tensor_derivative_on_middle_band C hs T m hr hend (K := 3 * P₁ * q)
    (E := 4 * P₀ * q * U) (F := P₁ * q * (U * q)) (U := U) (δ := q)
    (by positivity) (by positivity) (by positivity) hq hbound h₀ h₁ x hxl hxr
  have hq₁ : q ≤ 1 := pow_le_one₀ hw.le hw₁
  have hnum := bernstein_scale_bound hq hq₁ hr hD hP₀ hP₁ hU hwid
  have hcomp := ht.trans hnum
  let a := bandCoefficient D P₁
  have ha : 0 ≤ a := by dsimp [a,bandCoefficient]; positivity
  have hn : 0 ≤ 2 * (a + P₁ + 4 * a * P₀) := by positivity
  change √(tensorSquare g (covStep g (2 + j) T) x) ≤ _
  apply (Real.sqrt_le_sqrt hcomp).trans_eq
  change √((2 * (a + P₁ + 4 * a * P₀)) * (U * q)) = √(2 * (a + P₁ + 4 * a * P₀)) * B * w ^ (j + 1)
  rw [Real.sqrt_mul hn, Real.sqrt_mul hU]
  dsimp only [U,q]
  rw [Real.sqrt_sq (mul_nonneg hB (pow_nonneg hw.le _)),Real.sqrt_sq hw.le,pow_succ]
  ring

end BryantLaw
