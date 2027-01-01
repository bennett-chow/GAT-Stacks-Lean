/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientPairing
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Adjugate Gram coefficients of two gradients

For smooth `u, v` write `G` for the Gram matrix of `∇u, ∇v`, `S = G_uu + G_vv`
and `q(S) = (1 + S)⁻²`. A coefficient `P q(S)`, with `P` a Gram entry, has
derivative along any vector of square at most `S` bounded by
`6 (|∇²u| + |∇²v|)`, since every derivative of `G` costs `|∇y| |∇²y|` and the
powers of `1 + S` absorb the extra gradient factors. This is the divergence
estimate for `X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a` in Bamler III
(arXiv:2009.03243v2), Proposition 17.3.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

/-- The weight `(1 + s)⁻²`. -/
def gramWeightInv (s : ℝ) : ℝ := ((1 + s) ^ 2)⁻¹

theorem hasDerivAt_gramWeightInv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt gramWeightInv (-2 / (1 + s) ^ 3) s := by
  have h1 : (1 + s) ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_id s).const_add 1).pow 2).inv h1
  have h3 : (1 + s) ^ 3 ≠ 0 := by positivity
  convert h using 1
  · funext y
    simp [gramWeightInv]
  · simp only [id, Pi.pow_apply]
    field_simp
    ring

/-- Real arithmetic behind the coefficient-derivative bound. -/
theorem abs_gramCoeff_deriv_le {S P dP dS H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hP : |P| ≤ S) (hdP : |dP| ≤ 2 * H * S) (hdS : |dS| ≤ 2 * H * S) :
    |P * (-2 / (1 + S) ^ 3 * dS) + gramWeightInv S * dP| ≤ 6 * H := by
  have ha : 0 < 1 + S := by linarith
  have hS1 : S ≤ 1 + S := by linarith
  have hS2 : S ^ 2 ≤ (1 + S) ^ 3 := by nlinarith
  have hS3 : S ≤ (1 + S) ^ 2 := by nlinarith
  have hPdS : |P| * |dS| ≤ S * (2 * H * S) :=
    mul_le_mul hP hdS (abs_nonneg _) hS
  have hT1 : |P * (-2 / (1 + S) ^ 3 * dS)| ≤ 4 * H := by
    have he : |P * (-2 / (1 + S) ^ 3 * dS)| = 2 * (|P| * |dS|) / (1 + S) ^ 3 := by
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_two,
        abs_of_pos (show (0 : ℝ) < (1 + S) ^ 3 by positivity)]
      ring
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hS2 hH]
  have hT2 : |gramWeightInv S * dP| ≤ 2 * H := by
    have he : |gramWeightInv S * dP| = |dP| / (1 + S) ^ 2 := by
      rw [gramWeightInv, abs_mul, abs_inv, abs_of_pos (show (0 : ℝ) < (1 + S) ^ 2 by positivity)]
      ring
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hS3 hH]
  calc _ ≤ |P * (-2 / (1 + S) ^ 3 * dS)| + |gramWeightInv S * dP| := abs_add_le _ _
    _ ≤ 4 * H + 2 * H := add_le_add hT1 hT2
    _ = 6 * H := by ring

/-- Real arithmetic behind the potential and Laplacian bound. -/
theorem abs_gramCoeff_drift_le {S P D L F A : ℝ} (hS : 0 ≤ S) (hF : 0 ≤ F)
    (hP : |P| ≤ S) (hD : |D| ≤ F * Real.sqrt S) (hL : |L| ≤ 2 * A) :
    |P * gramWeightInv S * (D - L)| ≤ F + 2 * A := by
  have ha : 0 < 1 + S := by linarith
  have hr : Real.sqrt S ≤ 1 + S := by
    nlinarith [Real.sq_sqrt hS, Real.sqrt_nonneg S]
  have hA : 0 ≤ A := by linarith [abs_nonneg L]
  have hq : |P| * gramWeightInv S ≤ 1 := by
    rw [gramWeightInv, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hqr : |P| * gramWeightInv S * Real.sqrt S ≤ 1 := by
    rw [gramWeightInv, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_one (by positivity)]
    calc |P| * Real.sqrt S ≤ S * (1 + S) :=
          mul_le_mul hP hr (Real.sqrt_nonneg _) hS
      _ ≤ (1 + S) ^ 2 := by nlinarith
  have hq0 : 0 ≤ gramWeightInv S := by rw [gramWeightInv]; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hq0]
  calc |P| * gramWeightInv S * |D - L| ≤ |P| * gramWeightInv S * (|D| + |L|) := by
        gcongr; exact abs_sub _ _
    _ ≤ |P| * gramWeightInv S * (F * Real.sqrt S + 2 * A) := by gcongr
    _ = F * (|P| * gramWeightInv S * Real.sqrt S) + 2 * A * (|P| * gramWeightInv S) := by
        ring
    _ ≤ F * 1 + 2 * A * 1 := by gcongr
    _ = F + 2 * A := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Gram entry `⟨∇u, ∇v⟩`. -/
def gramPair (g : SmoothRiemannianMetric I M) (u v : M → ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g u x) (gradientFun g v x)

/-- The Hessian norm `|∇² u|`. -/
def hessNorm (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 2 (hessTensorAt g u x))

theorem hessNorm_nonneg (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) :
    0 ≤ hessNorm g u x :=
  Real.sqrt_nonneg _

theorem gramPair_self_nonneg (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) :
    0 ≤ gramPair g u u x :=
  metric_inner_self_nonneg g x _

theorem gramPair_comm (g : SmoothRiemannianMetric I M) (u v : M → ℝ) (x : M) :
    gramPair g u v x = gramPair g v u x :=
  g.symm x _ _

theorem sqrt_mul_sqrt_le {a b S : ℝ} (hS : 0 ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    Real.sqrt a * Real.sqrt b ≤ S := by
  calc Real.sqrt a * Real.sqrt b ≤ Real.sqrt S * Real.sqrt S :=
        mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = S := Real.mul_self_sqrt hS

theorem abs_gramPair_le (g : SmoothRiemannianMetric I M) (u v : M → ℝ) (x : M) {S : ℝ}
    (hS : 0 ≤ S) (hu : gramPair g u u x ≤ S) (hv : gramPair g v v x ≤ S) :
    |gramPair g u v x| ≤ S :=
  (_root_.DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans
    (sqrt_mul_sqrt_le hS hu hv)

theorem abs_hessFun_le (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (w z : TangentSpace I x) :
    |hessFun g f x w z| ≤ hessNorm g f x *
      (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x z z)) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht := abs_apply_le_sqrt_normSq0S g x 2 B hB (hessTensorAt g f x) (vec2 w z)
  rw [hessTensorAt_apply] at ht
  simpa [Fin.prod_univ_two, vec2, hessNorm] using ht

variable [T2Space M] [I.Boundaryless]

/-- The derivative of a Gram entry along a vector of square at most `S`. -/
theorem abs_inner_gradient_gramPair_le (g : SmoothRiemannianMetric I M) {a b : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M)
    (w : TangentSpace I x) {S : ℝ} (hS : 0 ≤ S) (haa : gramPair g a a x ≤ S)
    (hbb : gramPair g b b x ≤ S) (hw : g.inner x w w ≤ S) :
    |g.inner x (gradientFun g (gramPair g a b) x) w| ≤
      (hessNorm g a x + hessNorm g b x) * S := by
  have he := inner_gradient_pairing_eq_hess_apply_add g ha hb x w
  change g.inner x (gradientFun g (gramPair g a b) x) w = _ at he
  rw [he]
  have h1 := abs_hessFun_le g a x w (gradientFun g b x)
  have h2 := abs_hessFun_le g b x w (gradientFun g a x)
  have s1 := sqrt_mul_sqrt_le hS hw hbb
  have s2 := sqrt_mul_sqrt_le hS hw haa
  calc _ ≤ |hessFun g a x w (gradientFun g b x)| + |hessFun g b x w (gradientFun g a x)| :=
        abs_add_le _ _
    _ ≤ hessNorm g a x * S + hessNorm g b x * S := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left s1 (hessNorm_nonneg _ _ _))
        · exact h2.trans (mul_le_mul_of_nonneg_left s2 (hessNorm_nonneg _ _ _))
    _ = _ := by ring

theorem gramPair_contMDiff (g : SmoothRiemannianMetric I M) {a b : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ) ∞ (gramPair g a b) :=
  contMDiff_gradient_pairing g ha hb

/-- The adjugate coefficient `P (1 + S)⁻²` for a Gram entry `P = G_ab`. -/
def gramCoeff (g : SmoothRiemannianMetric I M) (u v a b : M → ℝ) (x : M) : ℝ :=
  gramPair g a b x * gramWeightInv (gramPair g u u x + gramPair g v v x)

theorem gramCoeff_contMDiff (g : SmoothRiemannianMetric I M) {u v a b : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ) ∞ (gramCoeff g u v a b) := by
  have hS := (gramPair_contMDiff g hu hu).add (gramPair_contMDiff g hv hv)
  have hpos : ∀ x, (1 + (gramPair g u u x + gramPair g v v x)) ^ 2 ≠ 0 := fun x => by
    have := gramPair_self_nonneg g u x
    have := gramPair_self_nonneg g v x
    positivity
  exact (gramPair_contMDiff g ha hb).mul
    (((contMDiff_const.add hS).pow 2).inv₀ hpos)

/-- The derivative of an adjugate coefficient along a vector of square at most `S`
is at most `6 (|∇²u| + |∇²v|)`. -/
theorem abs_inner_gradient_gramCoeff_le (g : SmoothRiemannianMetric I M)
    {u v a b : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M)
    (w : TangentSpace I x)
    (haa : gramPair g a a x ≤ gramPair g u u x + gramPair g v v x)
    (hbb : gramPair g b b x ≤ gramPair g u u x + gramPair g v v x)
    (hw : g.inner x w w ≤ gramPair g u u x + gramPair g v v x)
    (hHa : hessNorm g a x ≤ hessNorm g u x + hessNorm g v x)
    (hHb : hessNorm g b x ≤ hessNorm g u x + hessNorm g v x) :
    |g.inner x (gradientFun g (gramCoeff g u v a b) x) w| ≤
      6 * (hessNorm g u x + hessNorm g v x) := by
  set S := fun z => gramPair g u u z + gramPair g v v z with hSdef
  have hS0 : 0 ≤ S x := add_nonneg (gramPair_self_nonneg g u x) (gramPair_self_nonneg g v x)
  have hHH : 0 ≤ hessNorm g u x + hessNorm g v x :=
    add_nonneg (hessNorm_nonneg _ _ _) (hessNorm_nonneg _ _ _)
  have hPd := (gramPair_contMDiff g ha hb).mdifferentiableAt (x := x) (by simp)
  have huu := (gramPair_contMDiff g hu hu).mdifferentiableAt (x := x) (by simp)
  have hvv := (gramPair_contMDiff g hv hv).mdifferentiableAt (x := x) (by simp)
  have hSd : MDifferentiableAt I 𝓘(ℝ) S x := huu.add hvv
  have hq := hasDerivAt_gramWeightInv hS0
  have hqS : MDifferentiableAt I 𝓘(ℝ) (fun z => gramWeightInv (S z)) x :=
    hq.differentiableAt.comp_mdifferentiableAt hSd
  have hgrad : gradientFun g (gramCoeff g u v a b) x =
      gramPair g a b x • ((-2 / (1 + S x) ^ 3) •
        (gradientFun g (gramPair g u u) x + gradientFun g (gramPair g v v) x)) +
      gramWeightInv (S x) • gradientFun g (gramPair g a b) x := by
    change gradientFun g (fun z => gramPair g a b z * gramWeightInv (S z)) x = _
    rw [gradientFun_mul g hPd hqS, gradientFun_comp g hq.differentiableAt hSd, hq.deriv,
      gradientFun_add g huu hvv]
  rw [hgrad]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  have hdS : |g.inner x (gradientFun g (gramPair g u u) x) w +
      g.inner x (gradientFun g (gramPair g v v) x) w| ≤
      2 * (hessNorm g u x + hessNorm g v x) * S x := by
    have h1 := abs_inner_gradient_gramPair_le g hu hu x w hS0
      (le_add_of_nonneg_right (gramPair_self_nonneg g v x))
      (le_add_of_nonneg_right (gramPair_self_nonneg g v x)) hw
    have h2 := abs_inner_gradient_gramPair_le g hv hv x w hS0
      (le_add_of_nonneg_left (gramPair_self_nonneg g u x))
      (le_add_of_nonneg_left (gramPair_self_nonneg g u x)) hw
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (hessNorm g u x + hessNorm g u x) * S x +
          (hessNorm g v x + hessNorm g v x) * S x := add_le_add h1 h2
      _ = _ := by ring
  have hdP : |g.inner x (gradientFun g (gramPair g a b) x) w| ≤
      2 * (hessNorm g u x + hessNorm g v x) * S x := by
    have h := abs_inner_gradient_gramPair_le g ha hb x w hS0 haa hbb hw
    calc _ ≤ _ := h
      _ ≤ ((hessNorm g u x + hessNorm g v x) + (hessNorm g u x + hessNorm g v x)) * S x := by
          gcongr
      _ = _ := by ring
  exact abs_gramCoeff_deriv_le hS0 hHH (abs_gramPair_le g a b x hS0 haa hbb) hdP hdS

end RicciFlow.Geometry.Operator
