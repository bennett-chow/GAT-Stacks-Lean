/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorInterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetScale
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound

/-! # Covariant derivative interpolation on the given soliton end

The ordinary rough Laplacian permits interpolation directly from bounds on the
covariant derivatives. No injectivity-radius estimate or chart derivative bound is used.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.TensorMetric
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

private theorem cutoff_zero_drift (hs : PositiveSolitonChart g f) (m : ℝ) {r : ℝ}
    (hr : 0 < r) (x : M) (hl : m - r ≤ f x) (hu : f x ≤ m + r) :
    let ψ := potentialBandCutoff f m r
    g.inner x (gradFun g ψ x) (gradFun g ψ x) ≤ (16/r^2) * ψ x ∧
      -(8/r+4/r^2) ≤ weightedLaplacian g 0 ψ x := by
  let ψ := potentialBandCutoff f m r
  have hc := potentialBandCutoff_derivatives hs m hr x hl hu
  have hψ := potentialBandCutoff_range m hr x hl hu
  refine ⟨hc.1, ?_⟩
  let X := gradFun g f x
  let P := gradFun g ψ x
  have hX : g.inner x X X ≤ 1 := by linarith only [hs.hamilton x, hs.scalar_pos x]
  have hP : g.inner x P P ≤ 16/r^2 := hc.1.trans (mul_le_of_le_one_right (by positivity) hψ.2)
  have hinner := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x X P
  have hbound : |g.inner x X P| ≤ 4/r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, div_pow]
    calc
      _ ≤ g.inner x X X * g.inner x P P := hinner
      _ ≤ 1*(16/r^2) := mul_le_mul hX hP (metric_inner_self_nonneg ..) zero_le_one
      _ = _ := by norm_num
  have h' := hc.2
  change -(4/r+4/r^2) ≤ weightedLaplacian g (-f) ψ x at h'
  change -(8/r+4/r^2) ≤ weightedLaplacian g 0 ψ x
  rw [weightedLaplacian_apply] at h' ⊢
  have hz : gradFun g ((0 : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) x = 0 := gradientFun_const g 0 x
  rw [hz, map_zero]
  change -(8/r+4/r^2) ≤ ΔG g ψ x - 0
  have hneg : gradFun g ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) x = -X :=
    gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)
  rw [hneg, map_neg, neg_apply] at h'
  change -(4/r+4/r^2) ≤ _ - -g.inner x X P at h'
  have hb := (abs_le.mp hbound).2
  simp only [div_eq_mul_inv] at h' hb ⊢
  linarith only [h', hb]

private theorem ordinary_rough_inner {k : ℕ} (A : Field k) (x : M) :
    |inner0S g x k (weightedRoughLaplacian0S g 0 A x) (A x)| ≤
      √((4 : ℝ)^(k+2)) * covariantJetSize g A 2 x * covariantJetSize g A 0 x := by
  have h := abs_inner0S_le g x k (weightedRoughLaplacian0S g 0 A x) (A x)
  apply h.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
  rw [zero_drift_roughLaplacian]
  let D := covStep g (k+1) (covStep g k A) x
  have hh := traceNormSq_le g x D
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_mul (by positivity) _)

/-- Three higher-derivative norms suffice for this middle-band interpolation estimate.
Here `δ` is an inverse squared interpolation length. -/
theorem covariant_derivative_interpolation_band (hs : PositiveSolitonChart g f) {k : ℕ}
    (A : Field k) (m : ℝ) {r δ u v w : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ha : C.start < m - r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : ∀ x, m - r ≤ f x → f x ≤ m + r → covariantJetSize g A 0 x ≤ u ∧
      covariantJetSize g A 2 x ≤ v ∧ covariantJetSize g A 3 x ≤ w) (x : M)
    (hl : m - r / 2 ≤ f x) (hr' : f x ≤ m + r / 2) :
    let E := 2 * √((4 : ℝ) ^ (k + 2)) * v * u
    let F := (√((4 : ℝ) ^ (k + 3)) * w) ^ 2 / δ
    let B := (δ + (8 / r + 4 / r ^ 2) + 2 * (16 / r ^ 2) + δ) / 2
    covariantJetSize g A 1 x ^ 2 ≤ 2 * (B * u ^ 2 + (F + B * E) / δ) := by
  intro E F B
  let D := covStep g k A
  let H := covStep g (k+1) D
  let ψ := potentialBandCutoff f m r
  have he (y : M) (hy : m-r < f y) (hy' : f y < m+r) :
      2*tensorSquare g D y-E ≤ weightedLaplacian g 0 (tensorSquare g A) y ∧
      2*tensorSquare g H y-δ*tensorSquare g D y-F ≤ weightedLaplacian g 0 (tensorSquare g D) y := by
    obtain ⟨h₀, h₂, h₃⟩ := hb y hy.le hy'.le
    have hz := ordinary_rough_inner (g := g) A y
    have hz' := ordinary_rough_inner (g := g) D y
    have hA := weightedLaplacian_normSq0S g 0 A y
    have hD := weightedLaplacian_normSq0S g 0 D y
    change weightedLaplacian g 0 (tensorSquare g A) y = _ + 2*tensorSquare g D y at hA
    change weightedLaplacian g 0 (tensorSquare g D) y = _ + 2*tensorSquare g H y at hD
    constructor
    · have h := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg ((4 : ℝ) ^ (k+2)))) h₀
        (covariantJetSize_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) hv)
      dsimp only [E]
      linarith only [hA, (abs_le.mp (hz.trans h)).1]
    · let V := covariantJetSize g D 0 y
      let L := √((4 : ℝ)^(k+3))*w
      change _ ≤ √((4 : ℝ)^(k+3)) * covariantJetSize g A 3 y * V at hz'
      have hle := hz'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)) (covariantJetSize_nonneg ..))
      have hV : V^2 = tensorSquare g D y := Real.sq_sqrt (normSq0S_nonneg ..)
      have hF : δ*F = L^2 := by dsimp only [F,L]; field_simp
      change |inner0S g y (k+1) (weightedRoughLaplacian0S g 0 D y) (D y)| ≤ L*V at hle
      apply (mul_le_mul_iff_right₀ hδ).mp
      nlinarith only [hD, mul_le_mul_of_nonneg_left (abs_le.mp hle).1 hδ.le,
        sq_nonneg (δ*V-L), hF, congrArg ((δ^2)*·) hV, congrArg (δ*·) hD]
  have huv (y : M) (hy : m-r ≤ f y) (hy' : f y ≤ m+r) :
      0 ≤ tensorSquare g A y ∧ tensorSquare g A y ≤ u^2 := by
    refine ⟨normSq0S_nonneg .., ?_⟩
    have hh := pow_le_pow_left₀ (covariantJetSize_nonneg ..) (hb y hy hy').1 2
    exact (Real.sq_sqrt (normSq0S_nonneg ..)).ge.trans hh
  have h := bernstein_on_band_with_drift 0 C (b := m+r) ha (tensorSquare g A) (tensorSquare g D)
    ψ (tensorSquare g H) hδ.le (show 0 ≤ 8/r+4/r^2 by positivity) (show 0 ≤ 16/r^2 by positivity)
    (show 0 ≤ E by dsimp only [E]; positivity) (show 0 ≤ F by dsimp only [F]; positivity) hδ huv
    (fun y => normSq0S_nonneg g y (k+1) (D y)) (fun y => normSq0S_nonneg g y (k+2) (H y))
    (fun y => potentialBandCutoff_range m hr y) (fun y => potentialBandCutoff_boundary m hr y) he
    (fun y _ _ => by
      have hk := grad_tensorSquare_sq_le g D y
      change _ ≤ 4*tensorSquare g H y*tensorSquare g D y at hk
      linarith only [hk])
    (fun y hlo hhi => cutoff_zero_drift hs m hr y hlo.le hhi.le)
  have hband := h x (by linarith) (by linarith)
  change ψ x * tensorSquare g D x ≤ B*u^2 + (F+B*E)/δ at hband
  have hi := potentialBandCutoff_interior m hr x hl hr'
  have h₀ := mul_le_mul_of_nonneg_right hi (normSq0S_nonneg g x (k+1) (D x))
  change 1/2*tensorSquare g D x ≤ ψ x*tensorSquare g D x at h₀
  have hsquare : covariantJetSize g A 1 x ^ 2 = tensorSquare g D x :=
    Real.sq_sqrt (normSq0S_nonneg ..)
  rw [hsquare]
  linarith only [h₀, hband]

end BryantBlueprint.NormalEndChart
