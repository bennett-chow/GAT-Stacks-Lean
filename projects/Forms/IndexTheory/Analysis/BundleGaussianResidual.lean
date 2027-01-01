import IndexTheory.Analysis.BundleGaussianPolynomial
import IndexTheory.Connection.ConnectionLaplacianExponential
import IndexTheory.Connection.ConnectionLaplacianLinearity

/-! # The residual of a finite bundle Gaussian polynomial -/
noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.HeatEquation

private theorem scalar_time_power (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (k : ℝ) * t ^ (k - 1) = (k : ℝ) * t ^ k / t := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp

private theorem residual_term {W : Type*} [AddCommGroup W] [Module ℝ W]
    (d e l t : ℝ) (k : ℕ) (A R L : W) (ht : t ≠ 0) :
    ((e / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) • A -
      t ^ k • (L - t⁻¹ • R + (e / (2 * t ^ 2) - l / (2 * t)) • A) =
      (t ^ k / t) • (R + ((k : ℝ) + (l - d) / 2) • A) - t ^ k • L := by
  rw [scalar_time_power k ht]
  have ha : (e / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ k / t -
      t ^ k * (e / (2 * t ^ 2) - l / (2 * t)) =
      (t ^ k / t) * ((k : ℝ) + (l - d) / 2) := by ring
  simp only [smul_sub, smul_add, smul_smul]
  rw [div_eq_mul_inv] at ha ⊢
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private theorem lap_scalar_mul (g : SmoothRiemannianMetric I M)
    {e : M → ℝ} {q : M} (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q) (c : ℝ) :
    laplacian (LeviCivita g) g (fun y => c * e y) q =
      c * laplacian (LeviCivita g) g e q := by
  have hce : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => c * e y) q := contMDiffAt_const.mul he
  have heS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% e) q :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) q).mpr he
  rw [← rawBundleConnLap_trivial_eq_laplacian g hce,
    ← rawBundleConnLap_trivial_eq_laplacian g he]
  exact rawBundleConnLap_const_smul_at g (CovariantDerivative.trivial I M ℝ)
    inferInstance heS c

private theorem lap_gaussian_smul (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {e : M → ℝ} {σ : ∀ y, V y} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q)
    (heik : g.inner q (gradientFun g e q) (gradientFun g e q) = 2 * e q)
    (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    rawBundleConnLap g cov (fun y => (c * Real.exp (-e y / (2 * t))) • σ y) q =
      (c * Real.exp (-e q / (2 * t))) •
        (rawBundleConnLap g cov σ q - t⁻¹ • cov σ q (gradientFun g e q) +
          (e q / (2 * t ^ 2) - laplacian (LeviCivita g) g e q / (2 * t)) • σ q) := by
  let b : ℝ := -(2 * t)⁻¹
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) q :=
    contMDiffAt_const.mul he
  have hexp : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (T% (fun y => Real.exp (b * e y) • σ y)) q :=
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp q hbe).smul_section hσ
  have hform (y : M) : b * e y = -e y / (2 * t) := by dsimp only [b]; ring
  have hfun : (fun y => (c * Real.exp (-e y / (2 * t))) • σ y) =
      c • (fun y => Real.exp (b * e y) • σ y) := by
    funext y
    simp only [Pi.smul_apply, smul_smul, hform]
  rw [hfun, rawBundleConnLap_const_smul_at g cov hc hexp c,
    rawBundleConnLap_exp_smul g cov hbe hσ, lap_scalar_mul g he b]
  change c • Real.exp (b * e q) •
    (rawBundleConnLap g cov σ q + 2 • cov σ q (gradientFun g (b • e) q) +
      (b * laplacian (LeviCivita g) g e q +
        g.inner q (gradientFun g (b • e) q) (gradientFun g (b • e) q)) • σ q) = _
  rw [gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [heik]
  rw [hform]
  have hb : 2 * b = -t⁻¹ := by dsimp only [b]; field_simp
  have hb2 : b * laplacian (LeviCivita g) g e q + b * (b * (2 * e q)) =
      e q / (2 * t ^ 2) - laplacian (LeviCivita g) g e q / (2 * t) := by
    dsimp only [b]
    field_simp
    ring
  simp only [smul_smul]
  rw [hb2]
  module


/-- The Gaussian polynomial has precisely its last source as residual when its
specified coefficients solve the covariant transport recurrence. The eikonal
and transport equations are explicit hypotheses of this general engine. -/
theorem bundleGaussianPolynomial_residual_of_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ y, V y) (N : ℕ) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q)
    (heik : g.inner q (gradientFun g e q) (gradientFun g e q) = 2 * e q)
    (htransport : ∀ k ≤ N,
      cov (a k) q (gradientFun g e q) +
        ((k : ℝ) + (laplacian (LeviCivita g) g e q - d) / 2) • a k q =
          match k with
          | 0 => 0
          | j + 1 => rawBundleConnLap g cov (a j) q - K q (a j q))
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s => bundleGaussianPolynomial d e a N s q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q)) =
      (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) * t ^ N) •
        (rawBundleConnLap g cov (a N) q - K q (a N q)) := by
  classical
  let c : ℝ := (4 * Real.pi * t) ^ (-d / 2)
  let G : ℝ := c * Real.exp (-e q / (2 * t))
  let l : ℝ := laplacian (LeviCivita g) g e q
  let L := fun k => rawBundleConnLap g cov (a k) q - K q (a k q)
  let R := fun k => cov (a k) q (gradientFun g e q)
  let S := fun k y => (c * Real.exp (-e y / (2 * t)) * t ^ k) • a k y
  have hS (k) (hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (S k)) q :=
    ((contMDiffAt_const.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
      (he.neg.div_const (2 * t)))).mul contMDiffAt_const).smul_section (ha k hk)
  have hsum : bundleGaussianPolynomial d e a N t = fun y =>
      ∑ k ∈ Finset.range (N + 1), S k y := by
    funext y
    simp only [bundleGaussianPolynomial, Finset.smul_sum, smul_smul, S, c]
  have hL (k) (hk : k ≤ N) : rawBundleConnLap g cov (S k) q - K q (S k q) =
      G • (t ^ k • (L k - t⁻¹ • R k +
        (e q / (2 * t ^ 2) - l / (2 * t)) • a k q)) := by
    have hfun : S k = fun y => ((c * t ^ k) * Real.exp (-e y / (2 * t))) • a k y := by
      funext y
      dsimp only [S]
      congr 1
      ring
    rw [hfun, lap_gaussian_smul g cov he (ha k hk) heik (c * t ^ k) ht.ne']
    simp only [map_smul, G, L, R, l, smul_smul]
    module
  have hLap : rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
      K q (bundleGaussianPolynomial d e a N t q) =
        ∑ k ∈ Finset.range (N + 1), G • (t ^ k • (L k - t⁻¹ • R k +
          (e q / (2 * t ^ 2) - l / (2 * t)) • a k q)) := by
    rw [hsum, rawBundleConnLap_finset_sum_at g cov hc _ S
      (fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), map_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hL k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  let P : ℕ → V q := fun k => match k with | 0 => 0 | j + 1 => t ^ j • L j
  have hterm (k) (hk : k ≤ N) :
      ((e q / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) • a k q -
        t ^ k • (L k - t⁻¹ • R k + (e q / (2 * t ^ 2) - l / (2 * t)) • a k q) =
          P k - P (k + 1) := by
    rw [residual_term d (e q) l t k (a k q) (R k) (L k) ht.ne']
    rw [show R k + ((k : ℝ) + (l - d) / 2) • a k q =
      (match k with | 0 => 0 | j + 1 => L j) from by cases k <;> exact htransport _ hk]
    have hstep : (t ^ k / t) • (match k with | 0 => (0 : V q) | j + 1 => L j) = P k := by
      cases k with
      | zero => simp [P]
      | succ k => simp only [P, pow_succ, mul_div_cancel_right₀ _ ht.ne']
    rw [hstep]
  rw [(hasDerivAt_bundleGaussianPolynomial d e a N q ht).deriv, hLap]
  change G • (_ • (∑ k ∈ Finset.range (N + 1), t ^ k • a k q) +
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) • a k q) - _ = _
  simp only [Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  have hcomb : ∀ k ∈ Finset.range (N + 1),
      (G * ((e q / (2 * t ^ 2) - d / (2 * t)) * t ^ k)) • a k q +
        (G * ((k : ℝ) * t ^ (k - 1))) • a k q -
        (G * t ^ k) • (L k - t⁻¹ • R k +
          (e q / (2 * t ^ 2) - l / (2 * t)) • a k q) = G • (P k - P (k + 1)) := by
    intro k hk
    rw [← hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    module
  have hcomb' := Finset.sum_congr rfl hcomb
  simp only [smul_add, smul_smul, mul_assoc] at hcomb'
  rw [hcomb', ← Finset.smul_sum, Finset.sum_range_sub']
  simp only [P, zero_sub, smul_neg, smul_smul, G, c, L, neg_smul, neg_mul]

end DifferentialGeometry.Analysis.HeatEquation
