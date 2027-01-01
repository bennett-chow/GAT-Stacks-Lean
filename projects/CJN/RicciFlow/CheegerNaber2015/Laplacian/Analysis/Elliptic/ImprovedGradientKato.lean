/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TraceFree
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDensity
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianNorm

/-! Improved Kato for actual harmonic gradients.
Source: CN15 published (3.23)–(3.26), with alpha=0. The metric trace and
Frobenius norm are derived in an actual orthonormal basis. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Trace-free metric Hessians give the improved squared-gradient-energy bound,
including critical points. Harmonicity is needed only at the specified point. -/
theorem finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hΔ : laplacian (LeviCivita g) g u x = 0) :
    (Module.finrank ℝ E : ℝ) * normGradSqFun g (normGradSqFun g u) x ≤
      4 * ((Module.finrank ℝ E : ℝ) - 1) *
        normSq0S g x 2 (hessTensorAt g u x) * normGradSqFun g u x := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    exists_orthonormal_basis g x
  let A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun i j => hessFun g u x (B i) (B j)
  let v : Fin (Module.finrank ℝ E) → ℝ := B.repr (gradFun g u x)
  have hA : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact (hessFun_symm_of_boundaryless g hu x (B i) (B j)).symm
  have ht : A.trace = 0 := by
    rw [laplacian_eq_sum_hessFun g u hu x B hB] at hΔ
    exact hΔ
  have hvnorm : ∑ i, v i ^ 2 = normGradSqFun g u x := by
    have hr (i) : v i = g.inner x (gradFun g u x) (B i) := by
      change B.repr (gradFun g u x) i = _
      rw [basis_repr_eq_sum_inv_inner g x B _
        (metricInverseInBasis_of_orthonormal g B hB) (gradFun g u x) i]
      simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [hr]
    exact (inner_self_eq_sum_sq_of_orthonormalBasis g x B hB _).symm
  have hrow (i) : mvfderiv I (normGradSqFun g u) x (B i) = 2 * (A.mulVec v) i := by
    have hd := mfderiv_inner_gradFun_of_contMDiffOn g isOpen_univ (mem_univ x)
      hu.contMDiffOn hu.contMDiffOn (B i)
    change mvfderiv I (normGradSqFun g u) x (B i) =
      hessFun g u x (B i) (gradFun g u x) +
        hessFun g u x (B i) (gradFun g u x) at hd
    have hexp : hessFun g u x (B i) (gradFun g u x) = (A.mulVec v) i := by
      conv_lhs => arg 2; rw [← B.sum_repr (gradFun g u x)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A, v]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hd, hexp]
    ring
  have he : normGradSqFun g (normGradSqFun g u) x =
      4 * ∑ i, (A.mulVec v) i ^ 2 := by
    change g.inner x (gradFun g _ x) (gradFun g _ x) = _
    rw [inner_gradFun_self_eq_sum_sq g _ x B hB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow]
    ring
  have h := Matrix.card_mul_sum_sq_mulVec_le_of_isSymm_trace_zero A hA ht v
  rw [Fintype.card_fin, hvnorm] at h
  have hH : (∑ i, ∑ j, A i j ^ 2) = normSq0S g x 2 (hessTensorAt g u x) :=
    (normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB).symm
  rw [hH] at h
  rw [he]
  nlinarith only [h]

/-- Improved Kato for the actual harmonic-gradient length on its positive locus. -/
theorem finrank_mul_normGradSq_gradient_norm_le_of_laplacian_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hΔ : laplacian (LeviCivita g) g u x = 0) (hpos : 0 < normGradSqFun g u x) :
    (Module.finrank ℝ E : ℝ) *
      normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x ≤
        ((Module.finrank ℝ E : ℝ) - 1) * normSq0S g x 2 (hessTensorAt g u x) := by
  let e := normGradSqFun g u
  let q := fun y => Real.sqrt (e y)
  have he := normGradSqFun_contMDiff g hu
  have hU : IsOpen {y | 0 < e y} := isOpen_lt continuous_const he.continuous
  have hq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q x :=
    (contMDiffOn_sqrt_pos_locus he).contMDiffAt (hU.mem_nhds hpos)
  have hfun : (fun y => q y * q y) = e :=
    funext fun y => Real.mul_self_sqrt (normGradSqFun_nonneg g u y)
  have hge : gradientFun g e x = (2 * q x) • gradientFun g q x := by
    have h := gradientFun_mul_self g (hq.mdifferentiableAt (by simp))
    rw [hfun] at h
    exact h
  have hnorm : normGradSqFun g e x = 4 * e x * normGradSqFun g q x := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun, hge]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hsq : q x ^ 2 = e x := Real.sq_sqrt (normGradSqFun_nonneg g u x)
    calc
      _ = 4 * (q x) ^ 2 * g.inner x (gradientFun g q x) (gradientFun g q x) := by ring
      _ = _ := by rw [hsq]
  have h := finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero g hu hΔ
  change (Module.finrank ℝ E : ℝ) * normGradSqFun g e x ≤
    4 * ((Module.finrank ℝ E : ℝ) - 1) * normSq0S g x 2 (hessTensorAt g u x) * e x at h
  rw [hnorm] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * e x by positivity)).mp
  change 4 * e x * ((Module.finrank ℝ E : ℝ) * normGradSqFun g q x) ≤ _
  convert h using 1 <;> ring

/-- Improved Kato and Bochner give the weighted Hessian lower bound on the
positive-gradient locus. No critical-point division or cutoff hypothesis occurs. -/
theorem laplacian_gradient_norm_ge_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {κ : ℝ} (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U)
    (hpos : 0 < normGradSqFun g u x) :
    normSq0S g x 2 (hessTensorAt g u x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x)) -
      κ * Real.sqrt (normGradSqFun g u x) ≤
        laplacian (LeviCivita g) g (fun y => Real.sqrt (normGradSqFun g u y)) x := by
  let n : ℝ := Module.finrank ℝ E
  let e := normGradSqFun g u x
  let q := Real.sqrt e
  let H := normSq0S g x 2 (hessTensorAt g u x)
  let K := normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x
  let R := ricciTensor g x (gradFun g u x) (gradFun g u x)
  have hn : 0 < n := by
    change (0 : ℝ) < (Module.finrank ℝ E : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hq : 0 < q := Real.sqrt_pos.mpr hpos
  have hq2 : q ^ 2 = e := Real.sq_sqrt hpos.le
  have hk : n * K ≤ (n - 1) * H :=
    finrank_mul_normGradSq_gradient_norm_le_of_laplacian_eq_zero g hu (hharm x hx) hpos
  have hr : -κ * e ≤ R := hRic x hx (gradFun g u x)
  have hH : H / n ≤ H - K := (div_le_iff₀ hn).mpr (by nlinarith only [hk])
  rw [laplacian_gradient_norm_eq_of_harmonic g hu hU hharm hx hpos]
  change H / (n * q) - κ * q ≤ (H + R - K) / q
  calc
    _ = (H / n - κ * e) / q := by
      rw [← hq2]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hH, hr]) hq.le

end DifferentialGeometry
