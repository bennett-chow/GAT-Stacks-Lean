/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.Cutoff

/-! # Dirichlet energy from bounded function and bounded Poisson forcing -/

noncomputable section

open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PoissonHessian

open Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

theorem setIntegral_dirichlet_le {g : SmoothRiemannianMetric I M} {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {A K : Set M}
    (hA : MeasurableSet A) (hK : IsCompact K) (hs : tsupport φ ⊆ K)
    (hφrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hφone : EqOn φ (fun _ => 1) A)
    {D : ℝ} (hD : 0 ≤ D) (hΔφ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (habs : ∀ x ∈ K, |u x| ≤ 1) (hΔ : ∀ x ∈ K, |ΔG g ⟨u, hu⟩ x| ≤ 1) :
    (∫ x in A, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) ≤
      (D/2+1) * (riemannianVolumeMeasure I M g).real K := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  let F := ΔG g ⟨u, hu⟩
  have he : Continuous e := (normGradSqFun_contMDiff g hu).continuous
  have hF : Continuous F := (Δ_g_contMDiff g _).continuous
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hs
  have hI := setIntegral_le_cutoff (μ := μ) hA he (normGradSqFun_nonneg g u) hφ.continuous hφc
    (fun x => (hφrange x).1) hφone
  apply hI.trans
  have hd (x : M) : ΔG g ⟨fun y => u y * u y,hu.mul hu⟩ x = 2*e x + 2*(u x * F x) := by
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) u y :=
      Eventually.of_forall (fun _ => hu.mdifferentiableAt (by simp))
    have hgrad := (gradientFun_contMDiffAt g (hu.contMDiffAt (x := x))).mdifferentiableAt (by simp)
    have h := laplacian_mul_at (LeviCivita g) g hnear hnear hgrad hgrad
    rw [← laplacian_levi_eq g (f := fun y => u y*u y) (hu.mul hu) x]
    change _ = 2*normGradSqFun g u x + 2*(u x*ΔG g ⟨u, hu⟩ x)
    rw [← laplacian_levi_eq g hu x]
    change _ = 2 * ((g.inner x) (gradientFun g u x) (gradientFun g u x)) + _
    linarith only [h]
  let U x := φ x * (u x * F x)
  have hiE : Integrable (fun x => φ x * e x) μ :=
    (hφ.continuous.mul he).integrable_of_hasCompactSupport hφc.mul_right
  have hiU : Integrable U μ :=
    (hφ.continuous.mul (hu.continuous.mul hF)).integrable_of_hasCompactSupport hφc.mul_right
  have hswap := integral_test_laplacian_eq_integral_laplacian_test_sub_const g (hu.mul hu) hφ hφc 0
  simp only [sub_zero] at hswap
  have eqf : (fun x => φ x * ΔG g ⟨fun y => u y*u y,hu.mul hu⟩ x) =
      fun x => 2*(φ x*e x) + 2*U x := by funext x; rw [hd]; unfold U; ring
  change (∫ x, φ x * ΔG g ⟨fun y => u y*u y,hu.mul hu⟩ x ∂μ) =
    ∫ x, ΔG g ⟨φ, hφ⟩ x*(u x*u x) ∂μ at hswap
  rw [eqf,integral_add (hiE.const_mul _) (hiU.const_mul _),integral_const_mul,integral_const_mul]
    at hswap
  have hT := integral_le_compact_volume (μ := μ) hK ((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul
    (hu.continuous.mul hu.continuous)) (fun x hx => by
      simp [(cutoff_zero_off (g := g) hφ hs hx).2.1]) (C := D) (fun x hx => by
        change ΔG g ⟨φ, hφ⟩ x * (u x*u x) ≤ D
        have hsquare : 0 ≤ u x*u x := mul_self_nonneg _
        have hsmall : u x*u x ≤ 1 := by
          simpa only [← sq] using (sq_le_one_iff_abs_le_one _).mpr (habs x hx)
        exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΔφ x hx)) hsquare).trans
          (mul_le_of_le_one_right hD hsmall))
  have hU := integral_le_compact_volume (μ := μ) hK (hφ.continuous.mul (hu.continuous.mul hF)).neg
    (fun x hx => by simp [(cutoff_zero_off (g := g) hφ hs hx).1]) (C := 1) (fun x hx => by
      change -(φ x*(u x*F x)) ≤ 1
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hφrange x).1]
      exact (mul_le_of_le_one_left (by positivity) (hφrange x).2).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (habs x hx)).trans (hΔ x hx)))
  change (∫ x, -(U x) ∂μ) ≤ 1 * μ.real K at hU
  rw [integral_neg,one_mul] at hU
  change (∫ x, ΔG g ⟨φ, hφ⟩ x*(u x*u x) ∂μ) ≤ D*μ.real K at hT
  linarith only [hswap,hT,hU]

end DifferentialGeometry.PoissonHessian
