/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality

/-! Bochner maximum estimate with a nonnegative reciprocal Poisson term. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
private theorem laplacian_nonpos_of_smooth_local_max
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hmax : IsLocalMax f x) :
    laplacian (LeviCivita g) g f x ≤ 0 := by
  have hn : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hf.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
  have hh := laplacian_nonneg_at_spatial_min_of_metricCompatible (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isLeviCivita g).1 hmax.neg
    (hf.neg.mdifferentiableAt (by simp)) (hn.mono fun _ hy => hy.neg)
    ((gradientFun_contMDiffAt g hf.neg).mdifferentiableAt (by simp))
  have hnegfun : (fun y => -f y) = (-1 : ℝ) • f := by
    funext y
    simp
  rw [hnegfun, laplacian_smul_at (LeviCivita g) g (-1) hn
    ((gradientFun_contMDiffAt g hf).mdifferentiableAt (by simp))] at hh
  linarith

private theorem maximum_energy_algebra {n p e H Ric lf lp c d G : ℝ}
    {A D L κ : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 < e)
    (hκ : 0 ≤ κ) (hH : e ^ 2 ≤ n * H) (hRic : -κ * e ≤ Ric)
    (hboch : lf = 2 * H + 2 * Ric - 2 * c)
    (hlap : p * lf + e * lp + 2 * d ≤ 0)
    (hc : p * c + e * G = 0)
    (hd : p * d + e * A = 0)
    (hYoung : 0 ≤ p ^ 2 * e + 2 * p * n * G + n ^ 2 * A)
    (hA : A ≤ D * p) (hlp : -L ≤ lp) :
    p * e ≤ n * (L + (n + 2) * D + 2 * κ) := by
  have h1 := mul_le_mul_of_nonneg_left hlap (show 0 ≤ n * p by positivity)
  rw [hboch] at h1
  have h2 := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * p ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hRic (show 0 ≤ 2 * n * p ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hlp (show 0 ≤ n * p * e by positivity)
  have h5 := mul_le_mul_of_nonneg_left hA (show 0 ≤ (n + 2) * n * e by positivity)
  have h6 := mul_nonneg he.le hYoung
  have hc' : n * p * (p * c + e * G) = 0 := by rw [hc, mul_zero]
  have hd' : n * (p * d + e * A) = 0 := by rw [hd, mul_zero]
  have hfinal : p * e * (p * e - n * (L + (n + 2) * D + 2 * κ * p)) ≤ 0 := by
    nlinarith
  have hf : p * e ≤ n * (L + (n + 2) * D + 2 * κ * p) := by
    by_contra hh
    exact (not_lt_of_ge hfinal) (mul_pos (mul_pos hp he) (sub_pos.mpr (lt_of_not_ge hh)))
  exact hf.trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0 ≤ 2 * κ by positivity)])


/-- The actual Cheng--Yau maximum estimate for a smooth solution of the
logarithmic equation with a nonnegative reciprocal Poisson term.
The cutoff only needs a lower Laplacian bound. -/
theorem normGradSq_le_at_cutoff_max_of_log_poisson
    (g : SmoothRiemannianMetric I M) {f ψ b : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hψ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x) {A D κ : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hψ0 : 0 < ψ x) (hψ1 : ψ x ≤ 1)
    (hgradψ : normGradSqFun g ψ x ≤ A * ψ x)
    (hlapψ : -D ≤ laplacian (LeviCivita g) g ψ x)
    (hb : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ b x) (hb0 : 0 ≤ b x)
    (hgradb : gradFun g b x = -(b x) • gradFun g f x)
    (heq : ∀ᶠ y in 𝓝 x, ΔG g ⟨f, hf⟩ y = -normGradSqFun g f y - b y)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v)
    (hmax : IsLocalMax (fun y => ψ y * normGradSqFun g f y) x) :
    ψ x * normGradSqFun g f x ≤ (Module.finrank ℝ E : ℝ) *
      (D + ((Module.finrank ℝ E : ℝ) + 2) * A + 2 * κ) := by
  let e := normGradSqFun g f
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hf
  have hn : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast NeZero.pos (Module.finrank ℝ E)
  have he0 : 0 ≤ e x := metric_inner_self_nonneg g x _
  by_cases hepos : 0 < e x
  · have hgrad : gradFun g (ΔG g ⟨f, hf⟩) x =
        -gradFun g e x + b x • gradFun g f x := by
      have hz : gradFun g (fun y => (ΔG g ⟨f, hf⟩ y + e y) + b y) x = 0 :=
        gradFun_eq_zero_of_eventuallyEq_zero g (by
          filter_upwards [heq] with y hy
          rw [hy]
          dsimp only [e]
          ring)
      have hsum := gradientFun_add g
        (((Δ_g_contMDiff g ⟨f, hf⟩).contMDiffAt.add he.contMDiffAt).mdifferentiableAt
          (x := x) (by simp)) (hb.mdifferentiableAt (by simp))
      have hsum' := gradientFun_add g
        ((Δ_g_contMDiff g ⟨f, hf⟩).mdifferentiableAt (x := x) (by simp))
        (he.mdifferentiableAt (x := x) (by simp))
      simp only [gradient_eq_gradFun, Pi.add_apply] at hsum hsum'
      change gradFun g (fun y => ΔG g ⟨f, hf⟩ y + e y + b y) x = _ at hsum
      rw [hsum] at hz
      change gradFun g (fun y => ΔG g ⟨f, hf⟩ y + e y) x + gradFun g b x = 0 at hz
      rw [hsum', hgradb, neg_smul] at hz
      apply eq_of_sub_eq_zero
      convert hz using 1
      abel
    have hboch := bochner_pointwise_concrete_metric g hf x
    rw [hgrad, map_add, map_neg, map_smul, smul_eq_mul] at hboch
    have htrace :=
      Integral.DivergenceTheorem.laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hf x
    rw [heq.self_of_nhds] at htrace
    have htrace' : e x ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
        (chartHessFrobeniusSq g f x + b x * e x) := by
      change (-e x - b x) ^ 2 ≤ _ at htrace
      nlinarith [mul_nonneg hb0 he0]
    have hmgrad := gradientFun_eq_zero_at_spatial_min g hmax.neg
      ((hψ.mul he.contMDiffAt).neg.mdifferentiableAt (x := x) (by simp))
    change gradientFun g (-(ψ * e)) x = 0 at hmgrad
    rw [gradientFun_neg g ((hψ.mul he.contMDiffAt).mdifferentiableAt (by simp)),
      neg_eq_zero] at hmgrad
    change gradientFun g (fun y => ψ y * e y) x = 0 at hmgrad
    rw [gradientFun_mul g (hψ.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp))] at hmgrad
    simp only [gradient_eq_gradFun] at hmgrad
    have hψnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ψ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hψ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hmul := laplacian_mul_at (LeviCivita g) g
      (hψnear)
      (Eventually.of_forall fun y => he.mdifferentiableAt (x := y) (by simp))
      ((gradientFun_contMDiffAt g hψ).mdifferentiableAt (by simp)) (gradientFun_mdiffAt g he x)
    rw [laplacian_levi_eq g he x] at hmul
    have hlap := laplacian_nonpos_of_smooth_local_max g
      (f := fun y => ψ y * e y) (hψ.mul he.contMDiffAt) hmax
    rw [hmul] at hlap
    have hc := congrArg (fun v => g.inner x (gradFun g f x) v) hmgrad
    have hd := congrArg (fun v => g.inner x (gradFun g ψ x) v) hmgrad
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at hc hd
    have hy := metric_inner_self_nonneg g x
      (ψ x • gradFun g f x + (Module.finrank ℝ E : ℝ) • gradFun g ψ x)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hy
    rw [g.symm x (gradFun g ψ x) (gradFun g f x)] at hy
    apply maximum_energy_algebra hn hψ0 hψ1 hepos hκ htrace' (hRic (gradFun g f x))
      (show ΔG g ⟨e, he⟩ x = 2 * (chartHessFrobeniusSq g f x + b x * e x) +
        2 * ricciTensor g x (gradFun g f x) (gradFun g f x) -
        2 * g.inner x (gradFun g f x) (gradFun g e x) from by
          change ΔG g ⟨e, he⟩ x = _ at hboch
          dsimp only [e, normGradSqFun] at *
          nlinarith [hboch])
      hlap hc hd _ hgradψ hlapψ
    change 0 ≤ ψ x ^ 2 * e x + 2 * ψ x * (Module.finrank ℝ E : ℝ) *
      g.inner x (gradFun g f x) (gradFun g ψ x) +
        (Module.finrank ℝ E : ℝ) ^ 2 * normGradSqFun g ψ x
    change 0 ≤ _ at hy
    dsimp only [e, normGradSqFun] at *
    nlinarith
  · have hz : e x = 0 := le_antisymm (le_of_not_gt hepos) he0
    change ψ x * e x ≤ _
    rw [hz, mul_zero]
    positivity

end DifferentialGeometry
