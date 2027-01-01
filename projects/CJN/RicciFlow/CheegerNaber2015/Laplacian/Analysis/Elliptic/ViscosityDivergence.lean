/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Viscosity.Parabolic
import DifferentialGeometry.Analysis.Integration.Integral.DivergenceForm

/-! Static positive-definite matrix operators: upper tests imply weak inequalities. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace DifferentialGeometry.Analysis.Viscosity

private theorem sum_integral_fderiv_fderiv
    {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [IsLocallyFiniteMeasure μ]
    {Ω : Set F} (hΩ : IsOpen Ω) {u : F → ℝ} (hu : ContinuousOn u Ω)
    {f : κ → F → ℝ} (hf : ∀ k, ContDiff ℝ 2 (f k))
    (hfc : ∀ k, HasCompactSupport (f k)) (hfs : ∀ k, tsupport (f k) ⊆ Ω) (v w : F) :
    (∑ k, ∫ x, u x * fderiv ℝ (fderiv ℝ (f k)) x v w ∂μ) =
      ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => ∑ k, f k y)) x v w ∂μ := by
  have hc (k : κ) : Continuous (fun x => fderiv ℝ (fderiv ℝ (f k)) x v w) :=
    ((((hf k).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have hs (k : κ) : tsupport (fun x => fderiv ℝ (fderiv ℝ (f k)) x v w) ⊆ Ω :=
    ((tsupport_comp_subset (g := fun L : F →L[ℝ] ℝ => L w) rfl _).trans
      ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_subset ℝ))).trans (hfs k)
  have hi (k : κ) : Integrable (fun x => u x * fderiv ℝ (fderiv ℝ (f k)) x v w) μ := by
    have hcompact := (((hfc k).fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : F →L[ℝ] ℝ => L w) rfl
    exact ((hu.mul (hc k).continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans (hs k))).integrable_of_hasCompactSupport hcompact.mul_left
  have hd : fderiv ℝ (fun y => ∑ k, f k y) = fun y => ∑ k, fderiv ℝ (f k) y := by
    funext y
    exact fderiv_fun_sum (fun k _ => (hf k).differentiable (by norm_num) y)
  rw [← integral_finsetSum Finset.univ (fun k _ => hi k)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hd, fderiv_fun_sum (fun k _ =>
    ((hf k).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)]
  simp only [sum_apply, Finset.mul_sum]


/-- Locally Lipschitz viscosity subsolutions of a smooth elliptic matrix operator
satisfy its distributional inequality against actual compact nonnegative tests. -/
theorem elliptic_distribution_le_of_upper_tests
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {A : E → Matrix ι ι ℝ} {b : E → E} {c r : E → ℝ}
    (hA : ContDiffOn ℝ 2 A Ω) (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (hb : ContDiffOn ℝ 1 b Ω) (hc : LocallyLipschitzOn Ω c) (hr : LocallyLipschitzOn Ω r)
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ ψ) x (e i) (e j)) +
        fderiv ℝ ψ x (b x) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A y i j * φ y))
        x (e j) (e i) ∂μ) -
      (∑ i, ∫ x, u x * fderiv ℝ (fun y => e.repr (b y) i * φ y) x (e i) ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  classical
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  obtain ⟨S, hS, hfactor⟩ := hA.exists_mul_transpose hpos
  let L : (ι → ℝ) →L[ℝ] E := e.equivFunL.symm.toContinuousLinearMap
  let V (k : ι) (x : E) : E := L ((S x).col k)
  have hV (k : ι) : ContDiffOn ℝ 2 (V k) Ω :=
    L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i =>
      contDiffOn_pi.mp (contDiffOn_pi.mp hS i) k)
  have hind (x : E) (hx : x ∈ Ω) : LinearIndependent ℝ (fun k => V k x) :=
    (Matrix.linearIndependent_cols_iff_isUnit.mpr (hfactor x hx).1).map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.equivFunL.symm.injective)
  have hVsum (k : ι) (x : E) : V k x = ∑ i, S x i k • e i := by
    change e.equivFun.symm ((S x).col k) = _
    rw [Module.Basis.equivFun_symm_apply]
    rfl
  have hcoeff (x : E) (hx : x ∈ Ω) (i j : ι) :
      (∑ k, S x i k * S x j k) = A x i j :=
    congrArg (fun M : Matrix ι ι ℝ => M i j) (hfactor x hx).2
  have htrace (x : E) (hx : x ∈ Ω) (H : E →L[ℝ] E →L[ℝ] ℝ) :
      (∑ k, H (V k x) (V k x)) = ∑ i, ∑ j, A x i j * H (e i) (e j) := by
    have he (k : ι) : H (V k x) (V k x) =
        ∑ i, ∑ j, (S x i k * S x j k) * H (e i) (e j) := by
      rw [hVsum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hcoeff x hx]
  have hineq := distribution_le_of_upper_tests_of_locallyLipschitzOn (μ := μ) e hΩ hu hV
    hb hc hr hind (fun x hx ψ hψ hm => by
      simpa only [htrace x hx] using hsub x hx ψ hψ hm) hφ hφc hφs hφ0
  have hrepr (x : E) (k i : ι) : e.repr (V k x) i = S x i k := by
    change e.equivFun (e.equivFun.symm ((S x).col k)) i = _
    rw [e.equivFun.apply_symm_apply]
    rfl
  simp only [hrepr] at hineq
  have hdiff (i j : ι) :
      (∑ k, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => S y i k * S y j k * φ y))
        x (e j) (e i) ∂μ) =
      ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A y i j * φ y)) x (e j) (e i) ∂μ := by
    have hf (k : ι) : ContDiff ℝ 2 (fun y => S y i k * S y j k * φ y) :=
      ((((contDiffOn_pi.mp (contDiffOn_pi.mp hS i) k).mul
        (contDiffOn_pi.mp (contDiffOn_pi.mp hS j) k)).mul hφ.contDiffOn).contDiff_of_tsupport_subset
          hΩ (tsupport_mul_subset_right.trans hφs))
    have heq : (fun y => ∑ k, S y i k * S y j k * φ y) = (fun y => A y i j * φ y) := by
      funext y
      by_cases hy : y ∈ Ω
      · rw [← Finset.sum_mul, hcoeff y hy]
      · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφs h))
        simp only [hz, mul_zero, Finset.sum_const_zero]
    have h := sum_integral_fderiv_fderiv (μ := μ) hΩ hu.continuousOn hf
      (fun _ => hφc.mul_left) (fun _ => tsupport_mul_subset_right.trans hφs) (e j) (e i)
    rw [heq] at h
    exact h
  have hsum : (∑ k, ∑ i, ∑ j, ∫ x, u x *
      fderiv ℝ (fderiv ℝ (fun y => S y i k * S y j k * φ y)) x (e j) (e i) ∂μ) =
      ∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A y i j * φ y))
        x (e j) (e i) ∂μ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hdiff i j)
  rw [hsum] at hineq
  exact hineq

/-- A nonnegative density whose drift satisfies the divergence identity converts
the actual upper-test inequality into its weighted weak gradient inequality. -/
theorem elliptic_weak_le_of_upper_tests
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {A : E → Matrix ι ι ℝ} {b : E → E} {r ρ : E → ℝ}
    (hA : ContDiffOn ℝ 2 A Ω) (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (hb : ContDiffOn ℝ 1 b Ω) (hr : LocallyLipschitzOn Ω r)
    (hρ : ContDiffOn ℝ 2 ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hdiv : ∀ x ∈ Ω, ∀ j, (∑ i, fderiv ℝ (fun y => A y i j * ρ y) x (e i)) +
      e.repr (b x) j * ρ x = 0)
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ ψ) x (e i) (e j)) +
        fderiv ℝ ψ x (b x) ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    (∑ i, ∑ j, ∫ x, (A x i j * ρ x) * lineDeriv ℝ u x (e j) *
      fderiv ℝ φ x (e i) ∂μ) ≤ ∫ x, r x * (ρ x * φ x) ∂μ := by
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  have htest : ContDiff ℝ 2 (fun x => ρ x * φ x) :=
    (hρ.mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have htest0 (x : E) : 0 ≤ ρ x * φ x := by
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (hρ0 x hx) (hφ0 x)
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφs h)), mul_zero]
  have h := elliptic_distribution_le_of_upper_tests (μ := μ) e hΩ hu hA hpos hb
    (c := fun _ => 0) (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn hr
    (fun x hx ψ hψ hm => by
      simpa only [zero_mul, add_zero] using hsub x hx ψ hψ hm)
    htest hφc.mul_left (tsupport_mul_subset_right.trans hφs) htest0
  have hd := Analysis.integral_second_order_adjoint_eq_divergence (μ := μ) hΩ hu
    (A := fun i j x => A x i j * ρ x) (b := fun j x => e.repr (b x) j * ρ x)
    (fun i j => ((contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j).mul hρ)) e e
    hdiv hφ hφc hφs
  simp only [mul_assoc] at hd
  rw [hd] at h
  simpa only [zero_mul, zero_sub, neg_mul, integral_neg, ← sub_eq_add_neg,
    sub_nonpos, mul_assoc] using h

end DifferentialGeometry.Analysis.Viscosity
