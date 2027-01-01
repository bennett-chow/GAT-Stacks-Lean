/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
import RicciFlow.VolumeDichotomy.IshiiContact
import RicciFlow.VolumeDichotomy.IshiiQuadraticTransport
import RicciFlow.VolumeDichotomy.IshiiSemidefinite
import RicciFlow.VolumeDichotomy.IshiiSupConvolution

/-! # Sup-convolution for a variable, possibly singular principal matrix -/
noncomputable section

open Set Filter DifferentialGeometry.Analysis.Convex DifferentialGeometry.Analysis.Viscosity
open scoped Topology ContDiff Matrix
namespace RicciFlow.VolumeDichotomy

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype ι]

/-- Transfer one upper test from a maximizing point back to the point of
evaluation. The error depends on the quadratic penalty, whose uniform decay
uses only continuity of the original function. -/
theorem ishii_upper_test_at_maximizer
    {s : Set F} (e : ι → F) {u φ : F → ℝ} (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) {x y : F} (hy : y ∈ interior s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : ContDiff ℝ ∞ φ) (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x)
    (A B : Matrix ι ι ℝ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {K L : ℝ} (W Z : F) (hW : ‖W - Z‖ ≤ L * dist x y)
    (hcoef : ∀ z : F, ‖z‖ = 1 →
      let v := fun i => inner ℝ z (e i)
      |Real.sqrt (v ⬝ᵥ (A *ᵥ v)) - Real.sqrt (v ⬝ᵥ (B *ᵥ v))| ≤ K * dist x y)
    {r : ℝ} (hsub : ∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (fun z => u z - ψ z) y →
      -(∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ ψ) y (e i) (e j)) + fderiv ℝ ψ y Z ≤ r) :
    -(∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ φ) x (e i) (e j)) + fderiv ℝ φ x W ≤
      r + ((Module.finrank ℝ F : ℝ) * K ^ 2 + L) * (dist x y ^ 2 / ε) := by
  let H := fderiv ℝ (fderiv ℝ φ) x
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨T, hT⟩ := exists_ishii_affine_transport e A B ha hb H
    (hφ2.contDiffAt.isSymmSndFDerivAt (by norm_num)) (inv_nonneg.mpr hε.le)
    (supConvolutionOn_upper_test_hessian_lower hu hε (interior_subset hy) hmax hφ2 hm) hcoef
  obtain ⟨ψ, hψ, hmψ, hD, hDD⟩ :=
    exists_affine_upper_test_of_supConvolutionOn hu hε hy hmax hφ hm T
  have h := hsub ψ hψ hmψ
  simp_rw [hDD, hD] at h
  have hgrad := fderiv_eq_of_upper_test_supConvolutionOn hu hε (interior_subset hy) hmax
    (hφ.differentiable (by simp) x) hm
  have hdrift : fderiv ℝ φ x W - fderiv ℝ φ x Z ≤ L * (dist x y ^ 2 / ε) := by
    rw [← map_sub]
    calc
      _ ≤ ‖fderiv ℝ φ x (W - Z)‖ := le_abs_self _
      _ ≤ ‖fderiv ℝ φ x‖ * ‖W - Z‖ := (fderiv ℝ φ x).le_opNorm _
      _ ≤ (ε⁻¹ * dist x y) * (L * dist x y) := by
        rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), innerSL_apply_norm,
          ← dist_eq_norm, dist_comm y x]
        exact mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  dsimp only [H] at hT
  have herr : (Module.finrank ℝ F : ℝ) * (ε⁻¹ * (K * dist x y) ^ 2) +
      L * (dist x y ^ 2 / ε) = ((Module.finrank ℝ F : ℝ) * K ^ 2 + L) *
        (dist x y ^ 2 / ε) := by ring
  linarith only [h, hT, hdrift, herr]

/-- Ishii's regularized viscosity inequality on an interior patch, with
arbitrarily small uniform error and a continuous right-hand side. -/
theorem eventually_ishii_upper_tests_supConvolutionOn
    {O s U : Set F} (hO : IsOpen O) (hs : IsCompact s) (hsO : s ⊆ O)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ∀ x ∈ U, Metric.closedBall x ρ ⊆ interior s)
    (e : ι → F) (he : ∀ i, ‖e i‖ ≤ 1)
    (A : F → Matrix ι ι ℝ) (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A x i j) O)
    (hp : ∀ x ∈ O, (A x).PosSemidef) (W : F → F) (hW : ContDiffOn ℝ 1 W O)
    (u r : F → ℝ) (hu : ContinuousOn u s) (hr : ContinuousOn r s)
    (hsub : ∀ y ∈ interior s, ∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ →
      IsLocalMax (fun z => u z - ψ z) y →
      -(∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ ψ) y (e i) (e j)) + fderiv ℝ ψ y (W y) ≤ r y)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ φ : F → ℝ, ContDiff ℝ ∞ φ →
      IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x →
      -(∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ φ) x (e i) (e j)) + fderiv ℝ φ x (W x) ≤
        r x + η := by
  obtain ⟨K, hK, hcoef⟩ := exists_lipschitzOn_sqrt_principal_quadratic hO hs hsO A hA hp
  obtain ⟨L, hLip⟩ :=
    ((hW.locallyLipschitzOn_of_isOpen hO).mono hsO).exists_lipschitzOnWith_of_compact hs
  let C := (Module.finrank ℝ F : ℝ) * K ^ 2 + L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hr) (η / 2) (half_pos hη)
  have hden : 0 < 4 * (C + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_supConvolutionOn_maximizer_estimates hs hu
    (lt_min hρ hδ) (div_pos hη hden)] with ε hε hest x hx φ hφ hm
  have hε' : 0 < ε := hε
  have hxs := interior_subset (hball x hx (Metric.mem_closedBall_self hρ.le))
  obtain ⟨y, hy, hmax⟩ := exists_supConvolutionOn_eq_of_isCompact hs ⟨x, hxs⟩
    hu.upperSemicontinuousOn ε x
  obtain ⟨hd, hpen, _⟩ := hest x hxs y hy hmax
  have hyi := hball x hx (show y ∈ Metric.closedBall x ρ by
    rw [Metric.mem_closedBall, dist_comm]; exact (hd.trans_le (min_le_left _ _)).le)
  have hdir (z : F) (hz : ‖z‖ = 1) (i : ι) : |inner ℝ z (e i)| ≤ 1 := by
    simpa only [hz, one_mul, mul_one] using (abs_real_inner_le_norm z (e i)).trans
      (mul_le_mul_of_nonneg_left (he i) (norm_nonneg z))
  have h := ishii_upper_test_at_maximizer e (hs.bddAbove_image hu) hε' hyi hmax hφ hm
    (A x) (A y) (hp x (hsO hxs)) (hp y (hsO hy)) (W x) (W y)
    (by simpa only [← dist_eq_norm] using hLip.dist_le_mul x hxs y hy)
    (fun z hz => by
      simpa only [← dist_eq_norm] using hcoef _ (hdir z hz) y hy x hxs) (hsub y hyi)
  have hdiff : r y - r x < η / 2 := by
    have hh := hmod y hy x hxs (dist_comm x y ▸ hd.trans_le (min_le_right _ _))
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hh)
  have hsmall := (lt_div_iff₀ hden).mp hpen
  have hpos : 0 ≤ dist x y ^ 2 / (2 * ε) := by positivity
  have heq : dist x y ^ 2 / ε = 2 * (dist x y ^ 2 / (2 * ε)) := by ring
  change _ ≤ r y + C * (dist x y ^ 2 / ε) at h
  rw [heq] at h
  linarith only [h, hdiff, hsmall, hpos]

end RicciFlow.VolumeDichotomy
