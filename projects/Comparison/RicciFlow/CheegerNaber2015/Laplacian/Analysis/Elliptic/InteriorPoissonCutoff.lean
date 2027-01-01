/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.AnnularPlateauExtension
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonCutoff

/-! Cutoffs from interior Poisson data and constant-height collars. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- Interior Poisson data and actual height collars give a compact smooth
cutoff. Neither continuity nor boundary values of k outside the open annulus
are assumed. The quantitative bounds depend only on dimension and the supplied
numerical collar, curvature, forcing and level separation parameters. -/
theorem exists_smooth_cutoff_of_interior_annular_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {η a b q δ : ℝ} (hη : 0 < η) (hη1 : η < 1 / 4) (hab : a < b)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    {k : M → ℝ}
    (hk : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (hbound : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → k x ∈ Icc (0 : ℝ) 1)
    (hPoisson : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      laplacian (LeviCivita g) g k x = δ)
    (hRic : ricciBoundedBelowOn g {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hinner : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioc 1 (1 + η) → b ≤ k x)
    (houter : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ico (3 / 2) 2 → k x ≤ a) :
    let D := CutoffProfile.derivBound
    let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * ((η / 16)⁻¹ ^ 2 + q ^ 2)
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o (1 + η)) ∧
      (∀ x, normGradSqFun g χ x ≤ (D / (b - a)) ^ 2 * G) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        (D / (b - a)) * δ + (D / (b - a) ^ 2) * G) := by
  let d := fun x => (riemannianEDistOf g o x).toReal
  let U := {x | d x ∈ Ioo 1 2}
  have hd : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hU : IsOpen U := isOpen_Ioo.preimage hd
  obtain ⟨ψ, hψ, hψ01, hψzero, hψone, hψd, hψdd⟩ :=
    exists_smooth_plateau_with_derivative_bounds hab
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (k x)) U :=
    hψ.contMDiff.comp_contMDiffOn hk
  obtain ⟨χ, hχ, hχ01, _, hχone, hχzero, hχeq, hχi, hχo⟩ :=
    exists_smooth_annular_plateau_extension hd (a := 1) (b := 1 + η)
      (c := 3 / 2) (e := 2) (by linarith) (by linarith) (by norm_num) hf
      (fun x _ => hψ01 (k x))
      (fun x hx => hψone (k x) (hinner x hx))
      (fun x hx => hψzero (k x) (houter x hx))
  have hK := hg.closedEBall_isCompact o (3 / 2)
  have hsupp : tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hnx
    have hx' : 3 / 2 < d x :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (riemannianEDistOf_ne_top g o x)).mp
        (lt_of_not_ge hnx)
    exact hx (hχzero x hx'.le)
  let D := CutoffProfile.derivBound
  let R := η / 16
  let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hR : 0 < R := div_pos hη (by norm_num)
  have hG : 0 ≤ G := by
    have hc := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
    dsimp only [G]
    positivity
  have hconst (x : M) (c : ℝ) (heq : χ =ᶠ[𝓝 x] (fun _ => c)) :
      normGradSqFun g χ x = 0 ∧ laplacian (LeviCivita g) g χ x = 0 := by
    have hgrad : gradFun g χ x = 0 := by
      rw [← gradient_eq_gradFun]
      apply gradientFun_eq_zero_of_mfderiv_eq_zero
      rw [heq.mfderiv_eq, mfderiv_const]
      simp
    refine ⟨?_, ?_⟩
    · rw [normGradSqFun_def, hgrad, map_zero]
    · rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hχ.contMDiffAt
        contMDiffAt_const heq, laplacian_const]
  have hest (x : M) : normGradSqFun g χ x ≤ (D / (b - a)) ^ 2 * G ∧
      |laplacian (LeviCivita g) g χ x| ≤ (D / (b - a)) * δ + (D / (b - a) ^ 2) * G := by
    by_cases hxi : d x < 1 + η / 2
    · obtain ⟨h1, h2⟩ := hconst x 1 (hχi x (by linarith))
      rw [h1, h2, abs_zero]
      constructor <;> positivity
    by_cases hxo : 7 / 4 < d x
    · obtain ⟨h1, h2⟩ := hconst x 0 (hχo x (by linarith))
      rw [h1, h2, abs_zero]
      constructor <;> positivity
    have hxU : x ∈ U := ⟨by linarith [not_lt.mp hxi], by linarith [not_lt.mp hxo]⟩
    have hsub : riemannianBallOf g x (4 * R) ⊆ U := by
      intro y hy
      have hxy : (riemannianEDistOf g x y).toReal < 4 * R :=
        ENNReal.toReal_lt_of_lt_ofReal hy
      have htri1 := riemannianEDistOf_toReal_triangle g o x y
        (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
      have htri2 := riemannianEDistOf_toReal_triangle g o y x
        (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
      rw [riemannianEDistOf_comm g y x] at htri2
      change d y ≤ d x + (riemannianEDistOf g x y).toReal at htri1
      change d x ≤ d y + (riemannianEDistOf g x y).toReal at htri2
      change 1 < d y ∧ d y < 2
      dsimp only [R] at hxy
      constructor <;> linarith [not_lt.mp hxi, not_lt.mp hxo]
    have hxball : x ∈ riemannianClosedBallOf g x R := by
      change riemannianEDistOf g x x ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]
      exact bot_le
    have heq := hχeq x hxU
    have hgrad : gradFun g χ x = gradFun g (fun y => ψ (k y)) x := by
      rw [gradFun_def, gradFun_def, heq.mfderiv_eq]
      rfl
    have he : normGradSqFun g χ x = normGradSqFun g (fun y => ψ (k y)) x := by
      simp only [normGradSqFun_def, hgrad]
    rw [he, laplacian_congr_of_eventuallyEq (LeviCivita g) g hχ.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds hxU)) heq]
    exact gradient_laplacian_comp_bounds_of_bounded_poisson g hg x hR hq hδ
      (hk.mono hsub) (fun y hy => hbound y (hsub hy))
      (fun y hy => hPoisson y (hsub hy)) (fun y hy => hRic y (hsub hy)) hxball hψ
      (hψd (k x)) (hψdd (k x))
  exact ⟨χ, hχ, hK.of_isClosed_subset (isClosed_tsupport χ) hsupp, hsupp, hχ01,
    fun x hx => hχone x (ENNReal.toReal_le_of_le_ofReal (by linarith) hx),
    fun x => (hest x).1, fun x => (hest x).2⟩
end DifferentialGeometry
