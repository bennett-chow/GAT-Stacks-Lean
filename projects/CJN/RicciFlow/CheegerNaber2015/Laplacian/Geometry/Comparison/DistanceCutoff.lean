/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

/-! Lower smooth supports for actual radial cutoffs under local Ricci bounds. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem scaled_profile_deriv {R : ℝ} (t : ℝ) :
    deriv (fun s => CutoffProfile.value (s / R)) t = deriv CutoffProfile.value (t / R) / R := by
  have hh := ((CutoffProfile.contDiff.differentiable (by simp) (t / R)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const R)).deriv
  simpa only [Function.comp_def, id_eq, one_div, one_mul, div_eq_mul_inv] using hh

private theorem scaled_profile_deriv2 {R : ℝ} (t : ℝ) :
    deriv (deriv (fun s => CutoffProfile.value (s / R))) t =
      deriv (deriv CutoffProfile.value) (t / R) / R ^ 2 := by
  have hderiv : Differentiable ℝ (deriv CutoffProfile.value) :=
    ((CutoffProfile.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable
      (by simp)
  have heq : deriv (fun s => CutoffProfile.value (s / R)) =
      fun s => deriv CutoffProfile.value (s / R) / R := funext scaled_profile_deriv
  rw [heq]
  have hh := (((hderiv (t / R)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const R)).div_const R).deriv
  simp only [Function.comp_def, id_eq, one_div] at hh
  convert hh using 1
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem radial_profile_estimates
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ} {x : M} {R q A m : ℝ}
    (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x) (hR : 0 < R) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hr : R ≤ ρ x)
    (hunit : g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1)
    (hlap : laplacian (LeviCivita g) g ρ x ≤ 2 * m / ρ x + m * q)
    (hA : ∀ t, deriv CutoffProfile.value t ^ 2 ≤ A * CutoffProfile.value t) :
    let ψ := fun y => CutoffProfile.value (ρ y / R)
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧
    normGradSqFun g ψ x ≤ A / R ^ 2 * ψ x ∧
    -(CutoffProfile.derivBound / R * (2 * m / R + m * q) +
      CutoffProfile.derivBound / R ^ 2) ≤ laplacian (LeviCivita g) g ψ x := by
  let Φ : ℝ → ℝ := fun s => CutoffProfile.value (s / R)
  have hΦ : ContDiff ℝ ∞ Φ := CutoffProfile.contDiff.comp (contDiff_id.div_const R)
  have hsmooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Φ (ρ y)) x :=
    hΦ.contMDiff.contMDiffAt.comp x hρ
  refine ⟨hsmooth, ?_, ?_⟩
  · have hgrad := gradientFun_comp g (hΦ.differentiable (by simp) (ρ x))
      (hρ.mdifferentiableAt (by simp))
    change normGradSqFun g (fun y => Φ (ρ y)) x ≤ _
    rw [normGradSqFun_def, ← gradient_eq_gradFun, hgrad]
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hunit, mul_one]
    rw [show deriv Φ (ρ x) = deriv CutoffProfile.value (ρ x / R) / R from scaled_profile_deriv _]
    have hh := div_le_div_of_nonneg_right (hA (ρ x / R)) (sq_nonneg R)
    simpa only [div_pow, mul_div_right_comm] using hh
  · have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hΦderiv : Differentiable ℝ (deriv Φ) :=
      ((hΦ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
    have hh := laplacian_comp_at (LeviCivita g) g (hΦ.differentiable (by simp))
      (hΦderiv (ρ x)) hnear ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
    change _ ≤ laplacian (LeviCivita g) g (fun y => Φ (ρ y)) x
    rw [hh, hunit, mul_one]
    change _ ≤ deriv (fun s => CutoffProfile.value (s / R)) (ρ x) *
      laplacian (LeviCivita g) g ρ x +
      deriv (deriv (fun s => CutoffProfile.value (s / R))) (ρ x)
    rw [scaled_profile_deriv, scaled_profile_deriv2]
    have hfrac : 2 * m / ρ x ≤ 2 * m / R :=
      div_le_div_of_nonneg_left (show 0 ≤ 2 * m by positivity) hR hr
    have hupper : laplacian (LeviCivita g) g ρ x ≤ 2 * m / R + m * q := by
      linarith
    have hd0 : deriv CutoffProfile.value (ρ x / R) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (CutoffProfile.deriv_nonpos _) hR.le
    have hd : -(CutoffProfile.derivBound / R) ≤ deriv CutoffProfile.value (ρ x / R) / R := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right
        (neg_le_of_abs_le (CutoffProfile.abs_deriv_le_derivBound _)) hR.le
    have hd2 : -(CutoffProfile.derivBound / R ^ 2) ≤
        deriv (deriv CutoffProfile.value) (ρ x / R) / R ^ 2 := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_of_abs_le (CutoffProfile.abs_deriv2_le_derivBound _))
        (sq_nonneg R)
    have h1 := mul_le_mul_of_nonpos_left hupper hd0
    have h2 := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ 2 * m / R + m * q by positivity)
    linarith


variable [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual radial cutoff has smooth lower supports with uniform gradient
and lower-Laplacian control, using Ricci curvature only on the buffered ball. -/
theorem exists_lower_distance_cutoff_support_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q A : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hA0 : 0 ≤ A)
    (hA : ∀ t, deriv CutoffProfile.value t ^ 2 ≤ A * CutoffProfile.value t)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o (2 * R)) :
    let χ := fun y => CutoffProfile.value ((riemannianEDistOf g o y).toReal / R)
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ normGradSqFun g ψ x ≤ A / R ^ 2 * χ x ∧
      -(CutoffProfile.derivBound / R *
          (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
        CutoffProfile.derivBound / R ^ 2) ≤ laplacian (LeviCivita g) g ψ x := by
  classical
  let χ := fun y => CutoffProfile.value ((riemannianEDistOf g o y).toReal / R)
  dsimp only
  have hdcont : Continuous (fun y => (riemannianEDistOf g o y).toReal) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o y)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hC : 0 ≤ CutoffProfile.derivBound / R *
      (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + CutoffProfile.derivBound / R ^ 2 := by
    have := CutoffProfile.derivBound_nonneg
    positivity
  by_cases hr : (riemannianEDistOf g o x).toReal < R
  · have hχ : χ x = 1 := CutoffProfile.one_of_le_one ((div_lt_one hR).mpr hr).le
    refine ⟨fun _ => 1, contMDiffAt_const, hχ.symm, ?_, ?_, ?_⟩
    · filter_upwards [hdcont.continuousAt.eventually (gt_mem_nhds hr)] with y hy
      exact le_of_eq (CutoffProfile.one_of_le_one ((div_lt_one hR).mpr hy).le).symm
    · rw [normGradSqFun_def, ← gradient_eq_gradFun, gradientFun_const, map_zero]
      change 0 ≤ A / R ^ 2 * χ x
      rw [hχ]
      positivity
    · rw [laplacian_const]
      linarith
  · have hr' : R ≤ (riemannianEDistOf g o x).toReal := le_of_not_gt hr
    have hOx : o ≠ x := by
      intro heq
      rw [← heq, riemannianEDistOf_self, ENNReal.toReal_zero] at hr'
      linarith
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
    let : CompleteSpace M := hg.complete
    have hEnorm : IsMetricNorm (I := I) g :=
      fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
    have hfin : riemannianEDist I o x ≠ ⊤ := riemannianEDistOf_ne_top g o x
    have hxR : (riemannianEDist I o x).toReal < 3 * R := by
      have hh : (riemannianEDistOf g o x).toReal ≤ 2 * R :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hx
      change (riemannianEDistOf g o x).toReal < _
      linarith
    obtain ⟨tail, _, hρ, hρx, hupper, _, _, hunit, hlap⟩ :=
      exists_calabiData_lt g hEnorm q hq (R := 3 * R)
        (fun _ y hy v => by
          have hy' : y ∈ riemannianBallOf g o (3 * R) := by
            change riemannianEDist I y o < ENNReal.ofReal (3 * R) at hy
            change riemannianEDist I o y < ENNReal.ofReal (3 * R)
            rwa [riemannianEDist_comm] at hy
          simpa only [mul_neg] using hRic y hy' v) hOx hfin hxR
    let ρ := fun y =>
      tail.initialLength + Geometry.Riemannian.Exponential.branchRadius g tail.branch y
    have heq : ρ x = (riemannianEDistOf g o x).toReal := hρx
    have hrρ : R ≤ ρ x := by rw [heq]; exact hr'
    have hlapρ : laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ x +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
      rw [heq]
      exact hlap
    have hs := radial_profile_estimates g (ρ := ρ) hρ hR hq (Nat.cast_nonneg _) hrρ
      hunit hlapρ hA
    refine ⟨fun y => CutoffProfile.value (ρ y / R), hs.1, ?_, ?_, ?_, hs.2.2⟩
    · change CutoffProfile.value (ρ x / R) = _
      rw [heq]
    · filter_upwards [hupper] with y hy
      exact CutoffProfile.antitone_value (div_le_div_of_nonneg_right hy hR.le)
    · simpa only [heq] using hs.2.1

end DifferentialGeometry
