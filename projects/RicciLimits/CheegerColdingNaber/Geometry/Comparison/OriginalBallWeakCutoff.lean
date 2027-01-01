/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.DistanceCutoffViscosity

/-! A buffered weak distance cutoff adapted to the original CN balls. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem original_profile_deriv (t : ℝ) :
    deriv (fun s => CutoffProfile.value (4 * s - 5)) t =
      4 * deriv CutoffProfile.value (4 * t - 5) := by
  have hh := ((CutoffProfile.contDiff.differentiable (by simp) (4 * t - 5)).hasDerivAt.comp t
    (((hasDerivAt_id t).const_mul 4).sub_const 5)).deriv
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm, one_mul] using hh

private theorem original_profile_deriv2 (t : ℝ) :
    deriv (deriv (fun s => CutoffProfile.value (4 * s - 5))) t =
      16 * deriv (deriv CutoffProfile.value) (4 * t - 5) := by
  have hd : Differentiable ℝ (deriv CutoffProfile.value) :=
    ((CutoffProfile.contDiff.of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).deriv' (n := 1)).differentiable
      (by simp)
  have heq : deriv (fun s => CutoffProfile.value (4 * s - 5)) =
      fun s => 4 * deriv CutoffProfile.value (4 * s - 5) := funext original_profile_deriv
  rw [heq]
  have hh := (((hd (4 * t - 5)).hasDerivAt.comp t
    (((hasDerivAt_id t).const_mul 4).sub_const 5)).const_mul 4).deriv
  simp only [Function.comp_def, id_eq, mul_one] at hh
  convert hh using 1
  ring

omit [I.Boundaryless] in
private theorem original_radial_profile_laplacian
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ} {x : M} {q m : ℝ}
    (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hr : 3 / 2 ≤ ρ x)
    (hunit : g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1)
    (hlap : laplacian (LeviCivita g) g ρ x ≤ 2 * m / ρ x + m * q) :
    let ψ := fun y => CutoffProfile.value (4 * ρ y - 5)
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧
      -(4 * CutoffProfile.derivBound * (4 * m / 3 + m * q) +
        16 * CutoffProfile.derivBound) ≤ laplacian (LeviCivita g) g ψ x := by
  let Φ : ℝ → ℝ := fun s => CutoffProfile.value (4 * s - 5)
  have hΦ : ContDiff ℝ ∞ Φ :=
    CutoffProfile.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨hΦ.contMDiff.contMDiffAt.comp x hρ, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
  have hΦderiv : Differentiable ℝ (deriv Φ) :=
    ((hΦ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).deriv' (n := 1)).differentiable (by simp)
  have hh := laplacian_comp_at (LeviCivita g) g (hΦ.differentiable (by simp))
    (hΦderiv (ρ x)) hnear ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
  change _ ≤ laplacian (LeviCivita g) g (fun y => Φ (ρ y)) x
  rw [hh, hunit, mul_one]
  change _ ≤ (deriv (fun s => CutoffProfile.value (4 * s - 5)) (ρ x)) *
    laplacian (LeviCivita g) g ρ x +
    deriv (deriv (fun s => CutoffProfile.value (4 * s - 5))) (ρ x)
  rw [original_profile_deriv, original_profile_deriv2]
  have hfrac : 2 * m / ρ x ≤ 4 * m / 3 := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 2 * m by positivity)
      (show (0 : ℝ) < 3 / 2 by norm_num) hr
    convert hh using 1
    ring
  have hupper : laplacian (LeviCivita g) g ρ x ≤ 4 * m / 3 + m * q := by linarith
  have hd0 := CutoffProfile.deriv_nonpos (4 * ρ x - 5)
  have hd := neg_le_of_abs_le (CutoffProfile.abs_deriv_le_derivBound (4 * ρ x - 5))
  have hd2 := neg_le_of_abs_le (CutoffProfile.abs_deriv2_le_derivBound (4 * ρ x - 5))
  have h1 := mul_le_mul_of_nonpos_left hupper hd0
  have h2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4 * m / 3 + m * q by positivity)
  nlinarith only [h1, h2, hd2]

variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Smooth lower supports for a cutoff equal to one on B(3/2), with support in
closed B(7/4), use only the Ricci lower bound on the original B2. -/
theorem exists_lower_original_ball_cutoff_support_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o (7 / 4)) :
    let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧
      -(4 * CutoffProfile.derivBound *
          (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
        16 * CutoffProfile.derivBound) ≤ laplacian (LeviCivita g) g ψ x := by
  classical
  let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
  dsimp only
  have hdcont : Continuous (fun y => (riemannianEDistOf g o y).toReal) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o y)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hC : 0 ≤ 4 * CutoffProfile.derivBound *
      (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + 16 * CutoffProfile.derivBound := by
    have := CutoffProfile.derivBound_nonneg
    positivity
  by_cases hr : (riemannianEDistOf g o x).toReal < 3 / 2
  · have hχ : χ x = 1 := CutoffProfile.one_of_le_one (by linarith)
    refine ⟨fun _ => 1, contMDiffAt_const, hχ.symm, ?_, ?_⟩
    · filter_upwards [hdcont.continuousAt.eventually (gt_mem_nhds hr)] with y hy
      exact le_of_eq (CutoffProfile.one_of_le_one (by linarith)).symm
    · rw [laplacian_const]
      linarith
  · have hr' : 3 / 2 ≤ (riemannianEDistOf g o x).toReal := le_of_not_gt hr
    have hOx : o ≠ x := by
      intro heq
      rw [← heq, riemannianEDistOf_self, ENNReal.toReal_zero] at hr'
      norm_num at hr'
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
    have hxR : (riemannianEDist I o x).toReal < 2 := by
      have hh : (riemannianEDistOf g o x).toReal ≤ 7 / 4 :=
        ENNReal.toReal_le_of_le_ofReal (by norm_num) hx
      change (riemannianEDistOf g o x).toReal < _
      linarith
    obtain ⟨tail, _, hρ, hρx, hupper, _, _, hunit, hlap⟩ :=
      exists_calabiData_lt g hEnorm q hq (R := 2)
        (fun _ y hy v => by
          have hy' : y ∈ riemannianBallOf g o 2 := by
            change riemannianEDist I y o < ENNReal.ofReal 2 at hy
            change riemannianEDist I o y < ENNReal.ofReal 2
            rwa [riemannianEDist_comm] at hy
          simpa only [mul_neg] using hRic y hy' v) hOx hfin hxR
    let ρ := fun y =>
      tail.initialLength + Geometry.Riemannian.Exponential.branchRadius g tail.branch y
    have heq : ρ x = (riemannianEDistOf g o x).toReal := hρx
    have hrρ : 3 / 2 ≤ ρ x := by rw [heq]; exact hr'
    have hlapρ : laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ x +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
      rw [heq]
      exact hlap
    have hs := original_radial_profile_laplacian g hρ hq (Nat.cast_nonneg _) hrρ hunit hlapρ
    refine ⟨fun y => CutoffProfile.value (4 * ρ y - 5), hs.1, ?_, ?_, hs.2⟩
    · change CutoffProfile.value (4 * ρ x - 5) = _
      rw [heq]
    · filter_upwards [hupper] with y hy
      change (riemannianEDistOf g o y).toReal ≤ ρ y at hy
      exact CutoffProfile.antitone_value (by linarith)

end DifferentialGeometry
