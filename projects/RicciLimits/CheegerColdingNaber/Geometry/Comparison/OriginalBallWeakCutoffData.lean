/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.OriginalBallWeakCutoff

/-! Complete one-sided cutoff data on the original B2/B(3/2) geometry. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every upper test of the fixed original-ball cutoff has a uniform lower
Laplacian bound. Only the original radius-two ball carries a Ricci assumption. -/
theorem laplacian_upper_test_original_ball_cutoff_ge
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} {φ : M → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x)
    (hmax : IsLocalMax (fun y =>
      CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5) - φ y) x) :
    -(4 * CutoffProfile.derivBound *
        (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
      16 * CutoffProfile.derivBound) ≤ laplacian (LeviCivita g) g φ x := by
  let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
  let D := 4 * CutoffProfile.derivBound *
      (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + 16 * CutoffProfile.derivBound
  have hD : 0 ≤ D := by
    have := CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  have hsupp : ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x := by
    by_cases hx : x ∈ riemannianClosedBallOf g o (7 / 4)
    · exact exists_lower_original_ball_cutoff_support_of_local_ricci g hg o hq hRic hx
    · have hd : 7 / 4 < (riemannianEDistOf g o x).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num)
          (riemannianEDistOf_ne_top g o x)).mp (lt_of_not_ge hx)
      have hx0 : χ x = 0 := CutoffProfile.zero_of_two_le (by linarith)
      refine ⟨fun _ => 0, contMDiffAt_const, hx0.symm, ?_, ?_⟩
      · exact Eventually.of_forall fun y => (CutoffProfile.mem_Icc _).1
      · rw [laplacian_const]
        linarith
  obtain ⟨ψ, hψ, hψx, hψle, hlap⟩ := hsupp
  let ψ' := fun y => ψ y - (χ x - φ x)
  have hψ' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ' x := hψ.sub contMDiffAt_const
  have heq : ψ' x = φ x := by dsimp only [ψ']; rw [hψx]; ring
  have hle : ∀ᶠ y in 𝓝 x, ψ' y ≤ φ y := by
    filter_upwards [hψle, hmax] with y hy hm
    change χ y - φ y ≤ χ x - φ x at hm
    dsimp only [ψ']
    linarith
  have hb := laplacian_le_of_smooth_touching g hψ' hφ heq hle
  have hadd := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hψ
    (contMDiffAt_const (c := χ x - φ x))
  change laplacian (LeviCivita g) g ψ' x = _ at hadd
  rw [hadd, laplacian_const, sub_zero] at hb
  exact hlap.trans hb

/-- The fixed original-ball cutoff is intrinsically Lipschitz, compactly supported
in closed B(7/4), and equal to one on closed B(3/2). -/
theorem original_ball_cutoff_compact_lipschitz
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
    HasCompactSupport χ ∧ tsupport χ ⊆ riemannianClosedBallOf g o (7 / 4) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o (3 / 2)) ∧
      (∀ x y, edist (χ x) (χ y) ≤ ENNReal.ofReal (4 * CutoffProfile.derivBound) *
        riemannianEDistOf g x y) := by
  let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
  have hK := hg.closedEBall_isCompact o (7 / 4)
  have hsupp : tsupport χ ⊆ riemannianClosedBallOf g o (7 / 4) := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hd : 7 / 4 < (riemannianEDistOf g o x).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num)
        (riemannianEDistOf_ne_top g o x)).mp (lt_of_not_ge hn)
    exact hx (CutoffProfile.zero_of_two_le (by linarith))
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport χ) hsupp, hsupp,
    (fun x => CutoffProfile.mem_Icc _), ?_, ?_⟩
  · intro x hx
    have hh : (riemannianEDistOf g o x).toReal ≤ 3 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hx
    exact CutoffProfile.one_of_le_one (by linarith)
  · intro x y
    have htri₁ := riemannianEDistOf_toReal_triangle g o x y
      (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
    have htri₂ := riemannianEDistOf_toReal_triangle g o y x
      (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
    rw [riemannianEDistOf_comm g y x] at htri₂
    have hd : |(riemannianEDistOf g o x).toReal - (riemannianEDistOf g o y).toReal| ≤
        (riemannianEDistOf g x y).toReal := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl := CutoffProfile.lipschitzWith.dist_le_mul
      (4 * (riemannianEDistOf g o x).toReal - 5)
      (4 * (riemannianEDistOf g o y).toReal - 5)
    simp only [Real.dist_eq] at hl
    have hh : (4 * (riemannianEDistOf g o x).toReal - 5) -
        (4 * (riemannianEDistOf g o y).toReal - 5) =
        4 * ((riemannianEDistOf g o x).toReal - (riemannianEDistOf g o y).toReal) := by ring
    rw [hh, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hl
    have hb : |χ x - χ y| ≤ (4 * CutoffProfile.derivBound) *
        (riemannianEDistOf g x y).toReal := by
      have ht := mul_le_mul_of_nonneg_left hd CutoffProfile.derivBound_nonneg
      change |χ x - χ y| ≤ CutoffProfile.derivBound *
        (4 * |(riemannianEDistOf g o x).toReal - (riemannianEDistOf g o y).toReal|) at hl
      nlinarith only [hl, ht]
    rw [edist_dist, Real.dist_eq]
    have he := ENNReal.ofReal_le_ofReal hb
    rwa [ENNReal.ofReal_mul (mul_nonneg (by norm_num) CutoffProfile.derivBound_nonneg),
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)] at he

end DifferentialGeometry
