/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ChengYauMaximum
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.DistanceCutoff

/-! Local logarithmic-energy estimates from actual distance cutoffs. -/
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
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A complete-manifold local estimate for the actual logarithmic harmonic equation,
with Ricci curvature controlled only on the buffered ball. -/
theorem normGradSq_le_on_ball_of_log_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q A : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hA0 : 0 ≤ A)
    (hA : ∀ t, deriv CutoffProfile.value t ^ 2 ≤ A * CutoffProfile.value t)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (heq : ∀ x ∈ riemannianBallOf g o (3 * R),
      ΔG g ⟨f, hf⟩ x = -normGradSqFun g f x)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R) :
    normGradSqFun g f y ≤ (Module.finrank ℝ E : ℝ) *
      (CutoffProfile.derivBound / R *
          (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
        CutoffProfile.derivBound / R ^ 2 +
        ((Module.finrank ℝ E : ℝ) + 2) * (A / R ^ 2) +
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) := by
  classical
  let χ := fun x => CutoffProfile.value ((riemannianEDistOf g o x).toReal / R)
  let e := normGradSqFun g f
  let F := fun x => χ x * e x
  let K := riemannianClosedBallOf g o (2 * R)
  let D := CutoffProfile.derivBound / R *
      (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + CutoffProfile.derivBound / R ^ 2
  have hD : 0 ≤ D := by
    have := CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  have he0 (x : M) : 0 ≤ e x := normGradSqFun_nonneg g f x
  have hχ0 (x : M) : 0 ≤ χ x := (CutoffProfile.mem_Icc _).1
  have hχ1 (x : M) : χ x ≤ 1 := (CutoffProfile.mem_Icc _).2
  have hF0 (x : M) : 0 ≤ F x := mul_nonneg (hχ0 x) (he0 x)
  have hχcont : Continuous χ := by
    apply CutoffProfile.contDiff.continuous.comp
    apply Continuous.div_const
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hFcont : Continuous F := hχcont.mul (normGradSqFun_contMDiff g hf).continuous
  have ho : o ∈ K := by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal (2 * R)
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨x, hx, hmaxK⟩ := (hg.closedEBall_isCompact o (2 * R)).exists_isMaxOn
    ⟨o, ho⟩ hFcont.continuousOn
  have hmax (z : M) : F z ≤ F x := by
    by_cases hz : z ∈ K
    · exact hmaxK hz
    · have hrz : 2 * R < (riemannianEDistOf g o z).toReal := by
        apply (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
          (riemannianEDistOf_ne_top g o z)).mp
        exact lt_of_not_ge hz
      have hz0 : χ z = 0 := CutoffProfile.zero_of_two_le ((le_div_iff₀ hR).mpr hrz.le)
      change χ z * e z ≤ _
      rw [hz0, zero_mul]
      exact hF0 x
  have hχy : χ y = 1 := CutoffProfile.one_of_le_one ((div_le_one hR).mpr
    (ENNReal.toReal_le_of_le_ofReal hR.le hy))
  have hFy : e y ≤ F x := by
    have hh := hmax y
    change χ y * e y ≤ _ at hh
    simpa only [hχy, one_mul] using hh
  change e y ≤ (Module.finrank ℝ E : ℝ) *
    (D + ((Module.finrank ℝ E : ℝ) + 2) * (A / R ^ 2) +
      2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)
  by_cases hpos : 0 < F x
  · have hχpos : 0 < χ x := (mul_pos_iff.mp hpos).resolve_right
      (fun hh => (not_lt_of_ge (hχ0 x)) hh.1) |>.1
    have hx3 : x ∈ riemannianBallOf g o (3 * R) :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 3 * R by positivity)).mpr (by linarith))
    obtain ⟨ψ, hψ, hψx, hψle, hgrad, hlap⟩ :=
      exists_lower_distance_cutoff_support_of_local_ricci g hg o hR hq hA0 hA hRic hx
    have hψmax : IsLocalMax (fun z => ψ z * e z) x := by
      filter_upwards [hψle] with z hz
      calc
        ψ z * e z ≤ χ z * e z := mul_le_mul_of_nonneg_right hz (he0 z)
        _ ≤ χ x * e x := hmax z
        _ = ψ x * e x := by rw [hψx]
    have hnear : ∀ᶠ z in 𝓝 x, ΔG g ⟨f, hf⟩ z = -normGradSqFun g f z := by
      have hopen : IsOpen (riemannianBallOf g o (3 * R)) :=
        isOpen_lt (continuous_riemannianEDist g o) continuous_const
      filter_upwards [hopen.mem_nhds hx3] with z hz
      exact heq z hz
    have hb := normGradSq_le_at_cutoff_max_of_log_harmonic g hf hψ
      (show 0 ≤ A / R ^ 2 by positivity) hD
      (show 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2 by positivity)
      (hψx.symm ▸ hχpos) (hψx.symm ▸ hχ1 x)
      (by simpa only [hψx] using hgrad) hlap hnear
      (fun v => by simpa only [mul_neg, neg_mul] using hRic x hx3 v) hψmax
    rw [hψx] at hb
    exact hFy.trans (by simpa only [mul_assoc] using hb)
  · have hFx : F x = 0 := le_antisymm (le_of_not_gt hpos) (hF0 x)
    rw [hFx] at hFy
    exact hFy.trans (by positivity)


/-- A fixed dimension-only coefficient for the squared Cheng--Yau estimate.
The cutoff profile is chosen once, independently of every manifold, radius and function. -/
def chengYauEnergyConstant (n : ℕ) : ℝ :=
  (n : ℝ) * (CutoffProfile.derivBound * (4 * ((n - 1 : ℕ) : ℝ) + 1) +
    ((n : ℝ) + 2) * Classical.choose CutoffProfile.exists_deriv_sq +
    2 * ((n - 1 : ℕ) : ℝ) + 1)

/-- The dimension-only coefficient is positive in every positive dimension. -/
theorem chengYauEnergyConstant_pos {n : ℕ} (hn : 0 < n) :
    0 < chengYauEnergyConstant n := by
  have hd := CutoffProfile.derivBound_nonneg
  have hA := (Classical.choose_spec CutoffProfile.exists_deriv_sq).1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold chengYauEnergyConstant
  positivity

private theorem cheng_yau_coefficient_bound {d m n A r q : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hn : 0 ≤ n) (hA : 0 ≤ A) :
    d * r * (2 * m * r + m * q) + d * r ^ 2 + (n + 2) * (A * r ^ 2) +
      2 * m * q ^ 2 ≤
      (d * (4 * m + 1) + (n + 2) * A + 2 * m + 1) * (r ^ 2 + q ^ 2) := by
  have hqr : q * r ≤ r ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (q - r)]
  have hcross := mul_le_mul_of_nonneg_left hqr (mul_nonneg hd hm)
  have h1 : 0 ≤ (d * m + 2 * m + 1) * r ^ 2 := by positivity
  have h2 : 0 ≤ (d * (3 * m + 1) + (n + 2) * A + 1) * q ^ 2 := by positivity
  nlinarith

/-- Uniform local squared logarithmic-gradient estimate with a coefficient
independent of the manifold, scale, curvature parameter and harmonic function. -/
theorem normGradSq_le_chengYau_of_log_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (heq : ∀ x ∈ riemannianBallOf g o (3 * R),
      ΔG g ⟨f, hf⟩ x = -normGradSqFun g f x)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R) :
    normGradSqFun g f y ≤ chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) := by
  let A := Classical.choose CutoffProfile.exists_deriv_sq
  have hA : 0 ≤ A := (Classical.choose_spec CutoffProfile.exists_deriv_sq).1
  have hAderiv : ∀ t, deriv CutoffProfile.value t ^ 2 ≤ A * CutoffProfile.value t :=
    (Classical.choose_spec CutoffProfile.exists_deriv_sq).2
  apply (normGradSq_le_on_ball_of_log_harmonic g hg o hR hq hA hAderiv hf heq hRic hy).trans
  have hc := cheng_yau_coefficient_bound CutoffProfile.derivBound_nonneg
    (Nat.cast_nonneg (Module.finrank ℝ E - 1)) (Nat.cast_nonneg (Module.finrank ℝ E))
    hA (r := R⁻¹) (q := q)
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Module.finrank ℝ E) :
    (0 : ℝ) ≤ Module.finrank ℝ E)
  simpa only [chengYauEnergyConstant, div_eq_mul_inv, inv_pow, mul_assoc, A] using hh

end DifferentialGeometry
