/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An explicit relative-error cutoff profile

Square the nonnegative quintic stem `1 - 10 z^3 + 15 z^4 - 6 z^5` on `0 ≤ z ≤ 1`,
extending it by one on the left and zero on the right, and shift the transition
to `[1,2]`. Matching derivatives through order two give a global `C²` profile.
Its squared derivative is at most `225/16` times its value; its second derivative
is at least `-30` times its value. Its square root is `15/8`-Lipschitz.

The final existence theorem uses the common constant `40`. All estimates include
the zero set and both junctions, without division by the profile. The construction
is `C²`, not `C∞`; this is the regularity needed by the relative-profile composition
and weak parabolic pairing. No convolution or mollifier is used.
-/

set_option autoImplicit false
noncomputable section
open Filter Set DifferentialGeometry.Analysis.Calculus.SmoothExtension
open scoped ContDiff Topology NNReal
namespace RicciFlow.Analysis.Cutoff

private def paste (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then f x else g x

private theorem paste_hasDerivAt {f g F G : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, HasDerivAt f (F x) x) (hg : ∀ x, HasDerivAt g (G x) x)
    (hval : f c = g c) (hder : F c = G c) (x : ℝ) :
    HasDerivAt (paste c f g) (paste c F G x) x := by
  rcases lt_trichotomy x c with hx | rfl | hx
  · rw [paste, ite_eq_left hx.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left hy.le
  · rw [paste, ite_eq_left le_rfl]
    exact hasDerivAt_ite_of_one_sided_derivatives hval (hf x).hasDerivWithinAt
        (hder.symm ▸ (hg x).hasDerivWithinAt)
  · rw [paste, ite_eq_right hx.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_right hy.not_ge

private theorem paste_continuous {f g : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : f c = g c) :
    Continuous (paste c f g) := by
  change Continuous ((Iic c).piecewise f g)
  apply Continuous.piecewise ?_ hf hg
  intro x hx
  have hx' : x = c := by simpa only [frontier_Iic, mem_singleton_iff] using hx
  simpa only [hx'] using he

private theorem paste_contDiff_two {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : f c = g c) (hder : deriv f c = deriv g c)
    (hder2 : deriv (deriv f) c = deriv (deriv g) c) :
    ContDiff ℝ 2 (paste c f g) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg2 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hD := paste_hasDerivAt (fun x => (hf1 x).hasDerivAt)
    (fun x => (hg1 x).hasDerivAt) hval hder
  have hDD := paste_hasDerivAt
    (fun x => (hf2.differentiable (by norm_num) x).hasDerivAt)
    (fun x => (hg2.differentiable (by norm_num) x).hasDerivAt) hder hder2
  have heD : deriv (paste c f g) = paste c (deriv f) (deriv g) :=
    funext fun x => (hD x).deriv
  have heDD : deriv (paste c (deriv f) (deriv g)) =
      paste c (deriv (deriv f)) (deriv (deriv g)) :=
    funext fun x => (hDD x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hD x).differentiableAt, by norm_num, ?_⟩
  rw [heD, contDiff_one_iff_deriv]
  refine ⟨fun x => (hDD x).differentiableAt, ?_⟩
  rw [heDD]
  exact paste_continuous hf2.continuous_deriv_one hg2.continuous_deriv_one hder2

private def poly (z : ℝ) : ℝ := 1 - 10 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5
private def polyD (z : ℝ) : ℝ := -30 * z ^ 2 * (1 - z) ^ 2
private def polyDD (z : ℝ) : ℝ := -60 * z * (1 - z) * (1 - 2 * z)

private theorem poly_contDiff : ContDiff ℝ ∞ poly := by unfold poly; fun_prop
private theorem poly_hasDerivAt (z : ℝ) : HasDerivAt poly (polyD z) z := by
  convert (((hasDerivAt_const z (1 : ℝ)).sub (((hasDerivAt_id z).pow 3).const_mul 10)).add
    (((hasDerivAt_id z).pow 4).const_mul 15)).sub
      (((hasDerivAt_id z).pow 5).const_mul 6) using 1
  · funext y
    dsimp [poly]
  · dsimp [polyD]
    ring
private theorem polyD_hasDerivAt (z : ℝ) : HasDerivAt polyD (polyDD z) z := by
  convert ((((hasDerivAt_id z).pow 2).const_mul (-30)).mul
    (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow 2)) using 1
  · funext y
    dsimp [polyD]
  · dsimp [polyDD]
    ring
private theorem deriv_poly : deriv poly = polyD := funext fun z => (poly_hasDerivAt z).deriv
private theorem deriv_polyD : deriv polyD = polyDD := funext fun z => (polyD_hasDerivAt z).deriv

private def base : ℝ → ℝ := paste 0 (fun _ => 1) (paste 1 poly (fun _ => 0))
private def baseD : ℝ → ℝ := paste 0 (fun _ => 0) (paste 1 polyD (fun _ => 0))
private def baseDD : ℝ → ℝ := paste 0 (fun _ => 0) (paste 1 polyDD (fun _ => 0))

private theorem base_hasDerivAt (z : ℝ) : HasDerivAt base (baseD z) z := by
  apply paste_hasDerivAt (fun x => hasDerivAt_const x 1)
    (paste_hasDerivAt poly_hasDerivAt (fun x => hasDerivAt_const x 0) ?_ ?_) ?_ ?_ z
  all_goals norm_num [poly, polyD, paste]
private theorem baseD_hasDerivAt (z : ℝ) : HasDerivAt baseD (baseDD z) z := by
  apply paste_hasDerivAt (fun x => hasDerivAt_const x 0)
    (paste_hasDerivAt polyD_hasDerivAt (fun x => hasDerivAt_const x 0) ?_ ?_) ?_ ?_ z
  all_goals norm_num [polyD, polyDD, paste]
private theorem deriv_base : deriv base = baseD := funext fun z => (base_hasDerivAt z).deriv
private theorem deriv_baseD : deriv baseD = baseDD := funext fun z => (baseD_hasDerivAt z).deriv

private theorem base_contDiff : ContDiff ℝ 2 base := by
  have hpasteD : deriv (paste 1 poly (fun _ => 0)) = paste 1 polyD (fun _ => 0) :=
    funext fun z => (paste_hasDerivAt poly_hasDerivAt (fun x => hasDerivAt_const x 0)
      (by norm_num [poly]) (by norm_num [polyD]) z).deriv
  have hpasteDD : deriv (paste 1 polyD (fun _ => 0)) = paste 1 polyDD (fun _ => 0) :=
    funext fun z => (paste_hasDerivAt polyD_hasDerivAt (fun x => hasDerivAt_const x 0)
      (by norm_num [polyD]) (by norm_num [polyDD]) z).deriv
  apply paste_contDiff_two contDiff_const
    (paste_contDiff_two (poly_contDiff.of_le (by simp)) contDiff_const ?_ ?_ ?_)
  all_goals try simp only [hpasteD, hpasteDD, deriv_poly, deriv_polyD, deriv_const']
  all_goals norm_num [poly, polyD, polyDD, paste]

private theorem base_one {z : ℝ} (hz : z ≤ 0) : base z = 1 := by
  simp only [base, paste, ite_eq_left hz]
private theorem base_zero {z : ℝ} (hz : 1 ≤ z) : base z = 0 := by
  by_cases hz1 : z ≤ 1
  · have he : z = 1 := le_antisymm hz1 hz
    subst z
    norm_num [base, paste, poly]
  · have hz0 : ¬z ≤ 0 := by linarith
    simp only [base, paste, ite_eq_right hz0, ite_eq_right hz1]
private theorem baseD_one_side {z : ℝ} (hz : z ≤ 0) : baseD z = 0 := by
  simp only [baseD, paste, ite_eq_left hz]
private theorem baseDD_one_side {z : ℝ} (hz : z ≤ 0) : baseDD z = 0 := by
  simp only [baseDD, paste, ite_eq_left hz]
private theorem baseD_zero_side {z : ℝ} (hz : 1 ≤ z) : baseD z = 0 := by
  by_cases hz1 : z ≤ 1
  · have he : z = 1 := le_antisymm hz1 hz
    subst z
    norm_num [baseD, paste, polyD]
  · have hz0 : ¬z ≤ 0 := by linarith
    simp only [baseD, paste, ite_eq_right hz0, ite_eq_right hz1]
private theorem baseDD_zero_side {z : ℝ} (hz : 1 ≤ z) : baseDD z = 0 := by
  by_cases hz1 : z ≤ 1
  · have he : z = 1 := le_antisymm hz1 hz
    subst z
    norm_num [baseDD, paste, polyDD]
  · have hz0 : ¬z ≤ 0 := by linarith
    simp only [baseDD, paste, ite_eq_right hz0, ite_eq_right hz1]

private theorem polyD_nonpos (z : ℝ) : polyD z ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-30 : ℝ) ≤ 0) (sq_nonneg z))
    (sq_nonneg (1 - z))
private theorem base_antitone : Antitone base := by
  apply antitone_of_deriv_nonpos (fun z => (base_hasDerivAt z).differentiableAt)
  intro z
  rw [deriv_base]
  unfold baseD paste
  split_ifs <;> first | exact le_rfl | exact polyD_nonpos z
private theorem base_range (z : ℝ) : base z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz0 : z ≤ 0
  · rw [base_one hz0]
    exact ⟨zero_le_one, le_rfl⟩
  by_cases hz1 : 1 ≤ z
  · rw [base_zero hz1]
    exact ⟨le_rfl, zero_le_one⟩
  have h0 := base_antitone (le_of_not_ge hz0)
  have h1 := base_antitone (le_of_not_ge hz1)
  rw [base_one le_rfl] at h0
  rw [base_zero le_rfl] at h1
  exact ⟨h1, h0⟩

private theorem polyD_abs_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |polyD z| ≤ 15 / 8 := by
  have hq0 : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  have hq1 : z * (1 - z) ≤ 1 / 4 := by nlinarith only [sq_nonneg (z - 1 / 2)]
  have hsq : (z * (1 - z)) ^ 2 ≤ 1 / 16 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ 1 / 4 + z * (1 - z) by linarith)]
  rw [abs_of_nonpos (polyD_nonpos z)]
  dsimp only [polyD]
  nlinarith only [hsq]
private theorem baseD_abs_bound (z : ℝ) : |baseD z| ≤ 15 / 8 := by
  unfold baseD paste
  split_ifs with hz0 hz1
  · norm_num
  · exact polyD_abs_bound (le_of_not_ge hz0) hz1
  · norm_num

private theorem polyDD_lower_left {z : ℝ} (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    -15 / 2 ≤ polyDD z := by
  have ha : 0 ≤ z * (1 - 2 * z) := mul_nonneg hz0 (by linarith)
  have ha' : z * (1 - 2 * z) ≤ 1 / 8 := by
    nlinarith only [sq_nonneg (z - 1 / 4)]
  have hp : z * (1 - 2 * z) * (1 - z) ≤ 1 / 8 :=
    (mul_le_of_le_one_right ha (by linarith)).trans ha'
  dsimp only [polyDD]
  nlinarith only [hp]
private theorem polyDD_nonneg_right {z : ℝ} (hzhalf : 1 / 2 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ polyDD z := by
  have h := mul_nonneg (mul_nonneg (by linarith : 0 ≤ z) (sub_nonneg.mpr hz1))
    (by linarith : 0 ≤ 2 * z - 1)
  dsimp only [polyDD]
  nlinarith only [h]

private theorem base_relative_second (z : ℝ) :
    -30 * base z ^ 2 ≤ 2 * (baseD z) ^ 2 + 2 * base z * baseDD z := by
  by_cases hz0 : z ≤ 0
  · rw [base_one hz0, baseD_one_side hz0, baseDD_one_side hz0]
    norm_num
  by_cases hz1 : 1 ≤ z
  · rw [base_zero hz1, baseD_zero_side hz1, baseDD_zero_side hz1]
    norm_num
  have hDD : baseDD z = polyDD z := by
    simp only [baseDD, paste, ite_eq_right hz0, ite_eq_left (le_of_not_ge hz1)]
  have hb0 := (base_range z).1
  by_cases hhalf : z ≤ 1 / 2
  · have hbhalf : 1 / 2 ≤ base z := by
      have h := base_antitone hhalf
      norm_num [base, paste, poly] at h
      exact h
    have hDDlow : -15 / 2 ≤ baseDD z := by
      rw [hDD]
      exact polyDD_lower_left (le_of_not_ge hz0) hhalf
    have hprod := mul_le_mul_of_nonneg_left hDDlow
      (show 0 ≤ 2 * base z from mul_nonneg (by norm_num) hb0)
    nlinarith only [hprod, sq_nonneg (baseD z),
      mul_nonneg hb0 (show 0 ≤ 2 * base z - 1 by linarith)]
  · have hDDpos : 0 ≤ baseDD z := by
      rw [hDD]
      exact polyDD_nonneg_right (le_of_not_ge hhalf) (le_of_not_ge hz1)
    nlinarith only [sq_nonneg (baseD z), sq_nonneg (base z), mul_nonneg hb0 hDDpos]

/-- The nonnegative quintic stem, constant on both sides of `[1,2]`. -/
private def quinticStem (s : ℝ) : ℝ := base (s - 1)

/-- A `C²` cutoff with relative derivative bounds and an explicit Lipschitz square root. -/
def quinticProfile (s : ℝ) : ℝ := quinticStem s ^ 2

private theorem stem_hasDerivAt (s : ℝ) :
    HasDerivAt quinticStem (baseD (s - 1)) s := by
  change HasDerivAt (fun x => base (x - 1)) (baseD (s - 1)) s
  simpa only [Function.comp_def, id_eq, mul_one] using
    (base_hasDerivAt (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
private theorem stemD_hasDerivAt (s : ℝ) :
    HasDerivAt (fun s => baseD (s - 1)) (baseDD (s - 1)) s := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (baseD_hasDerivAt (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
private theorem profile_hasDerivAt (s : ℝ) :
    HasDerivAt quinticProfile (2 * quinticStem s * baseD (s - 1)) s := by
  change HasDerivAt (quinticStem ^ 2) (2 * quinticStem s * baseD (s - 1)) s
  simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
    (stem_hasDerivAt s).pow 2
private theorem deriv_profile : deriv quinticProfile =
    fun s => 2 * quinticStem s * baseD (s - 1) :=
  funext fun s => (profile_hasDerivAt s).deriv
private theorem deriv_deriv_profile (s : ℝ) : deriv (deriv quinticProfile) s =
    2 * baseD (s - 1) ^ 2 + 2 * quinticStem s * baseDD (s - 1) := by
  rw [deriv_profile]
  convert (((stem_hasDerivAt s).const_mul 2).mul (stemD_hasDerivAt s)).deriv using 1
  ring

/-- Both junctions have matching derivatives through order two. -/
theorem quinticProfile_contDiff : ContDiff ℝ 2 quinticProfile :=
  (base_contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

/-- The quintic cutoff takes values in the closed unit interval. -/
theorem quinticProfile_mem_Icc (s : ℝ) : quinticProfile s ∈ Icc (0 : ℝ) 1 := by
  have h := base_range (s - 1)
  change base (s - 1) ^ 2 ∈ Icc (0 : ℝ) 1
  exact ⟨sq_nonneg _, by nlinarith only [h.1, h.2]⟩

/-- The same profile decreases throughout the transition interval. -/
theorem quinticProfile_antitone : Antitone quinticProfile := by
  intro x y hxy
  have h := base_antitone (sub_le_sub_right hxy 1)
  have hy := (base_range (y - 1)).1
  change base (y - 1) ^ 2 ≤ base (x - 1) ^ 2
  nlinarith only [h, hy]

/-- The inner constant region includes its endpoint. -/
theorem quinticProfile_eq_one {s : ℝ} (hs : s ≤ 1) : quinticProfile s = 1 := by
  simp only [quinticProfile, quinticStem, base_one (sub_nonpos.mpr hs), one_pow]

/-- The outer zero region includes its endpoint. -/
theorem quinticProfile_eq_zero {s : ℝ} (hs : 2 ≤ s) : quinticProfile s = 0 := by
  change base (s - 1) ^ 2 = 0
  rw [base_zero (show 1 ≤ s - 1 by linarith)]
  norm_num

/-- The squared derivative is bounded relatively, including where the cutoff vanishes. -/
theorem quinticProfile_deriv_sq_le (s : ℝ) :
    deriv quinticProfile s ^ 2 ≤ (225 / 16) * quinticProfile s := by
  have hD := baseD_abs_bound (s - 1)
  have hD' : baseD (s - 1) ^ 2 ≤ 225 / 64 := by
    rcases abs_le.mp hD with ⟨hl, hu⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 15 / 8 + baseD (s - 1) by linarith)]
  have hm := mul_le_mul_of_nonneg_left hD' (sq_nonneg (quinticStem s))
  rw [deriv_profile]
  dsimp only [quinticProfile]
  nlinarith only [hm]

/-- The second derivative has a relative lower bound; no division by the cutoff is used. -/
theorem quinticProfile_second_deriv_ge (s : ℝ) :
    -30 * quinticProfile s ≤ deriv (deriv quinticProfile) s := by
  rw [deriv_deriv_profile]
  exact base_relative_second (s - 1)

/-- The square root is the explicit nonnegative stem and is globally `15/8`-Lipschitz. -/
theorem quinticProfile_sqrt_lipschitz :
    LipschitzWith (15 / 8 : ℝ≥0) (fun s => Real.sqrt (quinticProfile s)) := by
  have he : (fun s => Real.sqrt (quinticProfile s)) = quinticStem := by
    funext s
    exact Real.sqrt_sq (base_range (s - 1)).1
  rw [he]
  apply lipschitzWith_of_nnnorm_deriv_le (fun s => (stem_hasDerivAt s).differentiableAt)
  intro s
  change ‖deriv quinticStem s‖ ≤ ((15 / 8 : ℝ≥0) : ℝ)
  simpa only [(stem_hasDerivAt s).deriv, Real.norm_eq_abs, NNReal.coe_div,
    NNReal.coe_ofNat] using baseD_abs_bound (s - 1)

/-- A single explicit `C²` profile supplies all geometric-cutoff and square-root bounds,
with the common constant `40` used in the pseudolocality blueprint. -/
theorem exists_relative_cutoff_profile :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ Antitone φ ∧
      (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ 1, φ s = 1) ∧ (∀ s, 2 ≤ s → φ s = 0) ∧
      (∀ s, deriv φ s ^ 2 ≤ 40 * φ s) ∧
      (∀ s, -40 * φ s ≤ deriv (deriv φ) s) ∧
      LipschitzWith (15 / 8 : ℝ≥0) (fun s => Real.sqrt (φ s)) := by
  refine ⟨quinticProfile, quinticProfile_contDiff, quinticProfile_antitone,
    quinticProfile_mem_Icc, fun _ => quinticProfile_eq_one,
    fun _ => quinticProfile_eq_zero, ?_, ?_, quinticProfile_sqrt_lipschitz⟩
  · intro s
    nlinarith only [quinticProfile_deriv_sq_le s, (quinticProfile_mem_Icc s).1]
  · intro s
    linarith only [quinticProfile_second_deriv_ge s, (quinticProfile_mem_Icc s).1]

end RicciFlow.Analysis.Cutoff
