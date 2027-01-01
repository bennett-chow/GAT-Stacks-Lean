/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PowerSolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeakRotation

/-! # Harmonic replacement of an approximate rotation with a decaying error -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

omit [SigmaCompactSpace M] in
/-- A power bound only on the high potential levels suffices for the global
shifted-power hypothesis of the smooth solver. -/
theorem PowerSource.shifted_forcing_of_tail (Q : PowerSource f)
    (h : PositiveSolitonChart g f) {a e t B : ℝ} (ha : 0 < a) (he : 0 < e)
    (hQ : ∀ x, t ≤ f x → Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (f x) ^ (-e - 1)) :
    ∃ D > 0, ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ D * (a+f x) ^ (-e - 1) := by
  let F := fun x => Real.sqrt (g.inner x (Q x) (Q x))
  let q := e+1
  have hq : 0 < q := by dsimp [q]; linarith
  have hf (x : M) : 0 < a+f x := add_pos_of_pos_of_nonneg ha (h.potential_nonneg x)
  have hcont : Continuous (fun x => F x * (a+f x)^q) :=
    (vectorPairing g Q.field Q.field).contMDiff.continuous.sqrt.mul
      ((continuous_const.add f.contMDiff.continuous).rpow_const (fun x => Or.inl (hf x).ne'))
  obtain ⟨K, hK, hz⟩ := Q.compactBelow (max a t)
  obtain ⟨D, hD⟩ := hK.bddAbove_image hcont.continuousOn
  let d := max 1 (max D (B * (2:ℝ)^q))
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨d, hd, fun x => ?_⟩
  have hpow : -e-1 = -q := by dsimp [q]; ring
  rw [hpow, Real.rpow_neg (hf x).le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (hf x) q)).mpr
  by_cases hx : f x ≤ max a t
  · by_cases hm : x ∈ K
    · exact (hD ⟨x, hm, rfl⟩).trans ((le_max_left D _).trans (le_max_right _ _))
    · have hzero : Q x = 0 := hz x hx hm
      change Real.sqrt (g.inner x (Q x) (Q x)) * _ ≤ d
      simp only [hzero, map_zero, Real.sqrt_zero, zero_mul]
      exact hd.le
  · have hax : a ≤ f x := (le_max_left _ _).trans (le_of_not_ge hx)
    have htx : t ≤ f x := (le_max_right _ _).trans (le_of_not_ge hx)
    have hpos := ha.trans_le hax
    have h0 := hQ x htx
    rw [hpow, Real.rpow_neg hpos.le, ← div_eq_mul_inv] at h0
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hpos q)).mp h0
    have h2 := Real.rpow_le_rpow (hf x).le (by linarith : a + f x ≤ 2 * f x) hq.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le] at h2
    change F x * (a+f x)^q ≤ d
    calc F x * (a+f x)^q ≤ F x * (2^q * (f x)^q) :=
           mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
         _ = (F x * (f x)^q) * 2^q := by ring
         _ ≤ B * 2^q := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)
         _ ≤ d := (le_max_right D _).trans (le_max_right _ _)

/-- A power bound only on the high potential levels suffices for the global
shifted-power hypothesis of the smooth solver. -/
theorem NormalizedSmoothSoliton.shifted_forcing_of_tail (h : NormalizedSmoothSoliton g f)
    (Q : Vec) {a e t B : ℝ} (ha : 0 < a) (he : 0 < e)
    (hQ : ∀ x, t ≤ f x → Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (f x) ^ (-e - 1)) :
    ∃ D > 0, ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ D * (a+f x) ^ (-e - 1) :=
  (PowerSource.ofNormalized h Q).shifted_forcing_of_tail h.toChart ha he hQ

/-- A smooth lift agreeing exactly with its angular generator on the tail and
having strictly superlinear forcing decay admits a global drift-harmonic
replacement. Its difference from the lift decays, and it satisfies the
intrinsic metric comparison used in the Law input. -/
theorem NormalEndChart.exists_harmonic_rotation_of_forcing (C : NormalEndChart g f)
    (h : NormalizedSmoothSoliton g f) (K : Euc 4 →L[ℝ] Euc 4) (U : Vec)
    (hU : ∀ᶠ x in L∞, C.chartField U x = K x) {t e B : ℝ} (he : 0 < e)
    (hQ : ∀ x, t ≤ f x → let Q := weightedVectorLaplacian g (-f) U x
      Real.sqrt (g.inner x Q Q) ≤ B * (f x) ^ (-e - 1)) :
    ∃ (W S : Vec) (A : ℝ), 0 < A ∧ W = U + (-1 : ℝ) • S ∧
      (∀ x, weightedVectorLaplacian g (-f) W x = 0) ∧
      (∀ x, weightedVectorLaplacian g (-f) S x = weightedVectorLaplacian g (-f) U x) ∧
      (∀ x, Real.sqrt (g.inner x (S x) (S x)) ≤ A * (2 * (1 + e) + f x) ^ (-e)) ∧
      ∀ᶠ x in L∞, C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ A^2 := by
  let a := 2*(1+e)
  let Q := weightedVectorLaplacianSection g (-f) U
  obtain ⟨D, hD, hDQ⟩ := h.shifted_forcing_of_tail Q (a := a) (by dsimp [a]; positivity) he
    (fun x hx => by simpa only [Q, weightedVectorLaplacianSection_apply] using hQ x hx)
  obtain ⟨S, hS, hb⟩ := h.exists_smooth_power_solution Q he (le_refl a) hD hDQ
  let W := U + (-1:ℝ) • S
  let A := 4*D/e
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨W, S, A, hA, rfl, fun x => ?_, fun x => (hS x).trans
    (weightedVectorLaplacianSection_apply g (-f) U x), hb, ?_⟩
  · rw [show W = U + (-1:ℝ) • S from rfl, weightedVectorLaplacian_add_smul, hS,
      show Q x = weightedVectorLaplacian g (-f) U x from weightedVectorLaplacianSection_apply ..]
    simp
  · filter_upwards [hU, C.eventually_source] with x hx hxc
    let y := C.chart x
    have hpush : mfderiv I₄ I₄ C.chart x (C.chartField W x - K x) = -S y := by
      have hd := (mfderiv I₄ I₄ C.chart x).map_sub (C.chartField W x) (K x)
      refine hd.trans ?_
      rw [← hx, C.chartField_push W hxc, C.chartField_push U hxc]
      change U y + (-1:ℝ) • S y - U y = _
      simp
    change g.inner y (mfderiv I₄ I₄ C.chart x _) (mfderiv I₄ I₄ C.chart x _) ≤ A^2
    rw [hpush]
    simp only [map_neg, neg_apply, neg_neg]
    have hbas : 1 ≤ a + f y := by dsimp [a]; linarith [h.toChart.potential_nonneg y]
    have hh := (hb y).trans (mul_le_of_le_one_right hA.le
      (Real.rpow_le_one_of_one_le_of_nonpos hbas (neg_nonpos.mpr he.le)))
    have hh' := (sq_le_sq₀ (Real.sqrt_nonneg _) hA.le).mpr hh
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g y _)] using hh'

end BryantBlueprint
