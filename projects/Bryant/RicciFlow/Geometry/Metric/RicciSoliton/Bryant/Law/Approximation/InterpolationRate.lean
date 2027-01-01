/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.InterpolationBand

/-! # Interpolating covariant derivative decay exponents on a soliton end -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- The intrinsic norm of a covariant derivative has order `f^(-p)` on high potential levels. -/
def PotentialJetDecay (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) {r : ℕ}
    (A : Field r) (j : ℕ) (p : ℝ) : Prop :=
  ∃ K ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop, covariantJetSize g A j x ≤ K * (f x)^(-p)

omit [IsManifold I₄ ∞ M] [T3Space M] in
private theorem bound_on_middle_band {u : M → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ K ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop, u x ≤ K * (f x) ^ (-p)) :
    ∃ B ≥ 0, ∀ᶠ m : ℝ in atTop, ∀ y, m / 2 ≤ f y → u y ≤ B * m^(-p) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨K * 2 ^ p, mul_nonneg hK (by positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*R)] with m hm hR' y hy
  have h₀ := hR (f y) (by linarith) y rfl
  apply h₀.trans
  have h₁ := Real.rpow_le_rpow_of_nonpos (half_pos hm) hy (neg_nonpos.mpr hp)
  have he : (m/2)^(-p) = 2^p * m^(-p) := by
    rw [Real.div_rpow hm.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      neg_neg, mul_comm]
  exact (mul_le_mul_of_nonneg_left h₁ hK).trans_eq (by rw [he,mul_assoc])

private theorem interpolation_size {m p q z : ℝ} (hm : 1 ≤ m) (hq : q ≤ p + 1)
    (hz : 3 * q ≤ 2 * z + p) :
    let δ := m^(p-q)
    let P := m^(-p)
    let Q := m^(-q)
    let Z := m^(-z)
    let S := m^(-(p+q)/2)
    (δ+(8/(m/2)+4/(m/2)^2)+2*(16/(m/2)^2)+δ)/2 ≤ 89*δ ∧
      δ*P^2 = S^2 ∧ Q*P = S^2 ∧ Z ≤ δ*S := by
  intro δ P Q Z S
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hinv : m⁻¹ ≤ δ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hq])
  have hij : m⁻¹*m⁻¹ ≤ m⁻¹ := mul_le_of_le_one_right (by positivity)
    ((inv_le_one₀ hm₀).mpr hm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : (δ+(8/(m/2)+4/(m/2)^2)+2*(16/(m/2)^2)+δ)/2 =
        δ+8*m⁻¹+72*(m⁻¹*m⁻¹) := by field_simp; ring
    rw [he]
    have hd := Real.rpow_nonneg hm₀.le (p-q)
    linarith only [hinv, hij, hd]
  · dsimp only [δ,P,S]
    rw [← Real.rpow_mul_natCast hm₀.le, ← Real.rpow_mul_natCast hm₀.le,
      ← Real.rpow_add hm₀]
    congr 1
    norm_num
    ring
  · dsimp only [Q,P,S]
    rw [← Real.rpow_add hm₀, ← Real.rpow_mul_natCast hm₀.le]
    congr 1
    norm_num
  · dsimp only [Z,δ,S]
    rw [← Real.rpow_add hm₀]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hz])

private theorem interpolation_polynomial {δ P Q Z S B c d U V W N : ℝ}
    (hδ : 0 < δ) (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hb : B ≤ 89 * δ) (h₀ : δ * P ^ 2 = S ^ 2) (h₁ : Q * P = S ^ 2) (h₂ : Z ≤ δ * S)
    (h : N ^ 2 ≤ 2 * (B * (U * P) ^ 2 +
      ((d * (W * Z)) ^ 2 / δ + B * (2 * c * (V * Q) * (U * P))) / δ)) :
    N ≤ √(2*(89*U^2+(d*W)^2+178*c*V*U)) * S := by
  have hB := mul_le_mul_of_nonneg_right hb (sq_nonneg (U*P))
  have hB' := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ 2*c*(V*Q)*(U*P) by positivity)
  have hZ' := pow_le_pow_left₀ hZ h₂ 2
  have hZ'' := mul_le_mul_of_nonneg_left hZ' (sq_nonneg (d*W))
  have hF : (d*(W*Z))^2/δ ≤ (d*W)^2*δ*S^2 := by
    apply (div_le_iff₀ hδ).mpr
    linear_combination hZ''
  have hE : ((d*(W*Z))^2/δ+B*(2*c*(V*Q)*(U*P)))/δ ≤
      (d*W)^2*S^2+178*c*V*U*S^2 := by
    apply (div_le_iff₀ hδ).mpr
    linear_combination hF + hB' + 178*δ*c*V*U*h₁
  have hmain : B*(U*P)^2 ≤ 89*U^2*S^2 := by
    linear_combination hB + 89*U^2*h₀
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hS)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h,hE,hmain]

include C in
/-- Interpolating orders `j`, `j+2`, and `j+3` improves the decay exponent at order
`j+1` even when the initial improved estimate is only known at order `j`. -/
theorem interpolate_potentialJetDecay (hs : PositiveSolitonChart g f) {k : ℕ}
    (A : Field k) (j : ℕ) {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hscale : q ≤ p + 1) (hbalance : 3 * q ≤ 2 * z + p)
    (h₀ : PotentialJetDecay g f A j p) (h₂ : PotentialJetDecay g f A (j + 2) q)
    (h₃ : PotentialJetDecay g f A (j + 3) z) : PotentialJetDecay g f A (j + 1) ((p + q) / 2) := by
  obtain ⟨U,hU,hu⟩ := bound_on_middle_band hp h₀
  obtain ⟨V,hV,hv⟩ := bound_on_middle_band hq h₂
  obtain ⟨W,hW,hw⟩ := bound_on_middle_band hz h₃
  let D := iterCov g k A j
  let c := √((4 : ℝ)^(k+j+2))
  let d := √((4 : ℝ)^(k+j+3))
  refine ⟨√(2*(89*U^2+(d*W)^2+178*c*V*U)), Real.sqrt_nonneg _, ?_⟩
  apply eventually_comap.mpr
  filter_upwards [hu,hv,hw,eventually_ge_atTop (1 : ℝ),eventually_gt_atTop (2*C.start)]
    with m hU' hV' hW' hm hC x hfx
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let δ := m^(p-q)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hm₀ _
  have h := C.covariant_derivative_interpolation_band hs D m (r := m/2) (half_pos hm₀) hδ
    (by linarith) (mul_nonneg hU (Real.rpow_nonneg hm₀.le (-p)))
    (mul_nonneg hV (Real.rpow_nonneg hm₀.le (-q))) (w := W*m^(-z))
    (fun y hlo _ => by
      have hy : m/2 ≤ f y := by linarith
      simp only [D, covariantJetSize_iter, Nat.add_zero]
      exact ⟨hU' y hy,hV' y hy,hW' y hy⟩) x (by linarith) (by linarith)
  obtain ⟨hb,hsq,hsq',hle⟩ := interpolation_size hm hscale hbalance
  have hpoint := interpolation_polynomial hδ (Real.rpow_nonneg hm₀.le _)
    (Real.rpow_nonneg hm₀.le _) hU hV
    (Real.sqrt_nonneg _) (Real.rpow_nonneg hm₀.le _)
    (Real.rpow_nonneg hm₀.le _) hb hsq hsq' hle h
  rw [hfx]
  simpa only [D, covariantJetSize_iter, neg_div] using hpoint

end BryantBlueprint.NormalEndChart
