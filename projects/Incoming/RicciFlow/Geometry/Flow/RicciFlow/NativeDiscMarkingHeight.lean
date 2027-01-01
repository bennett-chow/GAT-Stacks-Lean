/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingDiagonal

/-! # Projective heights and the diagonal lower bound -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- Normalized projective coordinates and horizontal velocities for the
piece. The test traces are the indicated weighted sums of actual Levi
forms. No Hessian estimates on the height are assumed. -/
def nativeDiscHeightTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (ξ : Y → ℝ) (n : ℕ) (C t : ℝ) (P : X → ℝ) : Prop :=
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  let b := fun x => (δ x - c * P x) / δ x ^ 2
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ, ∃ d k : ℕ,
      let N := EuclideanSpace ℂ (Fin d)
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N) (Z : N → A) (w : A),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun l => pullbackMetricCoefficients h G p (v l) (v l)
        let L := fun (f : Y → ℝ) l => nativeDiscLevi (f ∘ G) p (v l)
        (∀ l, H l ≤ C) ∧ ContDiffAt ℂ 2 Z p ∧ ‖Z p‖ = 1 ∧ ‖w‖ = 1 ∧
        (∀ᶠ y in 𝓝 p, ξ (G y) = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2) ∧
        let D := fun i => fderiv ℂ Z p (v i)
        (∀ l, ‖D l‖ = 1 ∧ inner ℂ (Z p) (D l) = 0) ∧
        P x = ‖inner ℂ (D 0) w‖ ^ 2 ∧ (∀ l : Fin n, inner ℂ (D l.succ) w = 0) ∧
        ∀ i : Fin (n + 1),
          let z := a x ^ i.val / (n + 1 : ℝ)
          let w := ((n : ℝ) - i.val + i.val * (b x / a x)) * z / n
          R i x = z * H 0 + w * (∑ l : Fin n, H l.succ) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            T i f x = z * L f 0 + w * (∑ l : Fin n, L f l.succ)

/-- The two projective Hessian tests yield the diagonal trace and
a uniform lower bound after rescaling on the whole ball. -/
def nativeDiscMarkingHeightContract : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
    ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1,
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
    let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
      s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
    let Q := fderiv ℝ (fderiv ℝ F) z
    let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
    ContDiffAt ℝ ∞ F z ∧
    H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
    (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H) →
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (ξ : Y → ℝ) (n : ℕ) (C t : ℝ) (P : X → ℝ),
    0 < t → t ≤ 1 → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ξ → (∀ y, ξ y ∈ Icc (0 : ℝ) 1) →
    nativeDiscHeightTrace h σ j ξ n C t P →
    let c := 1 - t ^ 2
    let δ := fun x => 1 - c * ξ (j x)
    let a := fun x => 1 / δ x
    let b := fun x => (δ x - c * P x) / δ x ^ 2
    let ℓ := fun y => (1 / 2 : ℝ) * Real.log (1 - c * ξ y)
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧ (∀ x, |ℓ (j x)| ≤ 1 * (1 - Real.log t)) ∧
    nativeDiscDiagonalTrace h σ j ℓ n C a b ∧
    ∀ (s : Set X) (B : ℝ), 0 ≤ B → (∀ᵐ x ∂σ.restrict s, 1 - ξ (j x) ≤ B * t ^ 2) →
      ∀ᵐ x ∂σ.restrict s, 1 / (1 + B) ^ 2 ≤ t ^ 2 * a x ∧ 1 / (1 + B) ^ 2 ≤ t ^ 2 * b x

private theorem height_range {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 1 - (1 - t ^ 2) * u ∧ t ^ 2 ≤ 1 - (1 - t ^ 2) * u ∧ 1 - (1 - t ^ 2) * u ≤ 1 := by
  have hc : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht.le ht')
  have hh := mul_le_of_le_one_right hc hu.2
  have hl : t ^ 2 ≤ 1 - (1 - t ^ 2) * u := by linarith only [hh]
  exact ⟨(sq_pos_of_pos ht).trans_le hl, hl, sub_le_self _ (mul_nonneg hc hu.1)⟩

private theorem height_floor {t u B : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (huB : 1 - u ≤ B * t ^ 2) :
    let δ := 1 - (1 - t ^ 2) * u
    1 / (1 + B) ^ 2 ≤ t ^ 2 * (t ^ 2 / δ ^ 2) ∧ t ^ 2 / δ ^ 2 ≤ 1 / δ := by
  intro δ
  obtain ⟨hd, h₀, _⟩ := height_range ht ht' hu
  change 0 < δ at hd
  have he : δ ≤ (1 + B) * t ^ 2 := by
    unfold δ
    linarith only [huB, mul_le_of_le_one_right (sq_nonneg t) hu.2]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ hd.le he 2]
  · rw [div_le_div_iff₀ (by positivity) hd, one_mul, sq δ]
    exact mul_le_mul_of_nonneg_right h₀ hd.le

private theorem height_line (hp :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
      ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1,
      let c := 1 - t ^ 2
      let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
      let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
        s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
      let Q := fderiv ℝ (fderiv ℝ F) z
      let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
      ContDiffAt ℝ ∞ F z ∧
      H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
      (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H)
    {N A : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (Z : N → A) (p v : N) (w : A) (u : N → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (hZ : ContDiffAt ℂ 2 Z p) (hz : ‖Z p‖ = 1) (hw : ‖w‖ = 1)
    (hu : ∀ᶠ y in 𝓝 p, u y = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2)
    (hr : u p ∈ Icc (0 : ℝ) 1)
    (hv : ‖fderiv ℂ Z p v‖ = 1 ∧ inner ℂ (Z p) (fderiv ℂ Z p v) = 0) :
    let c := 1 - t ^ 2
    let δ := 1 - c * u p
    let r := (δ - c * ‖inner ℂ (fderiv ℂ Z p v) w‖ ^ 2) / δ ^ 2
    let ℓ := fun y => (1 / 2 : ℝ) * Real.log (1 - c * u y)
    nativeDiscLevi ℓ p v = r - 1 ∧ t ^ 2 / δ ^ 2 ≤ r := by
  intro c δ r ℓ
  have e : u p = ‖inner ℂ (Z p) w‖ ^ 2 := by
    rw [hu.self_of_nhds, hz, one_pow, div_one, norm_inner_symm w (Z p)]
  have hd : 0 < δ := (height_range ht ht' hr).1
  let S := fun y : A => ‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2
  let U := fun y : A => ‖y‖ ^ 2
  have h₀ := hp (Z p) (fderiv ℂ Z p v) w hz hv.2 hw t ht ht' 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := hp (Z p) (fderiv ℂ Z p v) w hz hv.2 hw t ht ht' 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, zero_mul, one_mul, zero_div, add_zero, hv.1, one_pow,
    mul_one] at h₀
  simp only [sub_self, zero_mul, zero_add, one_mul, hv.1, one_pow, mul_one, ← e] at h₁
  have hU := native_disc_pullback Z (Real.log ∘ U) p hZ (h₀.1.of_le (by decide))
  have hS := native_disc_pullback Z (Real.log ∘ S) p hZ (h₁.1.of_le (by decide))
  let q := fun y => 1 - c * u y
  have he : ∀ᶠ y in 𝓝 p, 0 < (S ∘ Z) y ∧ 0 < (U ∘ Z) y ∧
      q y = (S ∘ Z) y / (1 * (U ∘ Z) y ^ 1) := by
    have hcont : ContinuousAt (U ∘ Z) p := (hZ.continuousAt.norm.pow 2)
    have hpos : 0 < (U ∘ Z) p := by simp [U, hz]
    have hs : ContinuousAt (S ∘ Z) p :=
      hZ.continuousAt.norm.pow 2 |>.sub (continuousAt_const.mul
        ((continuousAt_const.inner hZ.continuousAt).norm.pow 2))
    have hs' : 0 < (S ∘ Z) p := by
      simpa only [Function.comp_apply, S, hz, one_pow, norm_inner_symm w (Z p), δ, e] using hd
    filter_upwards [hs.eventually (Ioi_mem_nhds hs'), hcont.eventually (Ioi_mem_nhds hpos),
      hu] with y hsy huy hy
    refine ⟨hsy, huy, ?_⟩
    change 0 < ‖Z y‖ ^ 2 at huy
    simp only [q, hy, Function.comp_apply, S, U, one_mul, pow_one, sub_div, div_self huy.ne',
      mul_div_assoc]
  have hb := (native_disc_log_ratio (S ∘ Z) (U ∘ Z) q p 1 (1 / 2) 1
    one_pos hS.1 hU.1 he).2 v
  change nativeDiscLevi ℓ p v = (1 / 2 : ℝ) *
    (nativeDiscLevi ((Real.log ∘ S) ∘ Z) p v -
      (↑(1 : ℕ) : ℝ) * nativeDiscLevi ((Real.log ∘ U) ∘ Z) p v) at hb
  rw [hS.2, hU.2, Nat.cast_one, one_mul] at hb
  have hx : r = 1 / δ - c / δ ^ 2 * ‖inner ℂ (fderiv ℂ Z p v) w‖ ^ 2 := by
    unfold r
    field_simp
  rw [hb, hx]
  constructor
  · dsimp only [nativeDiscLevi, Function.comp_def, S, U, δ, c]
    linarith only [h₁.2.1, h₀.2.1]
  · exact h₁.2.2.trans_eq h₁.2.1

/-- The logarithm of the height produces both diagonal entries and
a lower bound independent of the position of the center. -/
theorem native_disc_marking_height : nativeDiscMarkingHeightContract := by
  intro hp F _ _ Y _ _ _ h X _ σ j ξ n C t P ht ht' hξ hr htest c δ a b ℓ
  obtain ⟨T, R, htr, he⟩ := htest
  have hd (x : X) : 0 < δ x := (height_range ht ht' (hr (j x))).1
  have hq : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y => 1 - c * ξ y) :=
    contMDiff_const.sub (contMDiff_const.mul hξ)
  have hℓ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ := by
    refine contMDiff_const.mul ?_
    intro y
    exact (Real.contDiffAt_log.mpr (height_range ht ht' (hr y)).1.ne').contMDiffAt.comp y
      (hq y)
  have hb : ∀ᵐ x ∂σ, t ^ 2 / δ x ^ 2 ≤ b x ∧
      ∃ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun l => pullbackMetricCoefficients h G p (v l) (v l)
        let L := fun (f : Y → ℝ) l => nativeDiscLevi (f ∘ G) p (v l)
        (∀ l, H l ≤ C) ∧ L ℓ 0 = b x - 1 ∧ (∀ l : Fin n, L ℓ l.succ = a x - 1) ∧
        ∀ i : Fin (n + 1),
          let z := a x ^ i.val / (n + 1 : ℝ)
          let w := ((n : ℝ) - i.val + i.val * (b x / a x)) * z / n
          R i x = z * H 0 + w * (∑ l : Fin n, H l.succ) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            T i f x = z * L f 0 + w * (∑ l : Fin n, L f l.succ) := by
    filter_upwards [he] with x hx
    obtain ⟨d, k, G, p, v, Z, w, hG, heq, hH, hZ, hz, hw, hu, hv, hP, hperp, hrep⟩ := hx
    have line (i : Fin (n + 1)) :=
      height_line hp Z p (v i) w (ξ ∘ G) t ht ht' hZ hz hw hu (hr _) (hv i)
    have h₀ : nativeDiscLevi (ℓ ∘ G) p (v 0) = b x - 1 ∧ t ^ 2 / δ x ^ 2 ≤ b x := by
      have e := line 0
      dsimp only [Function.comp_apply] at e
      rw [heq] at e
      unfold b
      rw [hP]
      exact e
    refine ⟨h₀.2, d, G, p, v, hG, heq, hH, h₀.1, ?_, hrep⟩
    intro l
    have e := (line l.succ).1
    have ez : inner ℂ (fderiv ℂ Z p (v l.succ)) w = 0 := hperp l
    dsimp only [Function.comp_apply] at e
    rw [heq, ez, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at e
    have ee : δ x / δ x ^ 2 = 1 / δ x := by
      have hdx := hd x
      field_simp
    exact e.trans (congrArg (· - 1) ee)
  refine ⟨hℓ, ?_, ⟨T, R, htr, ?_⟩, ?_⟩
  · intro x
    obtain ⟨_, hl, hu⟩ := height_range ht ht' (hr (j x))
    have hl' : Real.log (t ^ 2) ≤ Real.log (δ x) := Real.log_le_log (sq_pos_of_pos ht) hl
    rw [Real.log_pow, Nat.cast_ofNat] at hl'
    have hu' : Real.log (δ x) ≤ 0 := Real.log_nonpos (hd x).le hu
    change |1 / 2 * Real.log (δ x)| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hl', hu']
  · filter_upwards [hb] with x hx
    exact ⟨one_div_pos.mpr (hd x), (by positivity : 0 ≤ t ^ 2 / δ x ^ 2).trans hx.1, hx.2⟩
  intro s B hB hball
  filter_upwards [ae_restrict_of_ae hb, hball] with x hx hy
  obtain ⟨hm, ha⟩ := height_floor ht ht' (hr (j x)) hB hy
  exact ⟨hm.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _)),
    hm.trans (mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _))⟩

end DifferentialGeometry.PDE.RicciFlow
end
