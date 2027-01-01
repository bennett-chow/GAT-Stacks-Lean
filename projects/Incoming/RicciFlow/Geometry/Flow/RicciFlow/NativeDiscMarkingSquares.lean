/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingBoundary

/-! # Positive squares and uniform bounds at each pure metric -/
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

/-- The ambient lower Levi error is prescribed independently of
the adapted frame. The metric parameter stays fixed in this limit. -/
def nativeDiscLeviCutTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      (∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ) ∧
      ∃ χ : ℝ → Y → ℝ,
        (∀ᵐ x ∂σ, Tendsto (fun ε => χ ε (j x)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
        ∀ ε : ℝ, 0 < ε → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (χ ε) ∧
          (∀ᵐ x ∂σ, χ ε (j x) ∈ Icc 0 1 ∧
            let N := EuclideanSpace ℂ (Fin (n + 1))
            ∀ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p → G p = j x →
              ∀ v, -(ε * pullbackMetricCoefficients h G p v v) ≤
                nativeDiscLevi (χ ε ∘ G) p v) ∧
          ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
            (∫ x, f (j x) * T i (fun y => χ ε y * g y) x ∂σ) =
              ∫ x, χ ε (j x) * g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ,
      let N := EuclideanSpace ℂ (Fin (n + 1))
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun v => pullbackMetricCoefficients h G p v v
        let L := fun (f : Y → ℝ) v => nativeDiscLevi (f ∘ G) p v
        Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          let D := fderiv ℂ Z p
          ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
            (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
            let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
            ∀ i : Fin (n + 1),
              let z := (1 + i.val * a x) ^ n / (n + 1 : ℝ)
              let w := (1 + i.val * b) / (1 + i.val * a x) * z
              R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ)) ∧
              ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
                T i f x = z * L f (v 0) + w * (∑ l : Fin n, L f (v l.succ))

/-- Compute the positive trace square and select the cutoff scale
using the actual embedded tangent metric on the piece. -/
def nativeDiscMarkingSquaresContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
      (o : Y) (n : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      nativeDiscLeviCutTrace h σ j V o n t → nativeDiscBoundaryTrace h σ j V o n t

open private height_range from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeight
open private tangent_normalize tangent_preimages
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent
open private polar_levi polar_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPolar

private lemma square_weights {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (u v w : A) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hp : inner ℂ u v = 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ w u‖ ^ 2
    let a := 1 / δ
    let b := (δ - c * ‖inner ℂ v w‖ ^ 2) / δ ^ 2
    let z := (1 + r * a) ^ n / (n + 1 : ℝ)
    let y := (1 + r * b) / (1 + r * a) * z
    let B := (1 + r * (1 / t ^ 2)) ^ n / (n + 1 : ℝ)
    z ∈ Icc 0 B ∧ y ∈ Icc 0 B := by
  intro c δ a b z y B
  have hh : Orthonormal ℂ (![u, v] : Fin 2 → A) := by
    constructor
    · intro i
      fin_cases i <;> simp [hu, hv]
    intro i j hij
    have hp' : inner ℂ v u = 0 := inner_eq_zero_symm.mp hp
    fin_cases i <;> fin_cases j <;> simp_all
  have he := hh.sum_inner_products_le (s := Finset.univ) w
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hw, one_pow, norm_inner_symm u w] at he
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ ht.le ht')
  have hd : 0 < δ ∧ t ^ 2 ≤ δ ∧ δ ≤ 1 :=
    height_range ht ht' ⟨sq_nonneg _, by linarith [sq_nonneg ‖inner ℂ v w‖]⟩
  have ha : 0 < a := one_div_pos.mpr hd.1
  have hb : 0 ≤ b := by
    apply div_nonneg _ (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left he hc
    unfold δ
    linarith only [hmul, show c ≤ 1 from sub_le_self _ (sq_nonneg _)]
  have hba : b ≤ a := by
    unfold b a
    calc
      _ ≤ δ / δ ^ 2 := div_le_div_of_nonneg_right
        (sub_le_self _ (mul_nonneg hc (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by have := hd.1; field_simp
  have hz : z ∈ Icc 0 B := by
    refine ⟨by unfold z; positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
    exact pow_le_pow_left₀ (by positivity) (by
      gcongr
      exact one_div_le_one_div_of_le (sq_pos_of_pos ht) hd.2.1) _
  refine ⟨hz, by unfold y; positivity, le_trans ?_ hz.2⟩
  exact mul_le_of_le_one_left hz.1 ((div_le_one (by positivity)).mpr (by gcongr))

private lemma square_real (a b c d r : ℝ) :
    |r * (a * c + b * d)| ≤ (a * a + b * b) + r ^ 2 * (c * c + d * d) := by
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (a + r * c), sq_nonneg (b + r * d), sq_nonneg a, sq_nonneg b,
      sq_nonneg (r * c), sq_nonneg (r * d)]
  linarith only [sq_nonneg (a - r * c), sq_nonneg (b - r * d), sq_nonneg a, sq_nonneg b,
    sq_nonneg (r * c), sq_nonneg (r * d)]

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma square_frame (G : N → Y) (p : N) {m : ℕ} (v : Fin m → N) (q : Fin m → ℝ)
    (hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p) (hq : ∀ i, 0 ≤ q i)
    (T : (Y → ℝ) → ℝ)
    (he : ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
      T f = ∑ i, q i * nativeDiscLevi (f ∘ G) p (v i)) :
    T (fun _ => 1) = 0 ∧
    ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
      ∀ r : ℝ, 0 < r →
        r * |T (fun y => f y * g y) - f (G p) * T g - g (G p) * T f| ≤
          (T (fun y => f y * f y) - 2 * (f (G p) * T f)) +
          r ^ 2 * (T (fun y => g y * g y) - 2 * (g (G p) * T g)) := by
  constructor
  · rw [he _ contMDiff_const]
    simp [nativeDiscLevi, Function.comp_def]
  let J := fun (f : Y → ℝ) u => fderiv ℝ (f ∘ G) p u
  let D := fun f g i => J f (v i) * J g (v i) +
    J f (Complex.I • v i) * J g (Complex.I • v i)
  have aux (f g : Y → ℝ) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f)
      (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g) :
      T (fun y => f y * g y) - f (G p) * T g - g (G p) * T f =
        ∑ i, q i * D f g i := by
    rw [he (fun y => f y * g y) (hf.mul hg), he g hg, he f hf, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl := polar_levi (f ∘ G) (g ∘ G) p (v i) (polar_smooth G p hG f hf)
      (polar_smooth G p hG g hg)
    change nativeDiscLevi ((fun y => f y * g y) ∘ G) p (v i) =
      f (G p) * nativeDiscLevi (g ∘ G) p (v i) +
      g (G p) * nativeDiscLevi (f ∘ G) p (v i) + D f g i at hl
    rw [hl]
    ring
  intro f g hf hg r hr
  rw [aux f g hf hg, two_mul, ← sub_sub, aux f f hf hf, two_mul, ← sub_sub, aux g g hg hg,
    ← show ∀ a : ℝ, |r * a| = r * |a| from fun _ => by rw [abs_mul, abs_of_pos hr],
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_left_comm r, abs_mul, abs_of_nonneg (hq i), mul_left_comm (r ^ 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (square_real _ _ _ _ r) (hq i)

end Frame

private lemma square_lower {n : ℕ} {C B ε : ℝ} (hc : 0 < C) (he : 0 < ε)
    (q L H : Fin (n + 1) → ℝ) (hq : ∀ i, q i ∈ Icc 0 B)
    (hH : ∀ i, H i ≤ C) (hL : ∀ i, -(ε * H i) ≤ L i) :
    -(ε * ((n + 1 : ℝ) * B * C)) ≤ ∑ i, q i * L i := by
  calc
    _ = ∑ _ : Fin (n + 1), B * -(ε * C) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonpos_right (hq i).2 (neg_nonpos.mpr (mul_pos he hc).le)).trans
        (mul_le_mul_of_nonneg_left
          ((neg_le_neg (mul_le_mul_of_nonneg_left (hH i) he.le)).trans (hL i)) (hq i).1)

private lemma square_scale {K : ℝ} (hK : 0 < K) :
    ∃ b ε : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝[>] 0) ∧
      ∀ m, b m ∈ Ioc 0 1 ∧ 0 < ε m ∧ ε m * K = (b m) ^ 2 := by
  let b := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (m : ℕ) : b m ∈ Ioc 0 1 :=
    ⟨by unfold b; positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  have he (m : ℕ) : 0 < b m ^ 2 / K := div_pos (sq_pos_of_pos (hp m).1) hK
  refine ⟨b, fun m => b m ^ 2 / K, hb, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall he⟩,
    fun m => ⟨hp m, he m, div_mul_cancel₀ _ hK.ne'⟩⟩
  simpa using (hb.pow 2).div_const K

/-- In the adapted frame the ordinary pure metric has nonnegative
cofactor weights. Their upper bound fixes the ambient cutoff scale. -/
theorem native_disc_marking_squares : nativeDiscMarkingSquaresContract := by
  intro F _ _ _ Y _ _ _ _ _ h k V hV hW X _ σ j o n t ht ht' htest
  obtain ⟨hZ, C, hC, hcmp, _⟩ := native_disc_marking_comparison.{_, _, 0} h V hV hW
  obtain ⟨T, R, hloc, hpiece⟩ := htest
  refine ⟨T, R, ?_, hpiece⟩
  intro i
  obtain ⟨hR, hint, χ, hlim, hχ⟩ := hloc i
  let B := (1 + i.val * (1 / t ^ 2)) ^ n / (n + 1 : ℝ)
  let w := V o
  let N := EuclideanSpace ℂ (Fin (n + 1))
  have hframe : ∀ᵐ x ∂σ,
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N) (q : Fin (n + 1) → ℝ),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        (∀ l, q l ∈ Icc 0 B) ∧ (∀ l, pullbackMetricCoefficients h G p (v l) (v l) ≤ C) ∧
        ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
          T i f x = ∑ l, q l * nativeDiscLevi (f ∘ G) p (v l) := by
    filter_upwards [hpiece] with x hx
    obtain ⟨G, p, hG, he, hinj, hcof⟩ := hx
    have hpos (u : N) (hu : u ≠ 0) : 0 < pullbackMetricCoefficients h G p u u := by
      dsimp only [pullbackMetricCoefficients_apply]
      apply h.pos
      intro hz
      exact hu (hinj (hz.trans (_root_.map_zero _).symm))
    obtain ⟨Z, hz, hloc⟩ := hZ (G p)
    have hcomp : ContDiffAt ℂ 2 (Z ∘ G) p :=
      contMDiffAt_iff_contDiffAt.mp ((hz.of_le (by simp)).comp p hG)
    obtain ⟨L, hL, hLp, hg, hd⟩ :=
      tangent_normalize (V ∘ G) (Z ∘ G) p (hV _) hcomp (hG.continuousAt.eventually hloc)
    have hLp' : L p = V (j x) := hLp.trans (congrArg V he)
    have hn := (congrArg norm hLp').trans (hV _)
    have hh := hcmp G p L hG hL hn (hg.mono fun _ hy => hy.1)
    have htr := hcof L hL hLp' hg
    let D := fderiv ℂ L p
    have hi : Function.Injective D := by
      intro u v huv
      by_contra hne
      have h₀ := (hpos _ (sub_ne_zero.mpr hne)).trans_le (hh (u - v))
      have hz₀ : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
      change 0 < C * ‖D (u - v)‖ ^ 2 at h₀
      simp [hz₀] at h₀
    obtain ⟨v, hv, horth⟩ := tangent_preimages (n := n) (by simp) D hi w
    let δ := 1 - (1 - t ^ 2) * ‖inner ℂ w (V (j x))‖ ^ 2
    let a := 1 / δ
    let b := (δ - (1 - t ^ 2) * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ ^ 2
    let z := (1 + i.val * a) ^ n / (n + 1 : ℝ)
    let y := (1 + i.val * b) / (1 + i.val * a) * z
    let q : Fin (n + 1) → ℝ := Fin.cons z (fun _ => y)
    have hperp : inner ℂ (V (j x)) (D (v 0)) = 0 := by rw [← hLp']; exact hd _
    have hzy : z ∈ Icc 0 B ∧ y ∈ Icc 0 B := square_weights (V (j x)) (D (v 0)) w
      (hV _) (hv.1 0) (hV _) hperp ht ht' i.val (Nat.cast_nonneg _) n
    refine ⟨G, p, v, q, hG, he, ?_, ?_, ?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hzy.1
      | succ l => simpa only [q, Fin.cons_succ] using hzy.2
    · intro l
      have hu : ‖D (v l)‖ = 1 := hv.1 l
      exact (hh (v l)).trans_eq (by change C * ‖D (v l)‖ ^ 2 = C; rw [hu, one_pow, mul_one])
    intro f hf
    rw [Fin.sum_univ_succ]
    simp only [q, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    exact (htr v hv horth i).2 f hf
  refine ⟨hR, hint, ?_, ?_⟩
  · filter_upwards [hframe] with x hx
    obtain ⟨G, p, v, q, hG, he, hq, _, hr⟩ := hx
    have hs := square_frame G p v q hG (fun l => (hq l).1) (fun f => T i f x) hr
    rw [he] at hs
    exact hs
  have hK : 0 < (n + 1 : ℝ) * B * C := by unfold B; positivity
  obtain ⟨b, ε, hb, hε, hscale⟩ := square_scale hK
  refine ⟨fun m => χ (ε m), b, hb, ?_, ?_⟩
  · filter_upwards [hlim] with x hx
    exact hx.comp hε
  intro m
  obtain ⟨hr, he, heq⟩ := hscale m
  obtain ⟨hc, hbd, hs⟩ := hχ _ he
  refine ⟨hr, hc, ?_, hs⟩
  filter_upwards [hframe, hbd] with x hx hx'
  obtain ⟨G, p, v, q, hG, hp, hq, hh, ht₀⟩ := hx
  refine ⟨hx'.1, ?_⟩
  rw [ht₀ _ hc, ← heq]
  exact square_lower hC he q _ (fun l => pullbackMetricCoefficients h G p (v l) (v l))
    hq hh (fun l => hx'.2 G p hG hp _)

end DifferentialGeometry.PDE.RicciFlow
end
