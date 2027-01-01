/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPowers

/-! # Diagonal cofactor weights and the density floor -/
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

/-- A single exceptional eigenvalue b and n equal eigenvalues a.
The first direction carries b. Test symmetry refers to the explicit
mixed cofactor weights in this frame. -/
def nativeDiscDiagonalTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (ℓ : Y → ℝ) (n : ℕ) (C : ℝ) (a b : X → ℝ) : Prop :=
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ, 0 < a x ∧ 0 ≤ b x ∧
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
            T i f x = z * L f 0 + w * (∑ l : Fin n, L f l.succ)

/-- The finite mixed densities, pointwise reference comparison and
the small ball floor follow from the two eigenvalues. -/
def nativeDiscMarkingDiagonalContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (ℓ : Y → ℝ) (n : ℕ) (C : ℝ) (a b : X → ℝ),
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ → nativeDiscDiagonalTrace h σ j ℓ n C a b →
    let k := fun x => a x ^ n * b x
    nativeDiscMixedPowers h σ j ℓ (n + 1) C k ∧ (∀ᵐ x ∂σ, 0 ≤ k x) ∧
    ∀ (s : Set X) (t m : ℝ), 0 < m →
      (∀ᵐ x ∂σ.restrict s, m ≤ t ^ 2 * a x ∧ m ≤ t ^ 2 * b x) →
      ∀ᵐ x ∂σ.restrict s, m ^ (n + 1) ≤ t ^ (2 * (n + 1)) * k x

private def diagDensity (n : ℕ) (a b : ℝ) (l : ℕ) : ℝ :=
  (n + 1 - (l : ℝ) + l * (b / a)) * (a ^ l / (n + 1 : ℝ))

private lemma diag_ends (n : ℕ) (a b : ℝ) (ha : 0 < a) :
    diagDensity n a b 0 = 1 ∧ diagDensity n a b (n + 1) = a ^ n * b := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold diagDensity
  simp only [Nat.cast_zero, Nat.cast_succ, pow_zero, pow_succ, sub_self, zero_add, zero_mul,
    sub_zero, add_zero]
  constructor <;> field_simp

private lemma diag_coeff {n : ℕ} (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (i : Fin (n + 1)) :
    let z := a ^ i.val / (n + 1 : ℝ)
    let w := ((n : ℝ) - i.val + i.val * (b / a)) * z / n
    0 ≤ z ∧ 0 ≤ w ∧ z + w * n = diagDensity n a b i.val ∧
      diagDensity n a b (i.val + 1) =
        diagDensity n a b i.val + (z * (b - 1) + w * (n * (a - 1))) := by
  intro z w
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hz : 0 ≤ z := by unfold z; positivity
  have hw : 0 ≤ w := div_nonneg (mul_nonneg
    (add_nonneg (sub_nonneg.mpr hi) (by positivity)) hz) (Nat.cast_nonneg _)
  have he : w * n = ((n : ℝ) - i.val + i.val * (b / a)) * z := by
    by_cases hn : n = 0
    · have hi' : i.val = 0 := by omega
      simp [hn, hi']
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  refine ⟨hz, hw, ?_, ?_⟩
  · rw [he]
    unfold diagDensity z
    ring
  rw [← mul_assoc w, he]
  unfold diagDensity z
  rw [Nat.cast_succ, pow_succ]
  field_simp
  ring

private lemma diag_sum {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {n : ℕ} (v : Fin (n + 1) → N) (f : N → ℝ) (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 2 * f u) :
    let u : Fin (n + 1) → N := Fin.cons (Real.sqrt z • v 0)
      (fun l => Real.sqrt w • v l.succ)
    z * f (v 0) + w * (∑ l : Fin n, f (v l.succ)) = ∑ l, f (u l) := by
  intro u
  simp only [u, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, hf,
    Real.sq_sqrt hz, Real.sq_sqrt hw, Finset.mul_sum]

private lemma diag_trace {n : ℕ} (H : Fin (n + 1) → ℝ) {C : ℝ}
    (hH : ∀ l, H l ≤ C) (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    z * H 0 + w * (∑ l : Fin n, H l.succ) ≤ C * (z + w * n) := by
  have hs : (∑ l : Fin n, H l.succ) ≤ n * C := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun l _ => hH (Fin.succ (l : Fin n))))
  exact (add_le_add (mul_le_mul_of_nonneg_left (hH 0) hz)
    (mul_le_mul_of_nonneg_left hs hw)).trans_eq (by ring)

/-- Take the normalized elementary symmetric densities of the two
eigenvalues. The horizontal block may be empty. -/
theorem native_disc_marking_diagonal : nativeDiscMarkingDiagonalContract := by
  intro F _ _ Y _ _ _ h X _ σ j ℓ n C a b hl hd k
  obtain ⟨T, R, hs, he⟩ := hd
  let K := fun l x => diagDensity n (a x) (b x) l
  refine ⟨⟨T, R, K, hs, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [he] with x hx
    obtain ⟨ha, hb, d, G, p, v, hG, hp, _, _, _, hrep⟩ := hx
    let z := fun i : Fin (n + 1) => a x ^ i.val / (n + 1 : ℝ)
    let w := fun i : Fin (n + 1) => ((n : ℝ) - i.val + i.val * (b x / a x)) * z i / n
    let u := fun i => (Fin.cons (Real.sqrt (z i) • v 0)
      (fun l : Fin n => Real.sqrt (w i) • v l.succ) : Fin (n + 1) → EuclideanSpace ℂ (Fin d))
    refine ⟨d, n + 1, G, p, u, hG, hp, ?_⟩
    intro i
    obtain ⟨hz, hw, _⟩ := diag_coeff _ _ ha hb i
    constructor
    · refine (hrep i).1.trans (diag_sum v (fun r => pullbackMetricCoefficients h G p r r)
        (z i) (w i) hz hw ?_)
      intro c r
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      ring
    intro f hf
    refine ((hrep i).2 f hf).trans (diag_sum v (nativeDiscLevi (f ∘ G) p) (z i) (w i) hz hw ?_)
    intro c r
    unfold nativeDiscLevi
    rw [smul_comm Complex.I c r]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [he] with x hx
    obtain ⟨ha, hb, d, G, p, v, _, _, hH, h₀, h₁, hrep⟩ := hx
    obtain ⟨hstart, hend⟩ := diag_ends n _ (b x) ha
    refine ⟨hstart, hend, ?_⟩
    intro i
    obtain ⟨hz, hw, hsum, hstep⟩ := diag_coeff _ _ ha hb i
    constructor
    · rw [(hrep i).2 ℓ hl, h₀]
      simp only [h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hstep
    rw [(hrep i).1]
    exact (diag_trace _ hH _ _ hz hw).trans_eq (congrArg (C * ·) hsum)
  · filter_upwards [he] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le _) hx.2.1
  intro s t m hm hfloor
  filter_upwards [hfloor] with x hx
  rw [pow_succ, pow_mul]
  exact (mul_le_mul (pow_le_pow_left₀ hm.le hx.1 n) hx.2 hm.le
    (pow_nonneg (hm.le.trans hx.1) _)).trans_eq (by unfold k; rw [mul_pow]; ring)

end DifferentialGeometry.PDE.RicciFlow
end
