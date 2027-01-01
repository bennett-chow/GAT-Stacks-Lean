/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.LinearAlgebra.Vandermonde
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingEmbedding

/-! # Pure metric tests determine all mixed cofactor traces -/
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

/-- At the n + 1 nonnegative integer parameters take the pure
cofactor traces for the metric with entries 1 + r b and 1 + r a.
All tests use the same piece, measure and charts. -/
def nativeDiscPureTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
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
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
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

/-- Recover the mixed cofactor traces and their integration identities
from the pure metrics by a finite linear combination at each index. -/
def nativeDiscMarkingPolarizationContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ), (∀ y, ‖V y‖ = 1) → 0 < t → t ≤ 1 →
    nativeDiscPureTrace h σ j V o n t → nativeDiscProjectiveTrace h σ j V o n t

private lemma pure_recover (n : ℕ) :
    ∃ C : Fin (n + 1) → Fin (n + 1) → ℝ, ∀ (g f : Fin (n + 1) → ℝ),
      (∀ r, g r = ∑ i : Fin (n + 1),
        (r.val : ℝ) ^ i.val * ((n.choose i.val : ℝ) * f i)) →
      ∀ i, (∑ r, C i r * g r) = f i := by
  let x := fun i : Fin (n + 1) => (i.val : ℝ)
  let A := Matrix.vandermonde x
  have hi : Function.Injective x := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  refine ⟨fun i r => (n.choose i.val : ℝ)⁻¹ * A⁻¹ i r, ?_⟩
  intro g f hg i
  let F := fun j : Fin (n + 1) => (n.choose j.val : ℝ) * f j
  have he : g = A.mulVec F := funext hg
  have hl : (A⁻¹).mulVec g = F := by
    rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hd, Matrix.one_mulVec]
  have hn : (n.choose i.val : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero_iff.mpr (Nat.le_of_lt_succ i.isLt)
  simp only [mul_assoc, ← Finset.mul_sum]
  change (n.choose i.val : ℝ)⁻¹ * ((A⁻¹).mulVec g i) = f i
  rw [hl]
  exact inv_mul_cancel_left₀ hn _

private lemma pure_mass (n : ℕ) (x : ℝ) :
    (∑ i : Fin (n + 1), x ^ i.val * n.choose i.val) = (1 + x) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i * n.choose i), add_comm 1 x, add_pow]
  simp only [one_pow, mul_one]

private lemma pure_moment (n : ℕ) (x : ℝ) :
    (∑ i : Fin (n + 1), x ^ i.val * n.choose i.val * (i.val : ℝ)) =
      n * x * (1 + x) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i * (n + 1).choose i * (i : ℝ)),
      Finset.sum_range_succ', Nat.add_sub_cancel, ← pure_mass,
      Fin.sum_univ_eq_sum_range (fun i => x ^ i * n.choose i), Finset.mul_sum]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (((n + 1).choose (i + 1) : ℕ) : ℝ) * (↑(i + 1 : ℕ) : ℝ) =
        (↑(n + 1 : ℕ) : ℝ) * n.choose i := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
    rw [mul_assoc, hi, pow_succ]
    ring

private lemma pure_scalar (n : ℕ) (a b r u v : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hv : n = 0 → v = 0) :
    (1 + r * a) ^ n / (n + 1 : ℝ) * u +
      (1 + r * b) / (1 + r * a) * ((1 + r * a) ^ n / (n + 1 : ℝ)) * v =
    ∑ i : Fin (n + 1), r ^ i.val * ((n.choose i.val : ℝ) *
      (a ^ i.val / (n + 1 : ℝ) * u +
        ((n : ℝ) - i.val + i.val * (b / a)) * (a ^ i.val / (n + 1 : ℝ)) / n * v)) := by
  by_cases hn : n = 0
  · subst n
    simp [hv rfl]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let A := (u + v) / (n + 1 : ℝ)
  let B := (b / a - 1) * v / ((n + 1 : ℝ) * n)
  trans (∑ i : Fin (n + 1), (r * a) ^ i.val * n.choose i.val) * A +
      (∑ i : Fin (n + 1), (r * a) ^ i.val * n.choose i.val * (i.val : ℝ)) * B
  · rw [pure_mass, pure_moment]
    have h : 0 < 1 + r * a := by positivity
    have he : (1 + r * a) ^ (n - 1) = (1 + r * a) ^ n / (1 + r * a) := by
      rw [eq_div_iff h.ne', ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    rw [he]
    unfold A B
    field_simp
    ring
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold A B
  rw [mul_pow]
  field_simp
  ring

private lemma pure_component {n : ℕ} (C : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hc : ∀ (g f : Fin (n + 1) → ℝ),
      (∀ r, g r = ∑ i : Fin (n + 1),
        (r.val : ℝ) ^ i.val * ((n.choose i.val : ℝ) * f i)) →
      ∀ i, (∑ r, C i r * g r) = f i)
    (a b u : ℝ) (v : Fin n → ℝ) (g : Fin (n + 1) → ℝ) (ha : 0 < a)
    (hg : ∀ r : Fin (n + 1),
      let z := (1 + r.val * a) ^ n / (n + 1 : ℝ)
      g r = z * u + (1 + r.val * b) / (1 + r.val * a) * z * (∑ l, v l)) :
    ∀ i : Fin (n + 1), let z := a ^ i.val / (n + 1 : ℝ)
      (∑ r, C i r * g r) = z * u +
        ((n : ℝ) - i.val + i.val * (b / a)) * z / n * (∑ l, v l) := by
  apply hc g (fun i => a ^ i.val / (n + 1 : ℝ) * u +
    ((n : ℝ) - i.val + i.val * (b / a)) * (a ^ i.val / (n + 1 : ℝ)) / n * (∑ l, v l))
  intro r
  exact (hg r).trans (pure_scalar n a b _ u _ ha (Nat.cast_nonneg _) (by
    intro he
    subst n
    simp))

private lemma pure_symmetry {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {n : ℕ} (c : Fin n → ℝ) (f g : X → ℝ) (T S : Fin n → X → ℝ)
    (hs : ∀ i, Integrable (fun x => f x * T i x) σ ∧ Integrable (fun x => g x * S i x) σ ∧
      (∫ x, f x * T i x ∂σ) = ∫ x, g x * S i x ∂σ) :
    Integrable (fun x => f x * ∑ i, c i * T i x) σ ∧
    Integrable (fun x => g x * ∑ i, c i * S i x) σ ∧
    (∫ x, f x * ∑ i, c i * T i x ∂σ) = ∫ x, g x * ∑ i, c i * S i x ∂σ := by
  have h₁ (i) := (hs i).1.const_mul (c i)
  have h₂ (i) := (hs i).2.1.const_mul (c i)
  simp only [Finset.mul_sum, mul_left_comm (f _) (c _), mul_left_comm (g _) (c _)]
  refine ⟨integrable_finsetSum _ (fun i _ => h₁ i),
    integrable_finsetSum _ (fun i _ => h₂ i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, (hs i).2.2]

open private height_range from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeight

/-- Recover each cofactor with fixed real coefficients and apply the
same coefficients to the reference and test traces before integration. -/
theorem native_disc_marking_polarization : nativeDiscMarkingPolarizationContract := by
  intro F _ _ Y _ _ _ h X _ σ j k V o n t hV ht ht' hp
  obtain ⟨T, R, hsym, hpiece⟩ := hp
  obtain ⟨C, hc⟩ := pure_recover n
  let S := fun i f x => ∑ r, C i r * T r f x
  let U := fun i x => ∑ r, C i r * R r x
  refine ⟨S, U, ?_, ?_⟩
  · intro i
    refine ⟨integrable_finsetSum _ fun r _ => (hsym r).1.const_mul (C i r), ?_⟩
    intro f g hf hg
    exact pure_symmetry (C i) (f ∘ j) (g ∘ j) (fun r => T r g) (fun r => T r f)
      (fun r => (hsym r).2 f g hf hg)
  filter_upwards [hpiece] with x hx
  obtain ⟨G, p, hg, he, hi, htr⟩ := hx
  refine ⟨G, p, hg, he, hi, ?_⟩
  intro Z hz hz' he' D v hv horth b i
  let a := 1 / (1 - (1 - t ^ 2) * ‖inner ℂ (V o) (V (j x))‖ ^ 2)
  have ha : 0 < a := by
    have hm := norm_inner_le_norm (𝕜 := ℂ) (V o) (V (j x))
    rw [hV, hV, mul_one] at hm
    exact one_div_pos.mpr (height_range ht ht'
      ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hm⟩).1
  have hl := htr Z hz hz' he' v hv horth
  let H := fun l => pullbackMetricCoefficients h G p (v l) (v l)
  refine ⟨pure_component C hc a b (H 0) (fun l => H l.succ)
    (fun r => R r x) ha (fun r => (hl r).1) i, ?_⟩
  intro f hf
  let L := fun l => nativeDiscLevi (f ∘ G) p (v l)
  exact pure_component C hc a b (L 0) (fun l => L l.succ)
    (fun r => T r f x) ha (fun r => (hl r).2 f hf) i

end DifferentialGeometry.PDE.RicciFlow
end
