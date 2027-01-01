/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceSystem

/-! # Finite affine equations and transport of local discs -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Finite identities for the equations in affine coordinates.
Only the selected kernel is needed in the identity. -/
def nativeDiscPieceRows {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ) : Prop :=
  ∃ (k m : ℕ) (F : (Fin n → ℂ) → Fin k → ℂ) (Q : (Fin n → ℂ) → Fin m → ℂ)
    (D : (Fin n → ℂ) → ℂ) (R : (Fin n → ℂ) → Fin m → Fin n → Fin m → ℂ),
    ContDiffAt ℂ 2 F a ∧ ContDiffAt ℂ 2 Q a ∧ Function.Surjective (fderiv ℂ F a) ∧
    ContinuousAt D a ∧ D a ≠ 0 ∧ ContinuousAt R a ∧
    ∀ᶠ y in 𝓝 a, (y ∈ X ↔ F y = 0 ∧ Q y = 0) ∧
      ∀ v, fderiv ℂ F y v = 0 → ∀ i, D y * fderiv ℂ Q y v i =
        ∑ l, v l * ∑ b, R y i l b * Q y b

/-- Transport a disc from a local affine presentation.
The map into the affine patch is only used to select its endpoints. -/
def nativeDiscPieceRowsContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (S U : Set N) (x : N) (n : ℕ) (X : Set (Fin n → ℂ))
    (u : N → Fin n → ℂ) (r : (Fin n → ℂ) → N),
    U ∈ 𝓝 x → u x ∈ X → Tendsto u (𝓝[S] x) (𝓝[X] (u x)) →
    r (u x) = x → (∀ᶠ y in 𝓝[S] x, r (u y) = y) →
    ContDiffAt ℂ 2 r (u x) → (∀ᶠ z in 𝓝[X] (u x), r z ∈ S) →
    nativeDiscPieceRows X (u x) →
    ∀ᶠ y in 𝓝[S] x, ∃ G : ℂ → N, G 0 = x ∧ G 1 = y ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 2, ContDiffAt ℂ 2 G z ∧ G z ∈ U ∧ G z ∈ S

private lemma finite_sum_bound {n : ℕ} (a b : Fin n → ℂ) :
    ‖∑ i, a i * b i‖ ≤ n * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ∑ _ : Fin n, ‖a‖ * ‖b‖ := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

private lemma finite_rows_bound {m n : ℕ} (R : Fin m → Fin n → Fin m → ℂ)
    (v : Fin n → ℂ) (q Q : Fin m → ℂ) (D : ℂ) (δ B : ℝ) (hd : 0 < δ) (he : δ ≤ ‖D‖)
    (hb : ‖R‖ ≤ B)
    (h : ∀ i, D * Q i = ∑ l, v l * ∑ b, R i l b * q b) :
    ‖Q‖ ≤ ((n : ℝ) * m * B / δ) * ‖q‖ * ‖v‖ := by
  have hb' := (norm_nonneg _).trans hb
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let w := fun l => ∑ b, R i l b * q b
  have hw : ‖w‖ ≤ m * B * ‖q‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro l
    have hr := (norm_le_pi_norm (R i) l).trans ((norm_le_pi_norm R i).trans hb)
    exact (finite_sum_bound _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ ‖D‖ * ‖Q i‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = ‖∑ l, v l * w l‖ := by rw [← norm_mul, h]
    _ ≤ n * ‖v‖ * ‖w‖ := finite_sum_bound _ _
    _ ≤ n * ‖v‖ * (m * B * ‖q‖) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp

private lemma rows_to_system {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ)
    (h : nativeDiscPieceRows X a) : nativeDiscPieceSystem X a := by
  obtain ⟨k, m, F, Q, D, R, hf, hq, hs, hd, hn, hr, he⟩ := h
  let δ := ‖D a‖ / 2
  let B := ‖R a‖ + 1
  have hp := norm_pos_iff.mpr hn
  have hδ : 0 < δ := half_pos hp
  refine ⟨k, m, F, Q, (n : ℝ) * m * B / δ, hf, hq, hs, ?_⟩
  filter_upwards [he, hd.norm.eventually (lt_mem_nhds (half_lt_self hp)),
    hr.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy hdy hry
  exact ⟨hy.1, fun _ v hv => finite_rows_bound (R y) v (Q y) (fderiv ℂ Q y v)
    (D y) δ B hδ hdy.le hry.le (hy.2 v hv)⟩

/-- Keep the entire disc in the neighborhood where the return map
is holomorphic and maps the affine locus to the original piece. -/
theorem native_disc_piece_rows : nativeDiscPieceRowsContract := by
  intro N _ _ S U x n X u r hu hx ht he hl hr hs h
  have h₁ := native_disc_piece_system X (u x) hx (rows_to_system X (u x) h)
  have h₂ : ∀ᶠ z in 𝓝 (u x), r z ∈ U := hr.continuousAt.preimage_mem_nhds (he.symm ▸ hu)
  let V := {z | ContDiffAt ℂ 2 r z ∧ r z ∈ U ∧ (z ∈ X → r z ∈ S)}
  have hv : V ∈ 𝓝 (u x) :=
    (hr.eventually (by decide)).and (h₂.and (eventually_nhdsWithin_iff.mp hs))
  filter_upwards [ht.eventually (native_disc_piece_disc X V (u x) hv h₁), hl] with y hy hy'
  obtain ⟨G, h₀, h₁', hG⟩ := hy
  refine ⟨r ∘ G, by rw [Function.comp_apply, h₀, he],
    by rw [Function.comp_apply, h₁', hy'], ?_⟩
  intro z hz
  obtain ⟨hd, ⟨hc, hu', hmem⟩, hx'⟩ := hG z hz
  exact ⟨hc.comp z hd, hu', hmem hx'⟩

end DifferentialGeometry.PDE.RicciFlow
end
