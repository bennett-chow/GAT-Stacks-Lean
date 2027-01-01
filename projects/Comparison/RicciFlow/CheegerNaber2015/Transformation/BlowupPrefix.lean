/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.PrefixMixed
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ImprovingRescaledPrefix

/-!
# Improving coordinates for the actual rescaled prefix

The induction hypothesis supplies triangular splittings at each fixed target accuracy
on the original half-ball. Diagonal selection and rescaling give the radius-two
prefix normalization required by the expanding correction theorem.
-/

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology Matrix

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Fixed-tolerance transformations of the original prefix yield a single sequence of
positive triangular reference changes for the prefix of the actual full blowup. -/
theorem exists_improving_prefix_of_original_transformations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (x : ∀ i, M i) {k : ℕ}
    (u : ∀ i, Fin (k + 1) → M i → ℝ) (s r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hrzero : Tendsto r atTop (𝓝 0)) (hsr : ∀ᶠ i in atTop, s i ≤ r i)
    (A : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hAt : ∀ i, (A i).IsLowerTriangular)
    (hAp : ∀ i a, 0 < A i a a)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → s i ≤ t →
      ∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧ (∀ a, 0 < C a a) ∧
        IsComponentSplittingOnBall (g i) (fun a y => ∑ b, C a b * u i b.castSucc y) (x i) t ε) :
    let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
    let v := fun i a y => ∑ b, A i a b * ((r i)⁻¹ * (u i b y - u i b (x i)))
    ∃ C : ℕ → Matrix (Fin k) (Fin k) ℝ, (∀ i, (C i).IsLowerTriangular ∧ ∀ a, 0 < C i a a) ∧
      HasImprovingReferenceSplittings g' x (fun i a y => ∑ b, C i a b * v i b.castSucc y) := by
  dsimp only
  obtain ⟨δ, C, B, _, hd, hC, hsplit⟩ := exists_improving_rescaled_prefix_normalizations
    M g x (Nat.le_succ k) u s r (fun _ => 1 / 2) hr hsr A hAt hAp hgood
  have hinv : Tendsto (fun i => (r i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hrzero, Eventually.of_forall hr⟩)
  have hcap (R : ℝ) : ∀ᶠ i in atTop, R ≤ (1 / 2) / r i := by
    filter_upwards [hinv.eventually (eventually_ge_atTop (2 * R))] with i hi
    rw [div_eq_mul_inv]
    linarith
  refine ⟨C, fun i => ⟨(hC i).1, (hC i).2.1⟩, ?_, ?_⟩
  · refine ⟨δ, hd, ?_⟩
    filter_upwards [hsplit, hcap 2] with i hi h2
    have hh := (hi 2 ⟨le_rfl, h2⟩).2.2
    have hcast (b : Fin k) : Fin.castLE (Nat.le_succ k) b = b.castSucc := rfl
    simpa [(hC i).2.2, Matrix.one_apply, hcast] using hh
  · intro R hR
    refine ⟨δ, hd, ?_⟩
    filter_upwards [hsplit, hcap R] with i hi hRR
    obtain ⟨ht, hp, hv⟩ := hi R ⟨hR, hRR⟩
    refine ⟨B i R, ?_, hv⟩
    rw [Matrix.det_of_isLowerTriangular _ ht]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => (hp a).ne')

end DifferentialGeometry
