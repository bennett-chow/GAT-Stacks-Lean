/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.ChartBounds

/-! # A radius-two elliptic harmonic chart from pointwise errors of a full-rank tuple -/

noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection

variable {n : ℕ}
local notation "E" => Coordinates n

/-- Smallness of the first two invariant jets of the actual harmonic tuple gives one
inverse chart on the whole target ball. The compact-domain condition excludes boundary
preimages of its target and allows multiple sheets. -/
theorem exists_tolerance_for_harmonic_inverse_chart (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (u : Fin n → M → ℝ) {K : Set M}, IsCompact K → ∀ p : M, p ∈ K →
      (∀ j, u j p = 0) → ContinuousOn (euclideanTuple u) K →
      (∀ x ∈ K, euclideanTuple u x ∈ ball 0 R → x ∈ interior K) →
      (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u i) (interior K)) →
      (∀ i, ∀ x ∈ interior K, laplacian (LeviCivita g) g (u i) x = 0) →
      (∀ x ∈ interior K, ∀ i, Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ 2) →
      (∀ x ∈ interior K, ‖HorizontalLift.gram g u x - HorizontalLift.identity n‖ < η) →
      (∀ x ∈ interior K, HorizontalLift.hessianSum g u x < η) →
      HasEllipticChart g (1 / 2) 2 p R := by
  let θ := (1 / 2 : ℝ)
  let τ := 1 / (2000 * ((n : ℝ) + 1))
  have hθ : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨a, ha, hneigh⟩ := exists_inverseProfile_neighborhood n hτ hθ hθ1
  obtain ⟨C, hC, hDc⟩ := HorizontalLift.exists_profile_derivative_bound n hθ hθ1
  let b := 1 / (2000 * (R * (8 * C)))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro M _ _ _ _ g u K hK p hp hu0 hcont hbd hu hh hg hsmall hess
  let F := euclideanTuple u
  have hs x (hx : x ∈ interior K) := hneigh _ ((hsmall x hx).trans_le (min_le_left ..))
  have hw : ∀ x ∈ interior K, HorizontalLift.goodWeight g u hθ x ≠ 0 := fun x hx => (hs x hx).1
  have hreg : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ F (interior K) := by
    rintro ⟨x, hx⟩
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_interior hx (HorizontalLift.contMDiffOn_euclideanTuple hu)
      (isInvertible_mfderiv_tuple_of_weight isOpen_interior hu hθ hθ1 hx (hw x hx))
  obtain ⟨φ, hsrc, hctr, hinv, him⟩ := exists_partialDiffeomorph_of_interior_regular_values
    hK hcont hp (show F p = 0 from PiLp.ext hu0) hR hbd hreg
  have heval (z : Coordinates n) (hz : z ∈ ball 0 R) : z ∈ φ.source := hsrc.symm ▸ hz
  have hx z (hz : z ∈ ball 0 R) : φ z ∈ interior K := him (φ.map_source (heval z hz))
  have hent z (hz : z ∈ ball 0 R) (i j : Fin n) :
      |coefficient g φ i j z - if i = j then 1 else 0| ≤ τ := by
    rw [coefficient_inverseBranch_eq isOpen_interior hu hθ hθ1 φ hinv (heval z hz) (hx z hz)
      (hw _ (hx z hz))]
    exact (hs _ (hx z hz)).2 i j
  have hd z (hz : z ∈ ball 0 R) (i j k : Fin n) :
      |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ 8 * C * b :=
    (abs_partial_coefficient_inverseBranch_le isOpen_interior hu hθ le_rfl hC.le
      (fun P => (hDc P).1) hg φ hinv him hw (heval z hz) i j k).trans
        (mul_le_mul_of_nonneg_left ((hess _ (hx z hz)).le.trans (min_le_right ..)) (by positivity))
  have hτ0 : τ ≤ 1 / 2000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  have hτn : τ * n ≤ 1 / 2 := by
    dsimp [τ]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  have hbval : R * (8 * C * b) = 1 / 2000 := by dsimp [b]; field_simp
  refine ⟨φ.toOpenPartialHomeomorph, ⟨hR, heval, hctr,
    φ.contMDiffOn_toFun.mono heval, φ.contMDiffOn_invFun.mono ?_, ?_, ?_⟩, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact φ.map_source (heval z hz)
  · rintro i x ⟨z, hz, rfl⟩
    change laplacian (LeviCivita g) g (fun w => (φ.symm w) i) (φ z) = 0
    rw [hinv]
    exact hh i _ (hx z hz)
  · intro i j k
    have h1 := iSup_le (fun z : ball (0 : Coordinates n) R =>
      ENNReal.ofReal_le_ofReal (hent z z.property i j))
    have h2 := iSup_le (fun z : ball (0 : Coordinates n) R =>
      ENNReal.ofReal_le_ofReal (hd z z.property i j k))
    apply (add_le_add h1 (mul_le_mul' (le_refl (ENNReal.ofReal R)) h2)).trans
    rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add hτ.le (by positivity), hbval]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> intro z hz v
    all_goals
      have hle := quadratic_error_le_of_entrywise hτ.le (hent z hz) v
      have hn := mul_le_mul_of_nonneg_right hτn (sq_nonneg ‖v‖)
    · change (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
        g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v)
      nlinarith [(abs_le.mp hle).1, sq_nonneg ‖v‖]
    · change g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) ≤
        (2 : ℝ) ^ 2 * ‖v‖ ^ 2
      nlinarith [(abs_le.mp hle).2, sq_nonneg ‖v‖]

end DifferentialGeometry.HarmonicRadius
