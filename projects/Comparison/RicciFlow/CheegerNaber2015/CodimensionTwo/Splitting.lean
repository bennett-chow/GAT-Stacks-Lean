import RicciFlow.CheegerNaber2015.Slicing.Covering.SlicingTheorem
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingRescaling

/-! Actual rescaled good fibers in Theorem 5.2. -/

noncomputable section
open Manifold Set Matrix
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry
open Geometry.Riemannian

local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- The original tuple after translation by the fiber value, distance
rescaling by t⁻¹, and one linear target normalization. -/
def normalizedFiberTuple {M : Type*} {k : ℕ} (u : Fin k → M → ℝ) (s : Euc k)
    (t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) (x : M) : ℝ :=
  ∑ j, A a j * (t⁻¹ * (u j x - s j))

/-- Invertible changes of target and simultaneous distance rescaling
identify the original slice exactly with the new zero fiber. -/
theorem normalizedFiberTuple_zero_iff {M : Type*} {k : ℕ} (u : Fin k → M → ℝ)
    (s : Euc k) {t : ℝ} (ht : 0 < t) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A) (x : M) :
    (∀ a, normalizedFiberTuple u s t A a x = 0) ↔ euclideanTuple u x = s := by
  constructor
  · intro h
    let v := fun j => t⁻¹ * (u j x - s j)
    have heq : A.mulVec v = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact funext h
    have hv := Matrix.mulVec_injective_iff_isUnit.mpr hA heq
    apply PiLp.ext
    intro a
    exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hv a)).resolve_left (inv_ne_zero ht.ne'))
  · intro h a
    have he (j : Fin k) : u j x = s j := congrArg (fun z : Euc k => z j) h
    simp [normalizedFiberTuple, he]

/-- For a good value of the original slicing map, every radius R in the
rescaled ball has a positive lower triangular correction. The universal
bound tR≤1 is in the original coordinates, and all corrected maps have the
same original zero fiber. -/
theorem IsSlicingGoodValueSet.exists_rescaled_splitting_on_fiber
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Eucl n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (Eucl n) M} {u : Fin k → M → ℝ} {p x : M} {ε : ℝ}
    {G : Set (Euc k)} (hG : IsSlicingGoodValueSet g p u ε G)
    (hx : x ∈ riemannianBallOf g p 1) {s : Euc k} (hs : s ∈ G) (hxs : euclideanTuple u x = s)
    {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (htR : t * R ≤ 1) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, IsUnit A ∧ A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧
      IsComponentSplittingOnBall (scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g)
        (normalizedFiberTuple u s t A) x R ε ∧
      ∀ y, (∀ a, normalizedFiberTuple u s t A a y = 0) ↔ euclideanTuple u y = s := by
  obtain ⟨_, _, _, _, hscale⟩ := hG
  obtain ⟨A, hA, htri, hdiag, hu⟩ := hscale x hx (hxs ▸ hs) (t * R) (mul_pos ht hR) htR
  refine ⟨A, hA, htri, hdiag, ?_, normalizedFiberTuple_zero_iff u s ht hA⟩
  have h := (componentSplitting_matrix_centered_scaling_iff A (fun j => s j)
    (sq_pos_of_pos (inv_pos.mpr ht))).mpr hu
  rw [Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_mul_cancel_left₀ ht.ne'] at h
  exact h

end DifferentialGeometry
