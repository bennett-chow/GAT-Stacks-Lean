import Center
import TermCounting
import AlternatingTrace
import Mixed

/-! Apply the curvature and Bianchi identities to the actual unit sphere bundle. -/
noncomputable section
set_option maxHeartbeats 3200000
open Bundle Manifold Module DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank
variable {n m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)


def rawMixed (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :=
  ∑ τ : Perm (Fin (n+1)), sign τ • pairedVolume g o 0 k (base p)
    (mixedArgs k (projected g p X) (vertical g p X) τ)

def rawNormal (k : ℕ) (hk : 2*k+1 < n+1) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :=
  ∑ τ : Perm (Fin (n+1)), sign τ • pairedVolume g o 2 k (base p)
    (firstPair k hk (projected g p X) (vertical g p X) (vec p) (onNormal g p) τ)

theorem tensor_sum (k : ℕ) (hk : 2*k < n+1) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :
    (∑ τ : Perm (Fin (n+1)), sign τ • tensorAndVector k g o p (X ∘ τ)) =
      rawMixed k g o p X := by
  let P := projected g p X
  let W := vertical g p X
  let A := pairedVolume g o 1 k
  let F : Fin (n+1) → Fin (n+1) → TangentSpace I (base p) := fun i j =>
    if i.val = 0 then vec p else if i.val ≤ 2*k then P j else W j
  have hF (i j : Fin (n+1)) : F 0 i = F 0 j := by simp [F]
  have hp (i : Fin (n+1)) (hi : 0 < i.val) (h : i.val ≤ 2*k) : F i = P := by
    funext t
    simp only [F,ite_eq_right (Nat.ne_of_gt hi),ite_eq_left h]
  have H := bianchi_pairs g o (base p) P k hk F hF hp (fun _ => 1) (by intros; rfl)
  simp only [one_mul] at H
  simp only [tensor_center,smul_add,Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) H (vector_term g o k hk (base p) P W (vec p))).trans (zero_add _)

theorem all_curve_terms (k : ℕ) (hk : 2*k+1 < n+1) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :
    (∑ τ : Perm (Fin (n+1)), sign τ • curvatureSlots k g o p (X ∘ τ)) =
      ((n-2*k : ℕ) : ℝ) * rawNormal k hk g o p X := by
  simp_rw [curve_center]
  exact curve_count g o k hk (base p) (projected g p X) (vertical g p X) (vec p) (onNormal g p)

theorem reduce_normal (k : ℕ) (hk : 2*k+1 < n+1) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :
    rawMixed (k+1) g o p X = -2 * ((k : ℝ)+1) * rawNormal k hk g o p X :=
  alternating_trace g o (base p) (vec p) p.2 k hk (projected g p X) (vertical g p X)
    (fun i => tautologicalCovariantDerivative_orthogonal g p (X i))

theorem normalize_mixed (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin (n+1) → SFiber) :
    mixed k g o p X = (1 / (2^k : ℝ)) * rawMixed k g o p X := by
  change (((n+1).factorial : ℝ) / (2^k : ℝ)) *
    ((Fintype.card (Perm (Fin (n+1))) : ℝ)⁻¹ * rawMixed k g o p X) = _
  rw [Fintype.card_perm,Fintype.card_fin]
  have hn : ((n+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
end IndexTheory.EvenRank
