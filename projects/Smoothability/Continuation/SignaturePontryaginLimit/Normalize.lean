import Continuation.SignaturePontryaginLimit.Homogeneity
import Continuation.SignaturePontryaginLimit.Columns
import Continuation.SignaturePontryaginLimit.Tail

/-! The genuine diagonal unit-column estimate gives a center-uniform signed trace remainder. -/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory.Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M]
local notation "I₄" => 𝓘(ℝ, Euclidean4)
private local instance (x : M) : NormedAddCommGroup (TangentSpace I₄ x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I₄ x) := tangentSpaceNormedSpace x

/-- The actual diagonal heat column minus its order-six radial Gaussian column. -/
def twoFormHeatDiagonalColumnError (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) (p : M) (t : ℝ) (ht : 0 < t)
    (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ) : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ :=
  twoFormHeatKernel g o t ht p p a - ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
    ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p

private theorem column_smul (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (p : M) (t : ℝ) (ht : 0 < t) (r : ℝ) (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatDiagonalColumnError g o p t ht (r • a) = r •
        twoFormHeatDiagonalColumnError g o p t ht a := by
  unfold twoFormHeatDiagonalColumnError
  have he (j : ℕ) := (radialHeatCoefficientSection_eventually_smul g p j r a).self_of_nhds
  have hsum : (∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j (r • a) p) =
      r • ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [he j]
      exact smul_comm _ _ _
  rw [map_smul, hsum, smul_sub, smul_comm r ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2))]

omit [T2Space M] [CompactSpace M] in
private theorem fiber_energy_smul (g : SmoothRiemannianMetric I₄ M) (p : M)
    (r : ℝ) (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g p).inner (r • a) (r • a) = r ^ 2 * (twoFormMetricData g p).inner a a := by
  simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem column_error_radius_two (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) (p : M) (t : ℝ) (ht : 0 < t) (A : ℝ)
    (h : ∀ a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g p).inner a a ≤ 1 →
      let z := twoFormHeatDiagonalColumnError g o p t ht a
      (twoFormMetricData g p).inner z z ≤ (A * t) ^ 2)
    (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ) (ha : (twoFormMetricData g p).inner a a ≤ 2) :
    let z := twoFormHeatDiagonalColumnError g o p t ht a
    (twoFormMetricData g p).inner z z ≤ (Real.sqrt 2 * A * t) ^ 2 := by
  let r := Real.sqrt 2
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v := r⁻¹ • a
  have hv : (twoFormMetricData g p).inner v v ≤ 1 := by
    change (twoFormMetricData g p).inner (r⁻¹ • a) (r⁻¹ • a) ≤ 1
    rw [fiber_energy_smul, inv_pow, hr2]
    linarith
  have he : r • v = a := smul_inv_smul₀ hr a
  let err := twoFormHeatDiagonalColumnError g o p t ht
  have hz : err a = r • err v := (congrArg err he.symm).trans (column_smul g o p t ht r v)
  change (twoFormMetricData g p).inner (err a) (err a) ≤ (r * A * t) ^ 2
  rw [hz, fiber_energy_smul]
  calc
    _ ≤ r ^ 2 * (A * t) ^ 2 := mul_le_mul_of_nonneg_left (h v hv) (sq_nonneg _)
    _ = _ := by ring

/-- A uniform O(t) error on the actual ordered unit ball of initial covectors gives the
uniform O(t) remainder for the genuine kernel trace and the intrinsic curvature density. -/
theorem exists_uniform_starTrace_error_of_unit_columns
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ (p : M) (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g p).inner a a ≤ 1 → ∀ (t : ℝ) (ht : 0 < t), t < 1 →
      let z := twoFormHeatDiagonalColumnError g o p t ht a
      (twoFormMetricData g p).inner z z ≤ (A * t) ^ 2) :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t), t < 1 → ∀ p : M,
      |LinearMap.trace ℝ (TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap -
        metricSignatureDensity4 g o p| ≤ C * t := by
  classical
  choose B hB hcoeff using fun j : Fin 7 => exists_uniform_diagonal_radial_energy_bound g (j : ℕ) 2
  let K := max (Real.sqrt 2 * A) (1 + ∑ j, B j)
  have hs : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  have h1 : 1 ≤ K := (le_add_of_nonneg_right hs).trans (le_max_right _ _)
  have hK : 0 ≤ K := zero_le_one.trans h1
  have hK2 : K ≤ K ^ 2 := by nlinarith
  refine ⟨6 * K + (1 / (4 * Real.pi) ^ 2) * ((6 : ℝ) * (6 * K)), fun t ht ht1 p => ?_⟩
  apply abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_of_column_bound
    g o p 6 (by norm_num) K hK _ t ht ht1
  intro a ha
  constructor
  · intro j hj
    let i : Fin 7 := ⟨j, by omega⟩
    have hb : B i ≤ ∑ l, B l := Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ i)
    exact (hcoeff i p a ha).trans (hb.trans ((le_add_of_nonneg_left zero_le_one).trans
      ((le_max_right _ _).trans hK2)))
  · intro s hs hs1
    have hE := column_error_radius_two g o p s hs A (fun b hb => h p b hb s hs hs1) a ha
    exact hE.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) hs.le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) 2)

end IndexTheory.Analysis
