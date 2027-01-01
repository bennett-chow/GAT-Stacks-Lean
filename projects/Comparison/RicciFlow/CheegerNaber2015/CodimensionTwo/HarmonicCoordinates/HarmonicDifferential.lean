import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.CoordinateJet
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-! Local harmonic coordinates obtained from approximation of the cotangent basis. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.L2
  Geometry.Riemannian.BonnetMyers
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

private theorem euclidean_norm_le_sum_abs {n : ℕ} (v : Euc n) : ‖v‖ ≤ ∑ i, |v i| := by
  have h : v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply, mul_ite]
  calc
    ‖v‖ = ‖∑ i : Fin n, v i • EuclideanSpace.single i 1‖ := congrArg norm h
    _ ≤ ∑ i : Fin n, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le ..
    _ = _ := by simp [norm_smul]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

omit [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem sqrt_metric_quadratic_le_model_norm (g : SmoothRiemannianMetric (𝓡 n) M)
    (p : M) (v : TangentSpace (𝓡 n) p) :
    Real.sqrt (g.inner p v v) ≤ Real.sqrt ‖g.inner p‖ * ‖v‖ := by
  have hb := (g.inner p).le_opNorm₂ v v
  have h₁ : g.inner p v v ≤ ‖g.inner p‖ * (‖v‖ * ‖v‖) := by
    simpa only [← mul_assoc] using (le_abs_self (g.inner p v v)).trans hb
  refine (Real.sqrt_le_sqrt h₁).trans_eq ?_
  rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul_self (norm_nonneg _)]

set_option maxHeartbeats 600000 in
-- Unfolding bundle derivatives in the scalar projection chain rule is expensive here.
/-- On a complete smooth manifold with a global lower Ricci bound, every
point has an open neighborhood carrying an actual smooth harmonic tuple
with invertible differential at that point. -/
theorem exists_harmonic_tuple_isInvertible_mfderiv (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ B : M → Euc n,
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ B U ∧
      (∀ i : Fin n, ∀ z ∈ U, laplacian (LeviCivita g) g (fun y => B y i) z = 0) ∧
      (mfderiv (𝓡 n) (𝓡 n) B p).IsInvertible := by
  classical
  let A := Real.sqrt ‖g.inner p‖
  let η := 1 / (2 * ((n : ℝ) + 1) * (A + 1))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  choose f _ hdf hΔ using exists_laplacian_zero_coordinate_jet g p
  choose U hU hp b hb hbh hnear using fun i : Fin n =>
    exists_local_harmonic_approximation_of_laplacian_eq_zero hn g hg p hq hRic (f i) (hΔ i) hη
  let V := ⋂ i, U i
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hpV : p ∈ V := mem_iInter.mpr hp
  have hsub (i : Fin n) : V ⊆ U i := iInter_subset _ i
  let B := euclideanTuple b
  have hB : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B V :=
    HorizontalLift.contMDiffOn_euclideanTuple (fun i => (hb i).mono (hsub i))
  refine ⟨V, hV, hpV, B, hB, fun i z hz => hbh i z (hsub i hz), ?_⟩
  let T : (Euc n) →L[ℝ] (Euc n) := mfderiv (𝓡 n) (𝓡 n) B p
  have hBT := (hB.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  have hcoord (v : Euc n) (i : Fin n) : |v i - (T v) i| ≤ η * A * ‖v‖ := by
    let P := (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ)
    have hchain := DFunLike.congr_fun (P.hasMFDerivAt.comp p hBT.hasMFDerivAt).mfderiv v
    have hbi : mvfderiv (𝓡 n) (b i) p v = (T v) i := hchain
    let w := fun z => (f i).val z - b i z
    have hw : mvfderiv (𝓡 n) w p v = v i - (T v) i := by
      change mvfderiv (𝓡 n) (((f i).val : M → ℝ) - b i) p v = _
      rw [_root_.mvfderiv_sub ((f i).val.contMDiff.mdifferentiable (by simp) p)
        (((hb i).contMDiffAt ((hU i).mem_nhds (hp i))).mdifferentiableAt (by simp))]
      change mvfderiv (𝓡 n) (f i).val p v - mvfderiv (𝓡 n) (b i) p v = _
      rw [hbi, show mvfderiv (𝓡 n) (f i).val p v = v i from DFunLike.congr_fun (hdf i) v]
    rw [← hw]
    have heq : mvfderiv (𝓡 n) w p v = g.inner p (gradFun g w p) v :=
      (gradFun_metricDual_mvfderiv g w p v).symm
    rw [heq]
    have hcs := g.abs_metric_inner_le_sqrt_metric_quadratic p (gradFun g w p) v
    exact hcs.trans ((mul_le_mul (hnear i).le (sqrt_metric_quadratic_le_model_norm g p v)
      (Real.sqrt_nonneg _) hη.le).trans_eq (mul_assoc _ _ _).symm)
  have hcoef : (n : ℝ) * (η * A) < 1 := by
    change _ * ((1 / _) * _) < 1
    have hden : 0 < 2 * ((n : ℝ) + 1) * (A + 1) := by positivity
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hA, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  change T.IsInvertible
  apply Coordinates.isInvertible_of_norm_id_sub_lt (T := T)
  apply lt_of_le_of_lt _ hcoef
  apply (ContinuousLinearMap.id ℝ (Euc n) - T).opNorm_le_bound (by positivity)
  intro v
  change ‖((ContinuousLinearMap.id ℝ (Euc n) - T) v : Euc n)‖ ≤ _
  refine (euclidean_norm_le_sum_abs _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, η * A * ‖v‖ := Finset.sum_le_sum fun i _ => hcoord v i
    _ = _ := by simp; ring

end DifferentialGeometry
