import AngularDatum
import ChernCoefficients
import IndexTheory.Geometry.AngularFiberPullback
/-! The first summand of Chern's angular form in arbitrary rank. The contraction
uses the actual tautological covariant derivative. Generalizes the corresponding
proofs in IndexTheory.Geometry.AngularNumeratorZero and AngularFiberPullback. -/
open Bundle Manifold DifferentialGeometry Module
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory.AngularForm

variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The global smooth first angular numerator `Φ₀ = n! vol_g(u, θ, …, θ)`. -/
def leadingNumerator (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1)) :
    DifferentialForm SModel (MetricUnitTangent g) n := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; exact Nat.succ_pos _)
  exact (n.factorial : ℝ) • DifferentialForm.contractionAlongLinearMap
    (projection g) (tautologicalSection g) (tautologicalCovariantDerivative g)
    (metricVolumeForm g o)

theorem leadingNumerator_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin n → TangentSpace SModel p) :
    leadingNumerator g o p X = (n.factorial : ℝ) * metricVolumeFormAt g o (base p)
      (Matrix.vecCons (vec p) (fun i => tautologicalCovariantDerivative g p (X i))) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; exact Nat.succ_pos _)
  change (n.factorial : ℝ) * metricVolumeForm g o (base p)
    (Matrix.vecCons (vec p) (fun i => tautologicalCovariantDerivative g p (X i))) = _
  rw [metricVolumeForm_apply]

/-- Reversing the supplied orientation reverses the actual numerator. -/
theorem leadingNumerator_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) :
    leadingNumerator g o.opposite = -leadingNumerator g o := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro X
  rw [leadingNumerator_apply, metricVolumeFormAt_opposite]
  change (n.factorial : ℝ) * -(metricVolumeFormAt g o (base p) _) = -1 * (leadingNumerator g o p X)
  rw [leadingNumerator_apply]
  ring

omit [I.Boundaryless] [T2Space M] in
/-- A positive metric frame pulls the actual volume form back to the standard determinant. -/
private theorem volumeForm_positiveFrame (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    let L := ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
    (metricVolumeFormAt g o x).compContinuousLinearMap L =
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet := by
  dsimp only
  let L := ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
  let e := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
  have hL : (fun i => L (e i)) = b := by
    funext i
    change b.equivFun.symm (fun j => (EuclideanSpace.basisFun (Fin (n+1)) ℝ i) j) = b i
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    exact b.equivFun.symm_apply_eq.mpr (by ext j; simp [eq_comm])
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [((metricVolumeFormAt g o x).compContinuousLinearMap L).toAlternatingMap.eq_smul_basis_det e]
  change metricVolumeFormAt g o x (fun i => L (e i)) • e.det = e.det
  rw [hL, metricVolumeFormAt_apply_basis g o x b hb ho, one_smul]

private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
/-- In any positive orthonormal metric frame, Φ₀ is n! times the standard radial form. -/
theorem leadingNumerator_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (leadingNumerator g o) =
      (n.factorial : ℝ) • DifferentialForm.pullback
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet) := by
  let f := fiberParametrizationOfBasis g x b hb
  let L := ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
  have hθ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (X : TangentSpace (𝓡 n) v) :
      tautologicalCovariantDerivative g (f v) (mfderiv (𝓡 n) SModel f v X) =
        L (mfderiv (𝓡 n) (𝓡 (n+1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
          EuclideanSpace ℝ (Fin (n+1))) v X) := by
    rw [tautologicalCovariantDerivative_fiberParametrizationOfBasis]
    have hc := mvfderiv_comp_apply v
      (L.toContinuousLinearMap.mdifferentiableAt)
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) v) X
    have hd : mvfderiv (𝓡 (n+1)) L v.val = (L : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] TangentSpace I x) := by
      exact L.toContinuousLinearMap.mfderiv_eq
    exact hc.trans (congrArg (fun A => A (mfderiv (𝓡 n) (𝓡 (n+1))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1))) v X)) hd)
  apply ContMDiffSection.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro X
  change leadingNumerator g o (f v) (fun i => mfderiv (𝓡 n) SModel f v (X i)) = _
  rw [leadingNumerator_apply]
  simp only [hθ]
  have hval := congrArg (fun A => A (Fin.cons v.val (fun i =>
      mfderiv (𝓡 n) (𝓡 (n+1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
        EuclideanSpace ℝ (Fin (n+1))) v (X i)))) (volumeForm_positiveFrame g o x b hb ho)
  have hvec : (Fin.cons (vec (f v)) (fun i => L (mfderiv (𝓡 n) (𝓡 (n+1))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1))) v (X i)))) =
      (fun i => L ((Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n+1))) v.val (fun j => mfderiv (𝓡 n) (𝓡 (n+1))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1))) v (X j))) i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change (n.factorial : ℝ) * metricVolumeFormAt g o x (Fin.cons (vec (f v)) _) = _
  rw [hvec]
  exact congrArg (fun r : ℝ => (n.factorial : ℝ) * r) hval

end IndexTheory.AngularForm

namespace IndexTheory.EvenRank
open MeasureTheory
/-- Match the Euclidean sphere measure to the Stokes normalization. -/
theorem coefficient_sphere {n m : ℕ} (hd : n + 1 = 2*m) :
    coefficient m 0 * (n.factorial : ℝ) = 1 / sphereArea n := by
  have hm : 0 < m := by omega
  have h := fiber_normalization m hm
  rw [integral_const, Measure.toSphere_real_apply_univ, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin, ← hd, Nat.add_sub_cancel] at h
  rw [eq_div_iff (sphereArea_pos n).ne', mul_comm]
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin] at h
  let : MeasurableSpace (EuclideanSpace ℝ (Fin (n+1))) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin (n+1))) := ⟨rfl⟩
  rw [sphereArea, measureReal_def, InnerProductSpace.volume_ball, finrank_euclideanSpace, Fintype.card_fin]
  simpa only [Nat.cast_add, Nat.cast_one] using h
end IndexTheory.EvenRank
