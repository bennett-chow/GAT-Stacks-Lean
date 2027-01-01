import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Components

/-! # Harmonic-coordinate metric equation with general Ricci forcing -/
noncomputable section
open Set Metric Manifold
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ} {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem IsChart.grad_linearCoordinate_eq_sum (h : IsChart g o r φ) (z : coordinateBall n r)
    (i : Idx) : (gradFun h.coordinateMetric (linearCoordinate i) z : E) =
      (∑ a, h.inverseEntry i a z • modelBasis n a : E) := by
  let b := modelBasis n
  let q := h.coordinateMetric
  let X : E := gradFun q (linearCoordinate i) z
  have hc (a : Idx) : b.repr X a = h.inverseEntry i a z := by
    change b.coord a X = q.inner z X (gradFun q (linearCoordinate a) z)
    rw [inner_gradFun_right]
    have he : (b.coord a).toContinuousLinearMap =
        mfderiv (𝓡 n) 𝓘(ℝ) (linearCoordinate a) z := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro j
      change b.repr (b j) a = mfderiv (𝓡 n) 𝓘(ℝ) (linearCoordinate a) z (modelBasis n j)
      rw [← partialDeriv_parameterScalar z j (contMDiff_linearCoordinate a),
        ← (partialDeriv_eqOn (scalarOnE_eq_parameterScalar z (linearCoordinate a)) j) z.property,
        partialDeriv_linearCoordinate z a j z.property]
      rw [b.repr_self_apply]
      by_cases haj : a = j <;> simp [haj, eq_comm]
    exact congrArg (fun T : E →L[ℝ] ℝ => T X) he
  change (X : E) = ∑ a, h.inverseEntry i a z • b a
  apply (b.sum_repr X).symm.trans
  exact Finset.sum_congr rfl fun a _ => congrArg (· • b a) (hc a)

def IsChart.raisedRicci (h : IsChart g o r φ) : MatrixField n := fun i j x =>
  ∑ a, ∑ b, h.principal i a x * h.principal j b x * h.ricciComponent ![a, b] x

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem IsChart.raisedRicci_eq (h : IsChart g o r φ) (z : coordinateBall n r) (i j : Idx) :
    h.raisedRicci i j z = ricciTensor h.coordinateMetric z
      (gradFun h.coordinateMetric (linearCoordinate i) z)
      (gradFun h.coordinateMetric (linearCoordinate j) z) := by
  rw [h.grad_linearCoordinate_eq_sum z i, h.grad_linearCoordinate_eq_sum z j]
  let B : E →L[ℝ] E →L[ℝ] ℝ := ricciTensor h.coordinateMetric z
  change _ = B (∑ a, h.inverseEntry i a z • modelBasis n a)
    (∑ a, h.inverseEntry j a z • modelBasis n a)
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  unfold IsChart.raisedRicci
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [IsChart.principal, parameterScalar_apply, IsChart.ricciComponent, h.parameterRicci_eq]
  change _ * _ * B (modelBasis n a) (modelBasis n b) = _
  ring

def metricRicciSource (Q A : MatrixField n) (Γ : ConnectionField n) (R : MatrixField n) :
    MatrixField n := fun i j x =>
  -(∑ b, (∑ a, (Q i a x * (2 * inverseHessianPairing A Γ a b x + 2 * R a b x) +
    2 * parameterGradientPair A (Q i a) (A a b) x)) * Q b j x)

variable [NeZero (Module.finrank ℝ (Coordinates n))] [SigmaCompactSpace M]

theorem IsChart.laplacian_inverseEntry_ricci (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : Idx) : laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric
      (h.inverseEntry i j) z = 2 * inverseHessianPairing h.principal h.parameterConnection i j z +
        2 * h.raisedRicci i j z := by
  have he := laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic h.coordinateMetric isOpen_univ
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn
    (fun y _ => h.harmonic_linearCoordinate i y) (fun y _ => h.harmonic_linearCoordinate j y)
    (mem_univ z)
  change laplacian _ _ (h.inverseEntry i j) z = _ at he
  rw [he, h.inner_hess_linearCoordinate, h.raisedRicci_eq]
  rfl

theorem IsChart.elliptic_covariant_ricci (h : IsChart g o r φ) {x : E} (hx : x ∈ U) (i j : Idx) :
    ∑ a, ∑ b, h.principal a b x * partialDeriv a (partialDeriv b (h.covariant i j)) x =
      metricRicciSource h.covariant h.principal h.parameterConnection h.raisedRicci i j x := by
  let z : coordinateBall n r := ⟨x, hx⟩
  have hh := h.laplacian_eq_inverse_second_partials z (h.contMDiff_metricEntry i j)
  have he := laplacian_inverse_entries h.coordinateMetric h.metricEntry h.inverseEntry
    h.contMDiff_metricEntry h.contMDiff_inverseEntry h.entries_inverse z i j
  rw [he] at hh
  simp only [h.laplacian_inverseEntry_ricci, h.gradientPair_parameterScalars] at hh
  change (∑ a, ∑ b, h.principal a b (z : E) * partialDeriv a (partialDeriv b
    (h.covariant i j)) (z : E)) = metricRicciSource h.covariant h.principal h.parameterConnection
      h.raisedRicci i j (z : E)
  simp only [metricRicciSource, IsChart.covariant, IsChart.principal, parameterScalar_apply]
  exact hh.symm

end DifferentialGeometry.HarmonicRadius
