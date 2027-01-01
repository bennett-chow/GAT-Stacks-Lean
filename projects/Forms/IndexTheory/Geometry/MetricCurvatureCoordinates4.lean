import IndexTheory.Algebra.CurvatureTensor4
import IndexTheory.Geometry.EulerDensity4

/-!
# Coordinates of the actual Levi–Civita curvature in dimension four

The slot order is the blueprint's convention
`Tᵢⱼ,ₖₗ = ⟨R(eₖ,eₗ)eⱼ,eᵢ⟩`.  Curvature symmetries are obtained from the
canonical metric connection, not assumed as additional geometric inputs.
-/

namespace IndexTheory.MetricCurvature4

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open CurvatureCoordinates4

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M]

def frameTensor (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) : ℝ :=
  metricRm04At g x (vec4 (frame k) (frame l) (frame j) (frame i))

theorem frameTensor_eq_neg (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l =
      -metricRm04At g x (vec4 (frame i) (frame j) (frame k) (frame l)) := by
  have hp := rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes (frame k) (frame l) (frame j) (frame i)
  have hs := rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes (frame i) (frame j) (frame k) (frame l)
  simpa only [frameTensor, metricRm04_apply] using hp.trans hs

theorem frameTensor_skew_first
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = -frameTensor g x frame j i k l := by
  simpa only [frameTensor, metricRm04_apply] using
    rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes (frame k) (frame l) (frame j) (frame i)

theorem frameTensor_skew_last
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = -frameTensor g x frame i j l k := by
  simpa only [frameTensor, metricRm04_apply] using
    rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes (frame l) (frame k) (frame j) (frame i)

theorem frameTensor_pair_swap
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = frameTensor g x frame k l i j := by
  rw [frameTensor_eq_neg, frameTensor_eq_neg]
  congr 1
  simpa only [metricRm04_apply] using
    rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes (frame i) (frame j) (frame k) (frame l)

theorem frameTensor_bianchi
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l + frameTensor g x frame j k i l +
      frameTensor g x frame k i j l = 0 := by
  simp only [frameTensor_eq_neg]
  have h := firstBianchiAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes (frame i) (frame j) (frame k) (frame l)
  simp only [metricRm04_apply] at h
  linarith

/-- The twenty coordinates are computed from the canonical metric curvature. -/
def coefficients (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) : Coefficients :=
  ofTensor (frameTensor g x frame)

theorem tensor_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    tensor (coefficients g x frame) i j k l = frameTensor g x frame i j k l :=
  tensor_ofTensor _ (frameTensor_skew_first g x frame) (frameTensor_skew_last g x frame)
    (frameTensor_pair_swap g x frame) (frameTensor_bianchi g x frame) i j k l

theorem metricRicciAt_eq_frame_contraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (j l : Fin 4) :
    metricRicciAt g x (vec2 (basis j) (basis l)) =
      ∑ i : Fin 4, frameTensor g x basis i j i l := by
  let K := metricCurvatureSections g
  have hlower := rm04LowersRm13At_of_realizes g (metricCov g)
    (metricRm13 g) (metricRm04 g) K.rm13Realizes K.rm04Realizes x
  have htrace := ricci_diag_eq_sum_rm04_diag_of_orthonormal g basis
    (metricRicci g) (metricRm13 g) (metricRm04 g) K.ricciRealizes hlower hON l j
  have hsymm := metricRicciAt_symm g x (basis j) (basis l)
  rw [hsymm]
  simpa only [frameTensor, metricRicci_apply, metricRm04_apply] using htrace

theorem riemannNormSq_eq_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    IndexTheory.riemannNormSq g x = fullTensorNormSq (coefficients g x basis) := by
  rw [fullTensorNormSq_eq_tensor_sum]
  simp_rw [tensor_coefficients, frameTensor_eq_neg, neg_sq]
  rw [IndexTheory.riemannNormSq, normSq0S_identity_eq_sum_sq g x 4 basis
    (metricInverseInBasis_of_orthonormal g basis hON)]
  simp_rw [sum_fin_succ_fun 3, sum_fin_succ_fun 2, sum_fin_two_fun,
    component0S_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 2
  funext a
  fin_cases a <;> rfl

theorem ricciNormSq_eq_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    IndexTheory.ricciNormSq g x =
      CurvatureCoordinates4.ricciNormSq (coefficients g x basis) := by
  rw [CurvatureCoordinates4.ricciNormSq_eq_tensor_contraction]
  simp_rw [tensor_coefficients, ← metricRicciAt_eq_frame_contraction g x basis hON]
  rw [IndexTheory.ricciNormSq, normSq0S_identity_eq_sum_sq g x 2 basis
    (metricInverseInBasis_of_orthonormal g basis hON), sum_fin_two_fun]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [component0S_apply]
  congr 2
  funext a
  fin_cases a <;> rfl

theorem scalar_eq_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    metricScalarAt g x = scalar (coefficients g x basis) := by
  rw [scalar_eq_tensor_contraction]
  simp_rw [tensor_coefficients, ← metricRicciAt_eq_frame_contraction g x basis hON]
  rw [metricScalarAt, DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
    g basis _ (metricInverseInBasis_of_orthonormal g basis hON)]
  simp [identityInvMetric, diagonalInvMetric]

/-- The geometric scalar identity, with its coefficients computed from the metric. -/
theorem pfaffianCoefficient_eq_metricEulerPolynomial
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    8 * pfaffianCoefficient (coefficients g x basis) =
      eulerPolynomial4 (IndexTheory.riemannNormSq g x)
        (IndexTheory.ricciNormSq g x) (metricScalarAt g x) := by
  rw [riemannNormSq_eq_coordinates g x basis hON,
    ricciNormSq_eq_coordinates g x basis hON, scalar_eq_coordinates g x basis hON]
  exact pfaffianCoefficient_eq_eulerPolynomial _

theorem pfaffianCoefficient_frame_independent
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis₁ basis₂ : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON₁ : ∀ i j, g.inner x (basis₁ i) (basis₁ j) = if i = j then 1 else 0)
    (hON₂ : ∀ i j, g.inner x (basis₂ i) (basis₂ j) = if i = j then 1 else 0) :
    pfaffianCoefficient (coefficients g x basis₁) =
      pfaffianCoefficient (coefficients g x basis₂) := by
  linarith [pfaffianCoefficient_eq_metricEulerPolynomial g x basis₁ hON₁,
    pfaffianCoefficient_eq_metricEulerPolynomial g x basis₂ hON₂]

theorem metricEulerDensity4_eq_pfaffianCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    metricEulerDensity4 g x =
      pfaffianCoefficient (coefficients g x basis) / (4 * Real.pi ^ 2) := by
  unfold metricEulerDensity4 eulerDensity4
  rw [← pfaffianCoefficient_eq_metricEulerPolynomial g x basis hON]
  field_simp
  ring

end
end IndexTheory.MetricCurvature4
