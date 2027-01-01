import IndexTheory.Tensor.KulkarniNomizu
import IndexTheory.Algebra.HodgeCurvatureBlocks4
import IndexTheory.Algebra.TwoFormCoordinates
import IndexTheory.Geometry.CurvatureOperatorCoordinates4
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

/-! # The smooth four-dimensional Weyl tensor of the actual metric

The canonical Rm04 convention is the negative of the increasing-pair curvature
matrix convention. The Kulkarni–Nomizu correction below follows that sign.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The smooth Weyl tensor, formed from the actual curvature, Ricci tensor and
scalar curvature. The four-term Kulkarni–Nomizu product fixes the normalization. -/
def metricWeylTensor4 (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    Tensor0SField (I := 𝓘(ℝ, Euclidean4)) (M := M) (n := ∞) 4 :=
  metricRm04 g + (1 / 2 : ℝ) • kulkarniNomizuField (metricRicci g) (metricTensorField g) -
    (1 / 12 : ℝ) • tensor0SFieldSmulByFun ∞ (metricScalarAt g) (metricScalar_smooth g)
      (kulkarniNomizuField (metricTensorField g) (metricTensorField g))

/-- Evaluation uses the curvature slot convention of the underlying library. -/
theorem metricWeylTensor4_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    metricWeylTensor4 g x v = metricRm04At g x v +
      (1 / 2 : ℝ) *
        (metricRicciAt g x ![v 0, v 2] * g.inner x (v 1) (v 3) +
         metricRicciAt g x ![v 1, v 3] * g.inner x (v 0) (v 2) -
         metricRicciAt g x ![v 0, v 3] * g.inner x (v 1) (v 2) -
         metricRicciAt g x ![v 1, v 2] * g.inner x (v 0) (v 3)) -
      metricScalarAt g x / 6 *
        (g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3) -
         g.inner x (v 0) (v 3) * g.inner x (v 1) (v 2)) := by
  change metricRm04 g x v + (1 / 2 : ℝ) *
    kulkarniNomizuField (metricRicci g) (metricTensorField g) x v -
    (1 / 12 : ℝ) * (metricScalarAt g x *
      kulkarniNomizuField (metricTensorField g) (metricTensorField g) x v) = _
  simp only [kulkarniNomizuField_apply, metricTensorField_apply,
    metricRm04_apply, metricRicci_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The full four-index squared norm; its operator conversion is a separate law. -/
def metricWeylNormSq4 (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) : ℝ :=
  normSq0S g x 4 (metricWeylTensor4 g x)

theorem metricWeylNormSq4_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (metricWeylNormSq4 g) :=
  normSq0S_smooth g (metricWeylTensor4 g)

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
private theorem vec2_eq_pair (x : M) (u v : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    vec2 u v = ![u, v] := by
  funext i
  fin_cases i <;> rfl

/-- The Weyl tensor has the curvature symmetries and first Bianchi identity. -/
theorem metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    metricWeylTensor4 g x ∈ algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, Euclidean4)) x := by
  have hRic : ∀ u v : TangentSpace 𝓘(ℝ, Euclidean4) x,
      metricRicci g x ![u, v] = metricRicci g x ![v, u] := by
    intro u v
    simpa only [metricRicci_apply, vec2_eq_pair] using metricRicciAt_symm g x u v
  have hg : ∀ u v : TangentSpace 𝓘(ℝ, Euclidean4) x,
      metricTensorField g x ![u, v] = metricTensorField g x ![v, u] := by
    intro u v
    exact g.symm x u v
  let S := algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, Euclidean4)) x
  change metricRm04 g x + (1 / 2 : ℝ) •
      kulkarniNomizuField (metricRicci g) (metricTensorField g) x -
    (1 / 12 : ℝ) • (metricScalarAt g x •
      kulkarniNomizuField (metricTensorField g) (metricTensorField g) x) ∈ S
  exact S.sub_mem (S.add_mem (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    (S.smul_mem _ (kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule _ _ x hRic hg)))
      (S.smul_mem _ (S.smul_mem _
        (kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule _ _ x hg hg)))

open CurvatureCoordinates4 MetricCurvature4 in
/-- In any orthonormal tangent basis, the actual Weyl tensor realizes the
algebraic Weyl matrix with the library's Rm04 sign convention. -/
theorem metricWeylTensor4_pair_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (p q : Fin 6) :
    metricWeylTensor4 g x ![b (pairLeft p), b (pairRight p),
      b (pairLeft q), b (pairRight q)] = -weylMatrix (coefficients g x b) p q := by
  have hRm (i j k l : Fin 4) : metricRm04At g x ![b i, b j, b k, b l] =
      -tensor (coefficients g x b) i j k l := by
    rw [tensor_coefficients, frameTensor_eq_neg, neg_neg]
    congr 1
    funext a
    fin_cases a <;> rfl
  have hRic (i j : Fin 4) : metricRicciAt g x ![b i, b j] =
      ricciMatrix (coefficients g x b) i j := by
    rw [ricciMatrix]
    simp_rw [tensor_coefficients]
    simpa only [vec2_eq_pair] using metricRicciAt_eq_frame_contraction g x b hON i j
  rw [metricWeylTensor4_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hRm, hRic, hON, scalar_eq_coordinates g x b hON]
  fin_cases p <;> fin_cases q <;>
    simp [pairLeft, pairRight, tensor, twoFormValue, weylMatrix,
      twoFormActionMatrix, matrix, ricciMatrix_eq, scalar] <;> ring

private local instance twoFormModelFiniteDimensional :
    FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))).finiteDimensional_of_finite

/-- The actual smooth Weyl endomorphism on the two-form bundle, with the
sectional-curvature normalization of the canonical curvature operator. -/
def metricWeylOperator4 (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    ContMDiffSection 𝓘(ℝ, Euclidean4)
      ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  ⟨curvatureOperatorEndomorphismField g (metricWeylTensor4 g)
      (metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g),
    curvatureOperatorEndomorphismField_contMDiff g (metricWeylTensor4 g)
      (metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g)⟩

/-- Weyl is symmetric for the metric on actual two-forms. -/
theorem metricWeylOperator4_isSymmetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    (twoFormMetricData g x).IsSymmetric (metricWeylOperator4 g x).toLinearMap :=
  curvatureOperatorEndomorphismAt_isSymmetric g x _

open CurvatureCoordinates4 MetricCurvature4 in
/-- The smooth geometric Weyl endomorphism has the proved six-coordinate
Weyl matrix in every orthonormal tangent basis. -/
theorem metricWeylOperator4_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (metricWeylOperator4 g x α) b =
      Matrix.mulVec (weylMatrix (coefficients g x b)) (twoFormCoordinates α b) := by
  have hW := mem_algebraicCurvatureTensorSubmodule.mp
    (metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g x)
  have hvec (u v w z : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      tensor04StandardAt (metricWeylTensor4 g x) u v w z =
        metricWeylTensor4 g x ![u, v, w, z] := by
    unfold tensor04StandardAt
    congr 1
    funext a
    fin_cases a <;> rfl
  have hrow (p : Fin 6) (i j : Fin 4) :
      metricWeylTensor4 g x ![b i, b j, b (pairLeft p), b (pairRight p)] =
        -twoFormValue (weylMatrix (coefficients g x b) p) i j := by
    have hskew (i j : Fin 4) :
        metricWeylTensor4 g x ![b (pairLeft p), b (pairRight p), b i, b j] =
          -metricWeylTensor4 g x ![b (pairLeft p), b (pairRight p), b j, b i] := by
      simpa only [hvec] using hW.anti_last (b (pairLeft p)) (b (pairRight p)) (b i) (b j)
    have h := twoFormValue_reconstruct _ hskew i j
    simp_rw [metricWeylTensor4_pair_coordinates g x b hON, twoFormValue_neg] at h
    have hp := hW.pair_swap (b i) (b j) (b (pairLeft p)) (b (pairRight p))
    simp only [hvec] at hp
    exact hp.trans h.symm
  funext p
  change curvatureOperatorEndomorphismAt g x
      ⟨metricWeylTensor4 g x, metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g x⟩ α
      ![b (pairLeft p), b (pairRight p)] = _
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON]
  simp_rw [hrow, ← twoFormValue_twoFormCoordinates α b]
  rw [show (∑ i : Fin 4, ∑ j : Fin 4,
      -twoFormValue (weylMatrix (coefficients g x b) p) i j *
        twoFormValue (twoFormCoordinates α b) i j) =
      -(∑ i : Fin 4, ∑ j : Fin 4,
        twoFormValue (weylMatrix (coefficients g x b) p) i j *
          twoFormValue (twoFormCoordinates α b) i j) by
    simp only [neg_mul, Finset.sum_neg_distrib]]
  rw [sum_twoFormValue_mul]
  dsimp only [Matrix.mulVec, dotProduct]
  ring

open CurvatureCoordinates4 MetricCurvature4 in
/-- Full tensor coordinates, including repeated and reversed index pairs. -/
theorem metricWeylTensor4_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (i j k l : Fin 4) :
    metricWeylTensor4 g x ![b i, b j, b k, b l] =
      -twoFormValue (fun p => twoFormValue (weylMatrix (coefficients g x b) p) k l) i j := by
  have hW := mem_algebraicCurvatureTensorSubmodule.mp
    (metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g x)
  have hvec (u v w z : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      tensor04StandardAt (metricWeylTensor4 g x) u v w z =
        metricWeylTensor4 g x ![u, v, w, z] := by
    unfold tensor04StandardAt
    congr 1
    funext a
    fin_cases a <;> rfl
  have hfirst (i j : Fin 4) :
      metricWeylTensor4 g x ![b i, b j, b k, b l] =
        -metricWeylTensor4 g x ![b j, b i, b k, b l] := by
    simpa only [hvec] using hW.anti_first (b i) (b j) (b k) (b l)
  have hlast (p : Fin 6) (k l : Fin 4) :
      metricWeylTensor4 g x ![b (pairLeft p), b (pairRight p), b k, b l] =
        -metricWeylTensor4 g x ![b (pairLeft p), b (pairRight p), b l, b k] := by
    simpa only [hvec] using hW.anti_last (b (pairLeft p)) (b (pairRight p)) (b k) (b l)
  have hp (p : Fin 6) := twoFormValue_reconstruct _ (hlast p) k l
  simp_rw [metricWeylTensor4_pair_coordinates g x b hON, twoFormValue_neg] at hp
  have h := twoFormValue_reconstruct _ hfirst i j
  simp_rw [← hp, twoFormValue_neg] at h
  exact h.symm

open CurvatureCoordinates4 in
private theorem sum_double_twoFormValue_sq (A : Fin 6 → Fin 6 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      twoFormValue (fun p => twoFormValue (A p) k l) i j ^ 2) =
        4 * ∑ q : Fin 6, ∑ p : Fin 6, A p q ^ 2 := by
  have hlast (i j : Fin 4) :
      (∑ k : Fin 4, ∑ l : Fin 4,
        twoFormValue (fun p => twoFormValue (A p) k l) i j ^ 2) =
          2 * ∑ q : Fin 6, twoFormValue (fun p => A p q) i j ^ 2 := by
    calc
      _ = ∑ k : Fin 4, ∑ l : Fin 4,
          twoFormValue (fun q => twoFormValue (fun p => A p q) i j) k l ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        rw [twoFormValue_comm]
      _ = _ := sum_twoFormValue_sq _
  calc
    _ = 2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Fin 6,
        twoFormValue (fun p => A p q) i j ^ 2 := by
      simp only [hlast, Finset.mul_sum]
    _ = 2 * ∑ q : Fin 6, ∑ i : Fin 4, ∑ j : Fin 4,
        twoFormValue (fun p => A p q) i j ^ 2 := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
        (t := (Finset.univ : Finset (Fin 6)))]
    _ = _ := by
      simp_rw [sum_twoFormValue_sq, ← Finset.mul_sum]
      ring

open CurvatureCoordinates4 MetricCurvature4 in
/-- The full four-index Weyl tensor norm is four times its six-coordinate
curvature-operator Hilbert–Schmidt squared norm. -/
theorem metricWeylNormSq4_eq_matrix_sum
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricWeylNormSq4 g x =
      4 * ∑ p : Fin 6, ∑ q : Fin 6, weylMatrix (coefficients g x b) p q ^ 2 := by
  rw [metricWeylNormSq4, normSq0S_identity_eq_sum_sq g x 4 b
    (metricInverseInBasis_of_orthonormal g b hON)]
  simp_rw [sum_fin_succ_fun 3, sum_fin_succ_fun 2, sum_fin_two_fun,
    component0S_apply]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        metricWeylTensor4 g x ![b i, b j, b k, b l] ^ 2 := by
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
    _ = _ := by
      simp_rw [metricWeylTensor4_coordinates g x b hON, neg_sq]
      exact (sum_double_twoFormValue_sq
        (fun p q => weylMatrix (coefficients g x b) p q)).trans
        (congrArg (fun a : ℝ => 4 * a) (Finset.sum_comm))

end IndexTheory
