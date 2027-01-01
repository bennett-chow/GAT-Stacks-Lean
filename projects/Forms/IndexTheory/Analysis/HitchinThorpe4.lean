import IndexTheory.Geometry.ClosedChernGaussBonnet
import IndexTheory.Analysis.DeRhamSignatureFormula
import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Geometry.MetricCurvatureCoordinates4
import IndexTheory.Algebra.HodgeCurvatureBlocks4
import IndexTheory.Integration.MetricVolumeForm

/-! # The Hitchin–Thorpe inequality

* `abs_weyl_sub_le_two_pfaffianCoefficient`: for an algebraic four-dimensional curvature
  operator whose Ricci contraction is a multiple of the identity,
  `|‖W⁺‖² − ‖W⁻‖²| ≤ 2 Pf`, with Hilbert–Schmidt (Frobenius) norms of the Weyl blocks.
  Proof: in the normalized Hodge basis, `2 Pf ∓ (‖W⁺‖² − ‖W⁻‖²) = 2 ‖W^∓‖² + s²/24 − 2 ‖B‖²`,
  where `B` is the off-diagonal (trace-free Ricci) block, which vanishes for Einstein data.
* `IsEinsteinMetric g`: the Ricci tensor is pointwise a multiple of the metric.
* `three_mul_abs_metricSignatureDensity4_le`: pointwise `3 |ρ| ≤ 2 e` for Einstein metrics.
* `hitchinThorpe_inequality`: on a closed oriented Einstein four-manifold,
  `3 |σ(M)| ≤ 2 χ(M)`, obtained by integrating the pointwise inequality against the
  Chern–Gauss–Bonnet theorem and the de Rham signature formula.
-/

noncomputable section
open scoped BigOperators Matrix

namespace IndexTheory.Analysis
open IndexTheory.CurvatureCoordinates4

/-! ### Algebra of the Hodge curvature blocks -/

private def htiNum : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,1,0,0; 0,1,0,0,1,0; 0,0,1,0,0,1;
     0,0,1,0,0,-1; 0,-1,0,0,1,0; 1,0,0,-1,0,0]

private theorem hodgeBasisMatrix_apply (i j : Fin 6) :
    hodgeBasisMatrix i j = Real.sqrt 2 / 2 * htiNum i j := rfl

private theorem htiCurv (c : Coefficients) :
    hodgeCurvatureMatrix c =
      fun i j => (htiNum.transpose * matrix c * htiNum) i j / 2 := by
  unfold hodgeCurvatureMatrix
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hodgeBasisMatrix_apply]
  simp_rw [Finset.sum_mul]
  simp_rw [show ∀ a b d : ℝ,
      (Real.sqrt 2 / 2 * a * b) * (Real.sqrt 2 / 2 * d) = a * b * d / 2 by
        intro a b d
        have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc
          _ = (Real.sqrt 2) ^ 2 * (a * b * d) / 4 := by ring
          _ = _ := by rw [h]; ring]
  simp_rw [Finset.sum_div]

private theorem selfDualCurvatureBlock_eq (c : Coefficients) :
    selfDualCurvatureBlock c =
      !![(c.a00 + 2 * c.a05 + c.a55) / 2, (c.a01 - c.a04 + c.a15 - c.a45) / 2,
          (c.a02 + c.a03 + c.a25 + c.a35) / 2;
        (c.a01 - c.a04 + c.a15 - c.a45) / 2, (c.a11 - 2 * c.a14 + c.a44) / 2,
          (c.a12 + c.a13 - c.a24 - c.a34) / 2;
        (c.a02 + c.a03 + c.a25 + c.a35) / 2, (c.a12 + c.a13 - c.a24 - c.a34) / 2,
          (c.a22 + 2 * c.a14 - 2 * c.a05 + c.a33) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [selfDualCurvatureBlock, htiCurv, Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [htiNum, matrix, Fin.sum_univ_succ] <;> ring

private theorem antiSelfDualCurvatureBlock_eq (c : Coefficients) :
    antiSelfDualCurvatureBlock c =
      !![(c.a00 - 2 * c.a05 + c.a55) / 2, (c.a01 + c.a04 - c.a15 - c.a45) / 2,
          (c.a02 - c.a03 - c.a25 + c.a35) / 2;
        (c.a01 + c.a04 - c.a15 - c.a45) / 2, (c.a11 + 2 * c.a14 + c.a44) / 2,
          (c.a12 - c.a13 + c.a24 - c.a34) / 2;
        (c.a02 - c.a03 - c.a25 + c.a35) / 2, (c.a12 - c.a13 + c.a24 - c.a34) / 2,
          (c.a22 - 2 * c.a14 + 2 * c.a05 + c.a33) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [antiSelfDualCurvatureBlock, htiCurv, Matrix.mul_apply,
      Matrix.transpose_apply] <;>
    simp [htiNum, matrix, Fin.sum_univ_succ] <;> ring

/-- Off-diagonal (self-dual to anti-self-dual) block of the curvature operator in the
normalized Hodge basis; it is the trace-free Ricci part. -/
private def offBlock (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => hodgeCurvatureMatrix c (i.castAdd 3) (j.natAdd 3)

private theorem offBlock_eq (c : Coefficients) :
    offBlock c =
      !![(c.a00 - c.a55) / 2, (c.a01 + c.a04 + c.a15 + c.a45) / 2,
          (c.a02 - c.a03 + c.a25 - c.a35) / 2;
        (c.a01 - c.a04 - c.a15 + c.a45) / 2, (c.a11 - c.a44) / 2,
          (c.a12 - c.a13 - c.a24 + c.a34) / 2;
        (c.a02 + c.a03 - c.a25 - c.a35) / 2, (c.a12 + c.a13 + c.a24 + c.a34) / 2,
          (c.a22 - c.a33) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [offBlock, htiCurv, Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [htiNum, matrix, Fin.sum_univ_succ] <;> ring

private theorem two_pf_sub_weyl (c : Coefficients) :
    2 * pfaffianCoefficient c -
        ((∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock c i j ^ 2) -
          ∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock c i j ^ 2) =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock c i j ^ 2) + scalar c ^ 2 / 24 -
        2 * ∑ i : Fin 3, ∑ j : Fin 3, offBlock c i j ^ 2 := by
  simp only [selfDualWeylBlock, antiSelfDualWeylBlock, selfDualCurvatureBlock_eq,
    antiSelfDualCurvatureBlock_eq, offBlock_eq, Fin.sum_univ_three]
  simp [pfaffianCoefficient, wedgeTop, matrix, scalar]
  ring

private theorem two_pf_add_weyl (c : Coefficients) :
    2 * pfaffianCoefficient c +
        ((∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock c i j ^ 2) -
          ∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock c i j ^ 2) =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock c i j ^ 2) + scalar c ^ 2 / 24 -
        2 * ∑ i : Fin 3, ∑ j : Fin 3, offBlock c i j ^ 2 := by
  simp only [selfDualWeylBlock, antiSelfDualWeylBlock, selfDualCurvatureBlock_eq,
    antiSelfDualCurvatureBlock_eq, offBlock_eq, Fin.sum_univ_three]
  simp [pfaffianCoefficient, wedgeTop, matrix, scalar]
  ring

private theorem offBlock_eq_zero (c : Coefficients) (lam : ℝ)
    (h : ∀ j l : Fin 4, ricciMatrix c j l = lam * if j = l then 1 else 0) (i j : Fin 3) :
    offBlock c i j = 0 := by
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h33 := h 3 3
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h12 := h 1 2
  have h13 := h 1 3
  have h23 := h 2 3
  simp only [ricciMatrix_eq] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  simp at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  rw [offBlock_eq]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

open scoped Matrix.Norms.Frobenius in
private theorem htiFrobeniusSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _

open scoped Matrix.Norms.Frobenius in
/-- **Algebraic Hitchin–Thorpe inequality.** For an algebraic curvature operator in four
dimensions whose Ricci contraction is a multiple of the identity (Einstein), the difference of
the squared Hilbert–Schmidt norms of the two Weyl blocks is bounded in absolute value by twice
the Pfaffian coefficient. -/
theorem abs_weyl_sub_le_two_pfaffianCoefficient (c : Coefficients) (lam : ℝ)
    (h : ∀ j l : Fin 4, ricciMatrix c j l = lam * if j = l then 1 else 0) :
    |‖selfDualWeylBlock c‖ ^ 2 - ‖antiSelfDualWeylBlock c‖ ^ 2| ≤
      2 * pfaffianCoefficient c := by
  have hB : ∑ i : Fin 3, ∑ j : Fin 3, offBlock c i j ^ 2 = 0 := by
    simp [offBlock_eq_zero c lam h]
  have h1 := two_pf_sub_weyl c
  have h2 := two_pf_add_weyl c
  rw [hB] at h1 h2
  have hp : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock c i j ^ 2 := by positivity
  have hm : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock c i j ^ 2 := by positivity
  have hs : 0 ≤ scalar c ^ 2 := sq_nonneg _
  rw [htiFrobeniusSq, htiFrobeniusSq, abs_le]
  constructor <;> linarith

private theorem htiDensityIneq (D P : ℝ) (hD : |D| ≤ 2 * P) :
    3 * |1 / (12 * Real.pi ^ 2) * D| ≤ 2 * (P / (4 * Real.pi ^ 2)) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (12 * Real.pi ^ 2))]
  have hk : 0 ≤ 1 / (4 * Real.pi ^ 2) := by positivity
  calc 3 * (1 / (12 * Real.pi ^ 2) * |D|) = |D| * (1 / (4 * Real.pi ^ 2)) := by ring
    _ ≤ 2 * P * (1 / (4 * Real.pi ^ 2)) := mul_le_mul_of_nonneg_right hD hk
    _ = 2 * (P / (4 * Real.pi ^ 2)) := by ring

/-! ### The geometric statements -/

section Geometry
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature MeasureTheory DifferentialGeometry.Integral.Measure
open IndexTheory.MetricCurvature4
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- A Riemannian metric is **Einstein** if at every point its Ricci tensor is a multiple of the
metric. The factor may a priori depend on the point. -/
def IsEinsteinMetric (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) : Prop :=
  ∀ x : M, ∃ c : ℝ, ∀ u v : TangentSpace 𝓘(ℝ, Euclidean4) x,
    metricRicciAt g x (vec2 u v) = c * g.inner x u v

/-- **Pointwise Hitchin–Thorpe inequality.** For an Einstein metric on an oriented
four-manifold, `3 |ρ| ≤ 2 e` at every point, where `ρ` is the signature density and `e` the
Euler density. -/
theorem three_mul_abs_metricSignatureDensity4_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (hE : IsEinsteinMetric g) (x : M) :
    3 * |metricSignatureDensity4 g o x| ≤ 2 * metricEulerDensity4 g x := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  obtain ⟨lam, hlam⟩ := hE x
  have hric : ∀ j l : Fin 4,
      ricciMatrix (coefficients g x b) j l = lam * if j = l then 1 else 0 := by
    intro j l
    rw [← hON j l, ← hlam (b j) (b l), metricRicciAt_eq_frame_contraction g x b hON j l]
    simp only [ricciMatrix, tensor_coefficients]
  rw [metricSignatureDensity4_eq_weyl_norm g o x b hON hpos,
    metricEulerDensity4_eq_pfaffianCoefficient g x b hON]
  exact htiDensityIneq _ _
    (abs_weyl_sub_le_two_pfaffianCoefficient (coefficients g x b) lam hric)

section Closed
variable [CompactSpace M]

private local instance htiMeasurable : MeasurableSpace M := borel M
private local instance htiBorel : BorelSpace M := ⟨rfl⟩

/-- **Hitchin–Thorpe inequality.** On a closed oriented Einstein four-manifold,
`3 |σ(M)| ≤ 2 χ(M)`, where `σ` is the signature of the de Rham wedge pairing on two-forms and
`χ` the rational-homology Euler characteristic. -/
theorem hitchinThorpe_inequality
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (hE : IsEinsteinMetric g) :
    3 * |(sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)| ≤
      2 * (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  have hσ := deRham_signature_eq_integral_metricSignatureDensity4 g o
  have hχ := (chernGaussBonnet_closed g o).2
  have _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, Euclidean4)) g
  have he : Integrable (metricEulerDensity4 g)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) :=
    integrableOn_univ.mp ((metricEulerDensity4_contMDiff g).continuous.continuousOn
      |>.integrableOn_compact isCompact_univ)
  have hr : Integrable (metricSignatureDensity4 g o)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) :=
    integrableOn_univ.mp ((metricSignatureDensity4_contMDiff g o).continuous.continuousOn
      |>.integrableOn_compact isCompact_univ)
  rw [hσ, ← hχ]
  calc 3 * |∫ x, metricSignatureDensity4 g o x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g|
        ≤ 3 * ∫ x, |metricSignatureDensity4 g o x|
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
          gcongr
          exact abs_integral_le_integral_abs
    _ = ∫ x, 3 * |metricSignatureDensity4 g o x|
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
          (integral_const_mul _ _).symm
    _ ≤ ∫ x, 2 * metricEulerDensity4 g x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
          integral_mono (hr.abs.const_mul 3) (he.const_mul 2)
            fun x => three_mul_abs_metricSignatureDensity4_le g o hE x
    _ = 2 * ∫ x, metricEulerDensity4 g x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
          integral_const_mul _ _

end Closed
end Geometry

end IndexTheory.Analysis
