/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.NestedGram

/-! Relative comparison of transformations of actual Riemannian gradients.
This supplies the averaging and matrix step in CN15 published Section 3.2,
Claim 1, equations (3.49)--(3.52), using the row convention A G Aᵀ. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Module.Finite ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] {μ : Measure M}

/-- Positive triangular transformations with small actual gradient Gram errors
on nested sets differ multiplicatively by a dimension-dependent multiple of the
error and the relative mass ratio. Differentiability is needed only almost
everywhere on the larger domain; absolute noncollapse is not required. -/
theorem linfty_norm_gradient_transitions_sub_one_le_of_nested_errors
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {S L : Set M}
    (hu : ∀ᵐ x ∂μ[|L], ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x)
    (hsub : S ⊆ L) (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ⊤)
    (hLfin : μ L ≠ ⊤) {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : μ L ≤ ENNReal.ofReal D * μ S)
    (hint : ∀ i j, Integrable
      (fun x => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)) μ[|L])
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, A i a * u a y) x)
      (gradFun g (fun y => ∑ b, A j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|S]) ≤ ε)
    (hB : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, B i a * u a y) x)
      (gradFun g (fun y => ∑ b, B j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|L]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (D * ε) ∧
    ‖B * A⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (D * ε) := by
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x i j => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
  have hcong (T : Matrix (Fin k) (Fin k) ℝ) : ∀ᵐ x ∂μ[|L], ∀ i j : Fin k,
      g.inner x (gradFun g (fun y => ∑ a, T i a * u a y) x)
        (gradFun g (fun y => ∑ b, T j b * u b y) x) =
          (T * F x * T.transpose) i j := by
    filter_upwards [hu] with x hx
    intro i j
    exact (congrArg₂ (fun v w => g.inner x v w)
      (gradFun_matrix_rows g T u (fun a => hx a) i)
      (gradFun_matrix_rows g T u (fun b => hx b) j)).trans
      (congrArg (fun G : Matrix (Fin k) (Fin k) ℝ => G i j)
        (g.gramMatrix_matrix_rows x (fun a => gradFun g (u a) x) T))
  apply Matrix.linfty_norm_transitions_sub_one_le_of_nested_mean_gram_errors
    hsub hS0 hSfin hLfin hε hsmall hmass F
    (Filter.Eventually.of_forall fun x => g.gramMatrix_posSemidef x _) hint hAt hBt hAp hBp
  · intro i j
    have hac := Measure.absolutelyContinuous_of_le_smul
      (ProbabilityTheory.cond_le_smul_cond_of_mass_le hsub hS0 hSfin hLfin hmass)
    have heq := integral_congr_ae (Filter.Eventually.mono (f := ae μ[|S]) (hac.ae_le (hcong A))
      (fun x hx => congrArg (fun t : ℝ => |t - if i = j then 1 else 0|) (hx i j)))
    exact heq.symm.le.trans (hA i j)
  · intro i j
    have heq := integral_congr_ae ((hcong B).mono
      (fun x hx => congrArg (fun t : ℝ => |t - if i = j then 1 else 0|) (hx i j)))
    exact heq.symm.le.trans (hB i j)
/-- Forward actual-gradient comparison on nested normalized domains. -/
theorem linfty_norm_gradient_transition_sub_one_le_of_nested_errors
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {S L : Set M}
    (hu : ∀ᵐ x ∂μ[|L], ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x)
    (hsub : S ⊆ L) (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ⊤)
    (hLfin : μ L ≠ ⊤) {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : μ L ≤ ENNReal.ofReal D * μ S)
    (hint : ∀ i j, Integrable
      (fun x => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)) μ[|L])
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, A i a * u a y) x)
      (gradFun g (fun y => ∑ b, A j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|S]) ≤ ε)
    (hB : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, B i a * u a y) x)
      (gradFun g (fun y => ∑ b, B j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|L]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (D * ε) := by
  exact (linfty_norm_gradient_transitions_sub_one_le_of_nested_errors
    g u hu hsub hS0 hSfin hLfin hε hsmall hmass hint hAt hBt hAp hBp hA hB).1
variable [I.Boundaryless] [T2Space M] [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]

/-- Local C¹ regularity on an open domain and a compact buffer derive the
integrability and almost-everywhere differentiability needed by both transition
estimates. No regularity is imposed outside the open domain. -/
theorem linfty_norm_gradient_transitions_sub_one_le_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U K S L : Set M} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hLK : L ⊆ K) (hsub : S ⊆ L) (hLm : MeasurableSet L)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) U) (hS0 : μ S ≠ 0) {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : μ L ≤ ENNReal.ofReal D * μ S)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, A i a * u a y) x)
      (gradFun g (fun y => ∑ b, A j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|S]) ≤ ε)
    (hB : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ a, B i a * u a y) x)
      (gradFun g (fun y => ∑ b, B j b * u b y) x) - if i = j then 1 else 0|
        ∂μ[|L]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (D * ε) ∧
    ‖B * A⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (D * ε) := by
  have hLfin : μ L ≠ ⊤ := (measure_mono hLK).trans_lt hK.measure_lt_top |>.ne
  have hSfin : μ S ≠ ⊤ := (measure_mono hsub).trans_lt hLfin.lt_top |>.ne
  have hdiff : ∀ᵐ x ∂μ[|L], ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hLm fun x hx i =>
      ((hu i).contMDiffAt (hU.mem_nhds (hKU (hLK hx)))).mdifferentiableAt (by norm_num)
  have hint (i j : Fin k) : Integrable
      (fun x => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)) μ[|L] := by
    have hi := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hLK (hu i) (hu j)
      (μ := μ)
    simpa only [Measure.restrict_apply_univ, ProbabilityTheory.cond] using hi.to_average
  exact linfty_norm_gradient_transitions_sub_one_le_of_nested_errors
    g u hdiff hsub hS0 hSfin hLfin hε hsmall hmass hint hAt hBt hAp hBp hA hB

end DifferentialGeometry
