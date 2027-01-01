/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartEstimate
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PrincipalFrame

/-! # The homogeneous equation of any original harmonic scalar in an elliptic harmonic chart -/

noncomputable section
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {r m L : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M} {f : M → ℝ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n
local notation "U" => ball (0 : E) r
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

omit [T2Space M] in
theorem IsChart.contMDiff_scalar_restriction (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun z : coordinateBall n r => f (φ z)) :=
  contMDiffOn_univ.mp (hf.comp h.localDiffeomorph.contMDiff.contMDiffOn
    (fun z _ => ⟨z, z.property, rfl⟩))

omit [T2Space M] in
theorem IsChart.contDiffOn_scalar_comp (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) : ContDiffOn ℝ ∞ (f ∘ φ) U :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp h.smooth (mapsTo_image ..))

theorem IsEllipticChart.partial_scalar_comp_bound (h : IsEllipticChart g m L o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (z : coordinateBall n r) {A : ℝ}
    (hg : Real.sqrt (normGradSqFun g f (φ z)) ≤ A) (i : I) :
    |partialDeriv i (f ∘ φ) (z : E)| ≤ A * (L * modelBasisBound n) := by
  let w (y : coordinateBall n r) := f (φ y)
  have hEq : EqOn (parameterScalar w) (f ∘ φ) U := fun y hy =>
    parameterScalar_apply (f := w) ⟨y, hy⟩
  rw [← partialDeriv_eqOn hEq i z.property, partialDeriv_parameterScalar z i
    (h.chart.contMDiff_scalar_restriction hf),
    ← inner_gradFun h.chart.coordinateMetric w z (modelBasis n i)]
  have hgn := h.chart.normGradSq_param z ((hf.contMDiffAt
    (h.chart.coordinateDiffeomorph.open_target.mem_nhds ⟨z, z.property, rfl⟩)).mdifferentiableAt
    (by simp))
  have hgl : Real.sqrt (normGradSqFun h.chart.coordinateMetric w z) ≤ A := hgn ▸ hg
  exact (abs_inner_le_sqrt_mul_sqrt _ _ _ _).trans
    (mul_le_mul hgl (h.chart.basis_length_le h.ellipticity z i) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans hg))

/-- Principal matrices and their uniform first-derivative bound are independent of the scalar. -/
def IsChart.principal (h : IsChart g o r φ) (i j : I) (z : E) :=
  parameterScalar (h.inverseEntry i j) z

theorem IsEllipticChart.principal_bounds (h : IsEllipticChart g m L o r φ) :
    ∃ Λ : ℝ≥0, Λ = Real.toNNReal (∑ _ : I, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
      modelBasisBound n) ∧ ∀ i j, LipschitzOnWith Λ (h.chart.principal i j) U := by
  refine ⟨_, rfl, fun i j => ?_⟩
  apply (convex_ball (0 : E) r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => ((contDiffOn_parameterScalar (h.chart.contMDiff_inverseEntry i j)).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
  intro x hx
  apply NNReal.coe_le_coe.mp
  apply (covector_norm_le_of_basis (fun _ => Real.toNNReal (inversePartialBound n m L r))
    (fun k => ?_)).trans (Real.le_coe_toNNReal _)
  exact (h.chart.partial_inverseEntry_bound h.ellipticity ⟨x, hx⟩ i j k).trans
    (Real.le_coe_toNNReal _)

variable [SigmaCompactSpace M]

theorem IsChart.principal_harmonic (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U))
    (hh : ∀ y ∈ φ '' U, laplacian (LeviCivita g) g f y = 0) {x : E} (hx : x ∈ U) :
    (∑ i, ∑ j, h.principal i j x * partialDeriv i (partialDeriv j (f ∘ φ)) x) = 0 := by
  let z : coordinateBall n r := ⟨x, hx⟩
  let w (y : coordinateBall n r) := f (φ y)
  have hEq : EqOn (parameterScalar w) (f ∘ φ) U := fun y hy =>
    parameterScalar_apply (f := w) ⟨y, hy⟩
  have he := h.laplacian_eq_inverse_second_partials z (h.contMDiff_scalar_restriction hf)
  rw [h.laplacian_param hf, hh _ ⟨x, hx, rfl⟩] at he
  apply Eq.trans _ he.symm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← partialDeriv_eqOn (partialDeriv_eqOn hEq j) i hx]
  change parameterScalar (h.inverseEntry i j) (z : E) * _ = _
  rw [parameterScalar_apply]

theorem IsChart.standard_harmonic (h : IsChart g o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U))
    (hh : ∀ y ∈ φ '' U, laplacian (LeviCivita g) g f y = 0) {x : E} (hx : x ∈ U) :
    (∑ p, ∑ q, standardPrincipal (modelBasis n) h.principal p q x *
      jetDir (e p) (jetDir (e q) (f ∘ φ)) x) = 0 := by
  let H := fderiv ℝ (fderiv ℝ (f ∘ φ)) x
  have hd := ((h.contDiffOn_scalar_comp hf).fderiv_of_isOpen (m := 1) isOpen_ball
    (by simp)).differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hx)
  have hjet (v w : E) : jetDir v (jetDir w (f ∘ φ)) x = H v w := by
    let ev := ContinuousLinearMap.apply ℝ ℝ w
    exact DFunLike.congr_fun (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v
  simp only [hjet, contract_standardPrincipal]
  simp_rw [← hjet]
  exact h.principal_harmonic hf hh hx

theorem IsEllipticChart.scalarFluxBounds_of_harmonic (h : IsEllipticChart g m L o r φ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U))
    (hh : ∀ y ∈ φ '' U, laplacian (LeviCivita g) g f y = 0) {A : ℝ}
    (hg : ∀ x ∈ U, Real.sqrt (normGradSqFun g f (φ x)) ≤ A) :
    let J := A * (L * modelBasisBound n)
    ScalarFluxBounds h.chart.principal (f ∘ φ) U J (coordinateInverseBound n m)
      (n ^ 2 * (inversePartialBound n m L r * J)) (n * coordinateMetricBound n L) := by
  let J := A * (L * modelBasisBound n)
  have hs (i j : I) := contDiffOn_parameterScalar (h.chart.contMDiff_inverseEntry i j)
  have hg' (x : E) (hx : x ∈ U) (i : I) := h.partial_scalar_comp_bound hf ⟨x, hx⟩ (hg x hx) i
  refine ⟨hs, h.chart.contDiffOn_scalar_comp hf, ?_, hg', ?_, ?_⟩
  · intro x hx i j
    let z : coordinateBall n r := ⟨x, hx⟩
    change |parameterScalar (h.chart.inverseEntry i j) (z : E)| ≤ _
    rw [parameterScalar_apply, IsChart.inverseEntry, h.chart.inner_grad_linearCoordinate]
    exact h.chart.chartInvGram_bound h.ellipticity z i j
  · intro x hx
    rw [coordinateDiv_flux_eq (a := h.chart.principal) isOpen_ball hs
      (h.chart.contDiffOn_scalar_comp hf) hx,
      h.chart.principal_harmonic hf hh hx, add_zero]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, inversePartialBound n m L r * J := by
        apply Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (h.chart.partial_inverseEntry_bound h.ellipticity ⟨x, hx⟩ i j i)
          (hg' x hx j) (abs_nonneg _) ((abs_nonneg _).trans
            (h.chart.partial_inverseEntry_bound h.ellipticity ⟨x, hx⟩ i j i))
      _ = _ := by simp [J, ModelIndex, Coordinates]; ring
  · intro x hx d
    let z : coordinateBall n r := ⟨x, hx⟩
    change _ ≤ _ * (∑ i, ∑ j, h.chart.principal i j (z : E) * d i * d j)
    have hz := h.chart.inverseEntry_coercive h.ellipticity z d
    simpa only [IsChart.principal, parameterScalar_apply] using hz

end DifferentialGeometry.HarmonicRadius
