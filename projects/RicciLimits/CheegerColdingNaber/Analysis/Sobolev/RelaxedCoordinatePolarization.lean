/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEuclideanCoordinateEnergy

/-! Actual pointwise energy and polarization on the nonlinear Euclidean coordinate family. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {k : ℕ}

/-- Exact nonlinear coordinate energy in ordinary Euclidean partial derivatives. -/
theorem relaxedSlopeEnergy_c1_coordinate_sum
    (F : C(X, EuclideanSpace ℝ (Fin k))) (hF : LipschitzWith 1 F)
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    relaxedSlopeEnergy μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp F.continuous⟩) =
        ENNReal.ofReal (∫ x, ∑ α,
          (fderiv ℝ ψ (F x) (EuclideanSpace.single α 1)) ^ 2 ∂μ) := by
  rw [relaxedSlopeEnergy_c1_of_euclidean_unit_coordinate_minima F hF hunit hψ]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin k) ℝ).norm_dual (fderiv ℝ ψ (F x))

/-- Any actual minimal slope of a C1 coordinate composition has the ordinary
sum-of-squares energy density almost everywhere. -/
theorem IsMinimalRelaxedSlope.ae_sq_eq_sum_of_c1_coordinates
    (F : C(X, EuclideanSpace ℝ (Fin k))) (hF : LipschitzWith 1 F)
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {f g : Lp ℝ 2 μ} (hf : IsMinimalRelaxedSlope μ f g) (hrep : f =ᵐ[μ] ψ ∘ F) :
    ∀ᵐ x ∂μ, g x ^ 2 = ∑ α, (fderiv ℝ ψ (F x) (EuclideanSpace.single α 1)) ^ 2 := by
  have hh := hf.ae_eq_norm_fderiv_comp_of_linear_minima hF
    (linear_minima_of_euclidean_unit_coordinate_minima F hunit) hψ hrep
  filter_upwards [hh] with x hx
  rw [hx]
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin k) ℝ).norm_dual (fderiv ℝ ψ (F x))

/-- Polarization on the full C1 coordinate family gives the ordinary dot
product of coordinate derivatives pointwise. No general Sobolev parallelogram
law or energy density of the coordinate family is assumed or asserted. -/
theorem ae_c1_coordinate_polarization
    (F : C(X, EuclideanSpace ℝ (Fin k))) (hF : LipschitzWith 1 F)
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    {ψ φ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 1 φ)
    {fp fm gp gm : Lp ℝ 2 μ}
    (hp : IsMinimalRelaxedSlope μ fp gp) (hm : IsMinimalRelaxedSlope μ fm gm)
    (hpr : fp =ᵐ[μ] fun x => ψ (F x) + φ (F x))
    (hmr : fm =ᵐ[μ] fun x => ψ (F x) - φ (F x)) :
    ∀ᵐ x ∂μ, (gp x ^ 2 - gm x ^ 2) / 4 =
      ∑ α, fderiv ℝ ψ (F x) (EuclideanSpace.single α 1) *
        fderiv ℝ φ (F x) (EuclideanSpace.single α 1) := by
  have hplus := hp.ae_sq_eq_sum_of_c1_coordinates F hF hunit (hψ.add hφ) hpr
  have hminus := hm.ae_sq_eq_sum_of_c1_coordinates F hF hunit (hψ.sub hφ) hmr
  filter_upwards [hplus, hminus] with x hx hy
  rw [hx, hy]
  simp only [fderiv_fun_add (hψ.differentiable (by norm_num) _) (hφ.differentiable (by norm_num) _),
    fderiv_fun_sub (hψ.differentiable (by norm_num) _) (hφ.differentiable (by norm_num) _),
    _root_.add_apply, _root_.sub_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro α _
  ring
end MeasureTheory
