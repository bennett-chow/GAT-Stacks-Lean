import Continuation.SignaturePreferredIntegral.Transport
import Continuation.SignaturePreferredIntegral.Parameter
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The genuine oriented simplex integral equals the metric integral on each selected chart ball. -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology
namespace IndexTheory.DeRham.OrientedBallParam.IsAffineInChart
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [CompactSpace M] {o : ManifoldOrientation I₄ M 4}
  {ψ : OrientedBallParam 3 o} {p : M} {A : P₄ ≃L[ℝ] E₄}

/-- Change of variables for an actual supported four-form in a positive affine chart. -/
theorem integralTopForm_eq_integralSimplex (h : ψ.IsAffineInChart p A)
    (g : SmoothRiemannianMetric I₄ M) {r : ℝ} (hr : r ≤ 1 / ((3 : ℝ) + 1))
    (η : DifferentialForm I₄ M 4) (hs : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralTopForm g o η = integralSimplex η ψ.simplex := by
  let K : E₄ ≃L[ℝ] P₄ := K₄
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let l := basisChartOrientationLift o b
  let φ := differentialFormEquivSmoothForm I₄ M 4 η
  let Q := ψ.toFun ∘ K
  let S := K ⁻¹' ψ.domain
  let χ := extChartAt I₄ p
  let C := χ ∘ Q
  let V := fun z : E₄ => pullbackModel η ψ.toFun (K z) (stdBasis 4)
  let F := fun y : P₄ => extendByZero 𝓘(ℝ, P₄) (ψ.parameterPullback η) y (stdBasis 4)
  let G := φ.1.signedInChartAt b p (fun x => l.signAt p x)
  have hi := φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact b
  have hd (z : E₄) (hz : z ∈ S) :
      HasFDerivWithinAt C (K.trans A).toContinuousLinearMap S z :=
    (h.hasFDerivAt_euclideanCoordinate z hz).hasFDerivWithinAt
  have hinj : InjOn C S := by
    intro x hx y hy he
    apply K.injective
    apply A.injective
    exact add_right_cancel ((h.coordinate_eq _ hx).symm.trans (he.trans (h.coordinate_eq _ hy)))
  have hpiece := (l.integrableOn_and_integral_chart_parameter_piece b φ.1 hi p
    (ψ.isOpen_domain.preimage K.continuous).measurableSet
    (fun _ => (K.trans A).toContinuousLinearMap) hd hinj V
    (fun z hz => h.preferredChart_coefficient η z hz)).2
  have hD : Metric.ball (0 : P₄) r ⊆ ψ.domain :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 1)).trans ψ.closedBall_subset)
  have hsχ : formTSupport η ⊆ χ.source := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hs hx
    exact h.mapsTo_source (hD hy)
  have hG : ∫ y in C '' S, G y ∂b.addHaar = ∫ y, G y ∂b.addHaar := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases ht : y ∈ χ.target
    · have hz : φ.1 (χ.symm y) = 0 := by
        by_contra hn
        have hm : χ.symm y ∈ formTSupport η := subset_closure hn
        obtain ⟨v, hv, hvy⟩ := hs hm
        apply hy
        refine ⟨K.symm v, ?_, ?_⟩
        · change K (K.symm v) ∈ ψ.domain
          simpa only [K.apply_symm_apply] using! hD hv
        · change χ (ψ.toFun (K (K.symm v))) = y
          rw [K.apply_symm_apply, hvy, χ.right_inv ht]
      dsimp only [G]
      rw [TauCeti.RoughForm.signedInChartAt_apply, dite_eq_left ht,
        TauCeti.RoughForm.inChartAt_apply, hz]
      exact mul_zero _
    · exact dite_eq_right ht
  have hF : ∫ z in S, V z ∂b.addHaar = ∫ y, F y := by
    have heq : EqOn V (F ∘ K) S := by
      intro z hz
      change pullbackModel η ψ.toFun (K z) (stdBasis 4) = F (K z)
      dsimp only [F]
      rw [extendByZero_of_mem _ _ hz, ψ.parameterPullback_apply]
    rw [setIntegral_congr_fun (ψ.isOpen_domain.preimage K.continuous).measurableSet heq,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
          change extendByZero 𝓘(ℝ, P₄) (ψ.parameterPullback η) (K z) (stdBasis 4) = 0
          have h0 : K z ∉ ψ.domainOpens := hz
          have he : extendByZero 𝓘(ℝ, P₄) (ψ.parameterPullback η) (K z) = 0 :=
            dite_eq_right h0
          exact congrArg (fun T : P₄ [⋀^Fin 4]→L[ℝ] ℝ => T (stdBasis 4)) he)]
    rw [show b.addHaar = volume from (EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    exact (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp K.toHomeomorph.measurableEmbedding F
  rw [ψ.integralSimplex_eq_parameterIntegral hr η hs, integralTopForm_eq_intrinsic,
    ← basisChartOrientationLift_represents o b]
  exact (TauCeti.integralTopForm_eq_chartIntegral l φ.1 hi p hsχ).trans
    ((l.chartIntegral_eq_integral φ.1 b p).trans
      ((congrArg (fun z : ℝ => (Orientation.signBasis l.modelOrientation b : ℝ) * z) hG.symm).trans
        (hpiece.trans hF)))
end IndexTheory.DeRham.OrientedBallParam.IsAffineInChart
