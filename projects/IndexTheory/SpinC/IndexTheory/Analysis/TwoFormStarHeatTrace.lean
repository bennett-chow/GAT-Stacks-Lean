import IndexTheory.Analysis.TwoFormHeatEigenspaceTrace
import IndexTheory.Analysis.TwoFormStarHeatSummability
import IndexTheory.Hodge.DeRhamTwoFormSignature

/-! # The actual star-inserted heat sum and the de Rham signature

Positive-time absolute convergence permits grouping the actual Hilbert basis
by full eigenspaces. Nonzero Hodge eigenspaces cancel. The zero eigenspace is
identified with actual smooth harmonic forms, including when this space is zero.
-/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

omit [CompactSpace M] [T2Space M] in
private theorem star_zero_eigenspace_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    LinearMap.trace ℝ (eigenspace (metricHodgeLaplacianTwoForm g o) 0)
      (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let e := LinearEquiv.ofEq _ _ (eigenspace_zero (metricHodgeLaplacianTwoForm g o))
  have he : e.conj (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap =
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    rfl
  simpa only [he] using
    (LinearMap.trace_conj' (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap e).symm

private theorem star_resolvent_zero_rate_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (hrate : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o hμ).toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  rw [metricHodgeStarResolventEigenspaceTwoForm_trace, hrate, star_zero_eigenspace_trace]

private theorem harmonic_trace_zero_of_no_zero_mode
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (hz : ¬ HasEigenvalue (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹) :
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap = 0 := by
  let c : ℝ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hc : c ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos
    (norm_nonneg (alternatingL2TwoFormCurvaturePotential g)) zero_lt_one)
  have hrate : (c⁻¹)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0 := by
    rw [inv_inv]; exact sub_self c
  have hspace : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap c⁻¹ = ⊥ :=
    not_not.mp hz
  let : Subsingleton (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap c⁻¹) :=
    Submodule.subsingleton_iff_eq_bot.mpr hspace
  have he : (metricHodgeStarResolventEigenspaceTwoForm g o (inv_ne_zero hc)).toLinearMap = 0 :=
    Subsingleton.elim _ _
  calc
    _ = LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap c⁻¹)
        (metricHodgeStarResolventEigenspaceTwoForm g o (inv_ne_zero hc)).toLinearMap :=
      (star_resolvent_zero_rate_trace g o (inv_ne_zero hc) hrate).symm
    _ = 0 := by rw [he, map_zero]

private theorem star_heat_block_value
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (t : ℝ)
    (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap) :
    Real.exp (-((μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
      LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
        (metricHodgeStarResolventEigenspaceTwoForm g o
          (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property))).toLinearMap =
    if (μ : ℝ) = (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ then
      LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
        (metricHodgeStarHarmonicTwoForm g o).toLinearMap else 0 := by
  classical
  by_cases hμ : (μ : ℝ) = (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  · rw [ite_eq_left hμ]
    have hrate : (μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0 := by
      rw [hμ, inv_inv, sub_self]
    have hw : Real.exp (-((μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) = 1 := by
      rw [hrate, neg_zero, zero_mul, Real.exp_zero]
    exact (congrArg (fun x : ℝ => x * _) hw).trans
      ((one_mul _).trans (star_resolvent_zero_rate_trace g o _ hrate))
  · rw [ite_eq_right hμ]
    have hrate : (μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≠ 0 := by
      intro h
      apply hμ
      apply inv_injective
      rw [inv_inv]
      exact sub_eq_zero.mp h
    exact (congrArg (fun x : ℝ => _ * x)
      (metricHodgeStarResolventEigenspaceTwoForm_trace_eq_zero g o _ hrate)).trans (mul_zero _)

private theorem tsum_subtype_singleton {p : ℝ → Prop} (a b : ℝ)
    (hb : ¬ p a → b = 0) :
    (∑' x : {x // p x}, if (x : ℝ) = a then b else 0) = b := by
  classical
  by_cases hp : p a
  · rw [tsum_eq_single (⟨a, hp⟩ : {x // p x})]
    · simp
    · intro x hx
      exact ite_eq_right (fun h => hx (Subtype.ext h))
  · simp only [hb hp, ite_self, tsum_zero]

/-- The absolutely convergent star-inserted heat sum equals the finite trace
of Hodge star on the actual smooth harmonic two-forms. -/
theorem tsum_twoFormStarHeat_diagonal_eq_harmonic_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    (∑' i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ) =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  classical
  calc
    _ = ∑' (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap)
        (j : Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))),
        ⟪metricHodgeStarTwoFormL2 g o
          (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩)),
          twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩⟫_ℝ :=
      (summable_twoFormStarHeat_diagonal g o ht).tsum_sigma
    _ = ∑' μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        if (μ : ℝ) = (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ then
          LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
            (metricHodgeStarHarmonicTwoForm g o).toLinearMap else 0 := by
      apply tsum_congr
      intro μ
      exact (tsum_fintype _).trans
        ((sum_twoFormStarHeat_eigenbasis_eq_weight_mul_trace g o ht.le μ).trans
          (star_heat_block_value g o t μ))
    _ = _ := tsum_subtype_singleton _ _ (harmonic_trace_zero_of_no_zero_mode g o)

/-- For every positive time, the actual star-inserted heat sum is the
signature of the existing de Rham wedge pairing. The singular intersection
pairing and the local curvature formula require separate comparisons. -/
theorem tsum_twoFormStarHeat_diagonal_eq_deRham_signature
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    (∑' i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ) =
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
      (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) := by
  rw [tsum_twoFormStarHeat_diagonal_eq_harmonic_trace g o ht]
  exact (deRhamTwoFormPairing_signature_eq_trace g o).symm

end IndexTheory.Analysis
