import IndexTheory.Analysis.HodgeLaplacianTwoFormSpectralGap
import IndexTheory.Analysis.TwoFormHeatSemigroup

/-! # Exponential convergence of two-form heat flow to the kernel projection -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

namespace IndexTheory.Analysis

private theorem norm_le_of_repr_bound
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (x y : V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr x i‖ ≤ C * ‖b.repr y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp : ‖b.repr x‖ ≤ ‖C • b.repr y‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC] using h i
  simpa only [b.repr.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hp

private theorem heat_norm_le_of_spectral_gap
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : HilbertBasis ι ℝ V) (R : V →L[ℝ] V) (hR : IsSelfAdjoint R)
    (w : ι → ℝ) (hb : ∀ i, R (b i) = w i • b i) (c : ℝ)
    (S : V →L[ℝ] V) (δ t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ f i, b.repr (S f) i = Real.exp (-((w i)⁻¹ - c) * t) * b.repr f i)
    (hgap : ∀ i, (w i)⁻¹ - c = 0 ∨ δ ≤ (w i)⁻¹ - c) :
    ‖S - (eigenspace R.toLinearMap c⁻¹).starProjection‖ ≤ Real.exp (-δ * t) := by
  let K := eigenspace R.toLinearMap c⁻¹
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  change ‖S f - K.starProjection f‖ ≤ _
  apply norm_le_of_repr_bound b _ f (Real.exp_pos _).le
  intro i
  have hP : b.repr (K.starProjection f) i = inner ℝ (K.starProjection (b i)) f := by
    rw [b.repr_apply_apply]
    exact (K.starProjection_isSymmetric (b i) f).symm
  have hiEig : b i ∈ eigenspace R.toLinearMap (w i) := mem_eigenspace_iff.mpr (hb i)
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [hS]
  by_cases hi : (w i)⁻¹ - c = 0
  · have hiInv : (w i)⁻¹ = c := sub_eq_zero.mp hi
    have hiVal : w i = c⁻¹ := by
      rw [← hiInv, inv_inv]
    have hmem : b i ∈ K := by
      change b i ∈ eigenspace R.toLinearMap c⁻¹
      rw [← hiVal]
      exact hiEig
    have hp : K.starProjection (b i) = b i := Submodule.starProjection_eq_self_iff.mpr hmem
    have hcoeff : b.repr (K.starProjection f) i = b.repr f i := by
      rw [hP, hp, b.repr_apply_apply]
    rw [hcoeff]
    change ‖Real.exp (-((w i)⁻¹ - c) * t) * b.repr f i - b.repr f i‖ ≤ _
    rw [hi, neg_zero, zero_mul, Real.exp_zero, one_mul, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · have hm : c⁻¹ ≠ w i := by
      intro he
      apply hi
      rw [← he, inv_inv, sub_self]
    have hp : K.starProjection (b i) = 0 := by
      apply (K.starProjection_apply_eq_zero_iff).mpr
      intro v hv
      exact hR.isSymmetric.orthogonalFamily_eigenspaces hm ⟨v, hv⟩ ⟨b i, hiEig⟩
    have hcoeff : b.repr (K.starProjection f) i = 0 := by rw [hP, hp, inner_zero_left]
    rw [hcoeff, sub_zero, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hrate := (hgap i).resolve_left hi
    nlinarith [mul_le_mul_of_nonneg_right hrate ht]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Heat flow converges exponentially in operator norm to the actual Hodge
kernel projection, with a positive decay rate produced from compact geometry. -/
theorem exists_twoFormHeatSemigroup_exponentialDecay
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖twoFormHeatSemigroup g o t -
        (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection‖ ≤
        Real.exp (-δ * t) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_hodgeLaplacianTwoFormL2_spectralGap g o
  refine ⟨δ, hδ, fun t ht => ?_⟩
  exact heat_norm_le_of_spectral_gap (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (fun i => (i.1 : ℝ)) (twoFormCurvatureShiftedResolventEigenbasis_apply g)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) (twoFormHeatSemigroup g o t) δ t ht
    (fun f i => twoFormHeatSemigroup_repr_apply g o ht f i)
    (fun i => hgap (i.1 : ℝ) i.1.property)

end IndexTheory.Analysis
