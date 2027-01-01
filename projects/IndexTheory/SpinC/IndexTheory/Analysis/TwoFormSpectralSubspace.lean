import IndexTheory.Analysis.HodgeLaplacianTwoFormSpectralAction
import IndexTheory.Analysis.HodgeLaplacianTwoFormDomain
import IndexTheory.Analysis.HilbertBasisSpectralCutoff
import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit

/-! # Quantitative finite spectral subspaces of the Hodge Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

namespace IndexTheory.Analysis
private theorem repr_eq_zero_of_mem_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) {v : V}
    (hv : v ∈ Submodule.span ℝ (b '' s)) {i : ι} (hi : i ∉ s) : b.repr v i = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [b.repr_self, lp.single_apply, hij]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, lp.coeFn_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, hx, smul_zero]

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

private theorem norm_le_on_spectral_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {L : ℝ} (hL : 0 ≤ L) (x y : V)
    (hx : x ∈ Submodule.span ℝ (b '' {i | rate i ≤ L}))
    (hy : ∀ i, b.repr y i = rate i * b.repr x i) : ‖y‖ ≤ L * ‖x‖ := by
  apply norm_le_of_repr_bound b y x hL
  intro i
  rw [hy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hrate i)]
  by_cases hi : rate i ≤ L
  · exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  · rw [repr_eq_zero_of_mem_span b _ hx hi, norm_zero, mul_zero, mul_zero]

private theorem finite_subfamily_of_finiteDimensional_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι)
    [FiniteDimensional ℝ (Submodule.span ℝ (b '' s))] : s.Finite := by
  let v : s → Submodule.span ℝ (b '' s) := fun i =>
    ⟨b i, Submodule.subset_span ⟨i, i.property, rfl⟩⟩
  have hi : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (Submodule.span ℝ (b '' s)).subtype
      (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)
  let : Finite s := hi.finite
  exact Set.toFinite s

private theorem card_subfamily_eq_finrank_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) (hs : s.Finite) :
    Nat.card s = Module.finrank ℝ (Submodule.span ℝ (b '' s)) := by
  let : Fintype s := hs.fintype
  have hi := b.orthonormal.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective
  have hrange : Set.range (b ∘ (Subtype.val : s → ι)) = b '' s := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hi, hrange]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The span of the actual two-form modes with Hodge eigenvalue at most `L`. -/
def twoFormSpectralSubspace (g : SmoothRiemannianMetric I M) (L : ℝ) :
    Submodule ℝ (tensorL2AlternatingProjection g 2).range :=
  Submodule.span ℝ (twoFormCurvatureShiftedResolventEigenbasis g ''
    {i | (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L})

/-- Finite linear combinations of low modes belong to the actual operator domain. -/
theorem twoFormSpectralSubspace_le_hodgeLaplacianTwoFormL2_domain
    (g : SmoothRiemannianMetric I M) (L : ℝ) :
    twoFormSpectralSubspace g L ≤ (hodgeLaplacianTwoFormL2 g).domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact twoFormCurvatureShiftedResolventEigenbasis_mem_hodgeLaplacianTwoFormL2_domain g i

/-- The Hodge operator is bounded by the cutoff on its actual low spectral subspace. -/
theorem norm_hodgeLaplacianTwoFormL2_le_of_mem_spectralSubspace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (hu : (u : (tensorL2AlternatingProjection g 2).range) ∈ twoFormSpectralSubspace g L) :
    ‖hodgeLaplacianTwoFormL2 g u‖ ≤ L * ‖(u : (tensorL2AlternatingProjection g 2).range)‖ := by
  exact norm_le_on_spectral_span (twoFormCurvatureShiftedResolventEigenbasis g)
    (fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) hL _ _ hu (fun i => hodgeLaplacianTwoFormL2_repr_apply g u i)

private theorem spectralSubspace_weighted_bound [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L)
    (v : (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype) :
    let hc := tensorResolventL2_isCompactOperator g 0 2
    And (Summable (fun i : TensorEigenIdx g 0 2 =>
      (1 + TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 2 g) i) ^ 2))
    ((∑' i : TensorEigenIdx g 0 2,
      (1 + TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 2 g) i) ^ 2) ≤
      (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1) ^ 2 * ‖(v : TensorL2 0 2 g)‖ ^ 2) := by
  obtain ⟨u, hu, huv⟩ := v.property
  let ud : (hodgeLaplacianTwoFormL2 g).domain :=
    ⟨u, twoFormSpectralSubspace_le_hodgeLaplacianTwoFormL2_domain g L hu⟩
  obtain ⟨z, hz, hnz⟩ := hodgeLaplacianTwoFormL2_spectralH2_estimate g ud
  have hvz : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by norm_num : (0 : ℝ) ≤ 2) z = (v : TensorL2 0 2 g) := hz.trans huv
  have hcoeff (i : TensorEigenIdx g 0 2) :
      tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2) (v : TensorL2 0 2 g) i =
        z.coeff i := by rw [← hvz, tensorHsToL2_tensorL2Coeff]
  have hn : ‖z‖ ≤ (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1) *
      ‖(v : TensorL2 0 2 g)‖ := by
    have hA := norm_hodgeLaplacianTwoFormL2_le_of_mem_spectralSubspace g o hL ud hu
    have huvnorm : ‖u‖ = ‖(v : TensorL2 0 2 g)‖ := congrArg norm huv
    change ‖z‖ ≤ _ at hnz
    calc
      ‖z‖ ≤ ‖hodgeLaplacianTwoFormL2 g ud‖ +
          (‖tensorL2TwoFormCurvaturePotential g‖ + 1) * ‖u‖ := hnz
      _ ≤ L * ‖u‖ + (‖tensorL2TwoFormCurvaturePotential g‖ + 1) * ‖u‖ :=
        add_le_add hA (le_refl _)
      _ = _ := by rw [huvnorm]; ring
  constructor
  · simpa only [hcoeff, tensorSobolevWeight, Real.rpow_two] using z.weighted_summable
  · have heq : (∑' i : TensorEigenIdx g 0 2,
        (1 + TensorEigenIdx.lambda i) ^ 2 *
          (tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2)
            (v : TensorL2 0 2 g) i) ^ 2) = ‖z‖ ^ 2 := by
      rw [TensorHs.norm_sq_eq_tsum]
      apply tsum_congr
      intro i
      rw [hcoeff, tensorSobolevWeight, Real.rpow_two]
    rw [heq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hn 2

/-- A rough spectral cutoff quantitatively bounds the dimension of the actual
low Hodge spectral subspace. The threshold includes the produced curvature norm. -/
theorem twoFormSpectralSubspace_finrank_le_roughModeCount
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    Module.finrank ℝ (twoFormSpectralSubspace g L) ≤
      Nat.card {i : TensorEigenIdx g 0 2 //
        1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype
  have hb := (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 2)).finrank_le_card_of_weighted_bound S
    (fun i => 1 + TensorEigenIdx.lambda i)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 2 _)
    (fun u => (spectralSubspace_weighted_bound g o hL u).1)
    (fun u => (spectralSubspace_weighted_bound g o hL u).2)
  simpa only [S, Submodule.finrank_map_subtype_eq] using hb

/-- The actual two-form spectral subspace below any nonnegative cutoff is finite-dimensional. -/
theorem twoFormSpectralSubspace_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) : FiniteDimensional ℝ (twoFormSpectralSubspace g L) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype
  let : FiniteDimensional ℝ S := (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 2)).finiteDimensional_of_weighted_bound S
    (fun i => 1 + TensorEigenIdx.lambda i)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 2 _)
    (fun u => (spectralSubspace_weighted_bound g o hL u).1)
    (fun u => (spectralSubspace_weighted_bound g o hL u).2)
  exact FiniteDimensional.of_injective
    (Submodule.equivMapOfInjective (tensorL2AlternatingProjection g 2).range.subtype
      Subtype.val_injective (twoFormSpectralSubspace g L)).toLinearMap
    (LinearEquiv.injective _)

/-- Only finitely many actual Hodge eigenmodes lie below a fixed nonnegative cutoff,
including their finite multiplicities. -/
theorem twoFormEigenmodes_le_finite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    {i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) |
      (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L}.Finite := by
  let s : Set (Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :=
    {i | (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L}
  let : FiniteDimensional ℝ
      (Submodule.span ℝ (twoFormCurvatureShiftedResolventEigenbasis g '' s)) :=
    twoFormSpectralSubspace_finiteDimensional g o hL
  exact finite_subfamily_of_finiteDimensional_span (twoFormCurvatureShiftedResolventEigenbasis g) s

/-- Counting actual Hodge modes, with multiplicity, is controlled by the canonical
rough tensor cutoff and the norm of the geometric curvature potential. -/
theorem twoFormEigenmodes_count_le_roughModeCount
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {L : ℝ} (hL : 0 ≤ L) :
    Nat.card {i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) //
      (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L} ≤
      Nat.card {i : TensorEigenIdx g 0 2 //
        1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} := by
  have hc := card_subfamily_eq_finrank_span (twoFormCurvatureShiftedResolventEigenbasis g)
    _ (twoFormEigenmodes_le_finite g o hL)
  exact hc.trans_le (twoFormSpectralSubspace_finrank_le_roughModeCount g o hL)

end IndexTheory.Analysis
