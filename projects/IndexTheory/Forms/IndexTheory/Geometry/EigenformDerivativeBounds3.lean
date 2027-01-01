import IndexTheory.Geometry.APSCylinderUniformBounds
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder

/-!
# Derivative bounds for eigenforms of the odd signature operator on a closed three-manifold

On a closed oriented Riemannian three-manifold, every covariant derivative of an eigenform of the
boundary operator `B` (on `Λ⁰ ⊕ Λ²`) is bounded pointwise by a polynomial in the eigenvalue
times the `L²` norm:
`|∇^j ξ(x)|² ≤ C_j (1 + |λ|)^{N_j} ‖ξ‖²` (`exists_evenSigEigen_covGrad_bound3`).

The proof is elliptic. The pointwise Sobolev bound in dimension three (DG,
`exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical`) applied to `∇^j S`
reduces to `L²` bounds for `∇^m S`, `m ≤ j + 2`. For functions these come from the all-order
Gårding inequality for the rough Laplacian (which is `-Δ₀`); for two-forms from the Sobolev
bound of the shifted Hodge Laplacian powers (`exists_twoFormHeatSemigroup_smoothInput_sobolev_bound3`
at time `0`) and the jet bound `hsJet_le`.
-/

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace EigenDeriv

open Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-! ### Pointwise Sobolev bound for covariant derivatives in dimension three -/

/-- `|∇^j S(x)|² ≤ C Σ_{i ≤ 2} ‖∇^{j+i} S‖²` for covariant tensors on a closed three-manifold. -/
theorem exists_fiberNormSq_iteratedCovGrad_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
          ((iteratedCovGrad g 0 s j S).toSection x) ≤
        C * (‖iteratedCovGrad g 0 s j S‖ ^ 2 + ‖iteratedCovGrad g 0 s (j + 1) S‖ ^ 2 +
          ‖iteratedCovGrad g 0 s (j + 2) S‖ ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (s + j)
  refine ⟨C ^ 2, sq_nonneg C, fun S x => ?_⟩
  have h := hpt (iteratedCovGrad g 0 s j S) x
  rw [o.dimension_eq] at h
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  exact h

/-! ### Functions -/

omit [I.Boundaryless] [T2Space M] in
private theorem ed_smoothFormToTensor_toTensorRSField
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

/-- The rough Laplacian of a function is `-Δ₀`. -/
theorem rawTensorConnLapSmooth_zeroForm [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (f : DifferentialForm I M 0) :
    rawTensorConnLapSmooth g 0 0 (smoothFormToTensor g f) =
      smoothFormToTensor g (-metricHodgeLaplacian3Zero g o f) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, ed_smoothFormToTensor_toTensorRSField,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![] := Subsingleton.elim _ _
  have hw := metricHodgeLaplacian3Zero_eq_neg_roughLap g o f x
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) f) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      ((-1 : ℝ) * metricHodgeLaplacian3Zero g o f x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD, hv]
  congr 1
  linarith

theorem rawTensorConnLapIter_zeroForm_eigen [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) {μ : ℝ}
    {f : DifferentialForm I M 0} (hf : metricHodgeLaplacian3Zero g o f = μ • f) (i : ℕ) :
    rawTensorConnLapIter g 0 0 i (smoothFormToTensor g f) =
      (-μ) ^ i • smoothFormToTensor g f := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih =>
    change rawTensorConnLapSmooth g 0 0 (rawTensorConnLapIter g 0 0 i (smoothFormToTensor g f)) = _
    rw [ih, ← map_smul, rawTensorConnLapSmooth_zeroForm g o, map_neg, map_smul, hf, smul_smul]
    rw [map_smul, ← neg_smul, pow_succ]
    congr 1
    ring

/-- **Derivative bounds for eigenfunctions of `Δ₀`.** -/
theorem exists_zeroFormEigen_covGrad_bound3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ℝ) (f : DifferentialForm I M 0),
      metricHodgeLaplacian3Zero g o f = μ • f → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
            ((iteratedCovGrad g 0 0 j (smoothFormToTensor g f)).toSection x) ≤
          C * (1 + |μ|) ^ (2 * (j + 2)) * ‖smoothFormToTensor g f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpt⟩ := exists_fiberNormSq_iteratedCovGrad_le g o 0 j
  obtain ⟨C₁, hC₁, hgard⟩ := exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter g 0 (j + 2)
  refine ⟨C₀ * 3 * (C₁ * (j + 3)) ^ 2, by positivity, fun μ f hf x => ?_⟩
  set S := smoothFormToTensor g f
  have hμ : (0 : ℝ) ≤ 1 + |μ| := by positivity
  have hlap : ∀ i ∈ Finset.range (j + 2 + 1),
      tensorL2Norm (I := I) (M := M) g 0 0 (rawTensorConnLapIter g 0 0 i S).toFun ≤
        (1 + |μ|) ^ (j + 2) * ‖S‖ := by
    intro i hi
    rw [← SmoothCcTensor.norm_def, rawTensorConnLapIter_zeroForm_eigen g o hf, norm_smul,
      Real.norm_eq_abs, abs_pow, abs_neg]
    have hi' : i ≤ j + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : |μ| ^ i ≤ (1 + |μ|) ^ (j + 2) :=
      (pow_le_pow_left₀ (abs_nonneg μ) (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg μ]) hi')
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hm : ∀ m, m ≤ j + 2 → ‖iteratedCovGrad g 0 0 m S‖ ≤
      C₁ * (j + 3) * ((1 + |μ|) ^ (j + 2) * ‖S‖) := by
    intro m hm
    have h := hgard m (by omega) S
    rw [← SmoothCcTensor.norm_def] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    refine (Finset.sum_le_sum hlap).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  have hB := hpt S x
  have hX : 0 ≤ C₁ * (j + 3) * ((1 + |μ|) ^ (j + 2) * ‖S‖) := by positivity
  have e0 := hm j (by omega)
  have e1 := hm (j + 1) (by omega)
  have e2 := hm (j + 2) le_rfl
  have s0 := pow_le_pow_left₀ (norm_nonneg _) e0 2
  have s1 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  calc riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
        ((iteratedCovGrad g 0 0 j S).toSection x)
      ≤ C₀ * (‖iteratedCovGrad g 0 0 j S‖ ^ 2 + ‖iteratedCovGrad g 0 0 (j + 1) S‖ ^ 2 +
          ‖iteratedCovGrad g 0 0 (j + 2) S‖ ^ 2) := hB
    _ ≤ C₀ * (3 * (C₁ * (j + 3) * ((1 + |μ|) ^ (j + 2) * ‖S‖)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        nlinarith
    _ = C₀ * 3 * (C₁ * (j + 3)) ^ 2 * (1 + |μ|) ^ (2 * (j + 2)) * ‖S‖ ^ 2 := by
        ring

/-! ### Two-forms -/

theorem shiftedLap_pow_eigen (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {ν : ℝ} {α : DifferentialForm I M 2} (hα : metricHodgeLaplacian3Two g o α = ν • α) (n : ℕ) :
    ((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α =
      (ν + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) ^ n • α := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hα, ← add_smul, smul_smul, ← pow_succ]

/-- **Derivative bounds for eigenforms of `Δ₂`.** -/
theorem exists_twoFormEigen_covGrad_bound3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℝ) (α : DifferentialForm I M 2),
      metricHodgeLaplacian3Two g o α = ν • α → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
            ((iteratedCovGrad g 0 2 j (smoothFormToTensor g α)).toSection x) ≤
          C * (1 + |ν|) ^ (2 * (j + 2)) * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpt⟩ := exists_fiberNormSq_iteratedCovGrad_le g o 2 j
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 (2 * (j + 2))
  obtain ⟨C₂, hC₂, hheat⟩ := exists_twoFormHeatSemigroup_smoothInput_sobolev_bound3 g o (j + 2)
  set κ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith [norm_nonneg (alternatingL2TwoFormCurvaturePotential g)]
  refine ⟨C₀ * 3 * (C₁ * C₂ * κ ^ (j + 2)) ^ 2, by positivity, fun ν α hα x => ?_⟩
  set S := smoothFormToTensor g α
  obtain ⟨u, hu, hbound⟩ := hheat 0 le_rfl α
  rw [shiftedLap_pow_eigen g o hα, map_smul, norm_smul, Real.norm_eq_abs, abs_pow] at hbound
  have hrepr : ccTensorToHs g 2 ((2 * (j + 2) : ℕ) : ℝ) S = u := by
    apply tensorHsToL2_injective (by positivity : (0 : ℝ) ≤ ((2 * (j + 2) : ℕ) : ℝ))
    rw [tensorHsToL2_ccTensorToHs, hu, twoFormHeatSemigroup_apply_smooth_eigenform3 g o le_rfl α hα,
      mul_zero, Real.exp_zero, one_smul]
    rfl
  have hj := hjet S
  rw [hrepr] at hj
  have hνκ : |ν + κ| ≤ κ * (1 + |ν|) := by
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg ν, neg_abs_le ν, le_abs_self ν]
  have hu' : ‖u‖ ≤ C₂ * κ ^ (j + 2) * ((1 + |ν|) ^ (j + 2) * ‖smoothFormToAlternatingL2 g 2 α‖) := by
    refine hbound.trans ?_
    rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hνκ _) (norm_nonneg _)
  have hm : ∀ m, m ≤ j + 2 → ‖iteratedCovGrad g 0 2 m S‖ ≤
      C₁ * C₂ * κ ^ (j + 2) * ((1 + |ν|) ^ (j + 2) * ‖smoothFormToAlternatingL2 g 2 α‖) := by
    intro m hm
    have h1 : ‖iteratedCovGrad g 0 2 m S‖ ≤
        ∑ i ∈ Finset.range (2 * (j + 2) + 1), ‖iteratedCovGrad g 0 2 i S‖ :=
      Finset.single_le_sum (f := fun i => ‖iteratedCovGrad g 0 2 i S‖)
        (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    refine h1.trans (hj.trans ?_)
    rw [mul_assoc C₁, mul_assoc C₁]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    exact hu'.trans (le_of_eq (by ring))
  have hB := hpt S x
  have e0 := hm j (by omega)
  have e1 := hm (j + 1) (by omega)
  have e2 := hm (j + 2) le_rfl
  have s0 := pow_le_pow_left₀ (norm_nonneg _) e0 2
  have s1 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  calc riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
        ((iteratedCovGrad g 0 2 j S).toSection x)
      ≤ C₀ * (‖iteratedCovGrad g 0 2 j S‖ ^ 2 + ‖iteratedCovGrad g 0 2 (j + 1) S‖ ^ 2 +
          ‖iteratedCovGrad g 0 2 (j + 2) S‖ ^ 2) := hB
    _ ≤ C₀ * (3 * (C₁ * C₂ * κ ^ (j + 2) *
          ((1 + |ν|) ^ (j + 2) * ‖smoothFormToAlternatingL2 g 2 α‖)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        nlinarith
    _ = C₀ * 3 * (C₁ * C₂ * κ ^ (j + 2)) ^ 2 * (1 + |ν|) ^ (2 * (j + 2)) *
          ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by
        ring

/-! ### Eigenforms of `B` on `Λ⁰ ⊕ Λ²` -/

omit [I.Boundaryless] in
theorem norm_smoothFormToTensor_zero_sq (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) :
    ‖smoothFormToTensor g f‖ ^ 2 = metricFormL2Inner g f f := by
  rw [← UniformSpace.Completion.norm_coe, ← real_inner_self_eq_norm_sq, smoothFormToTensor_inner]
  simp

omit [I.Boundaryless] in
theorem norm_smoothFormToAlternatingL2_two_sq (g : SmoothRiemannianMetric I M)
    (w : DifferentialForm I M 2) :
    ‖smoothFormToAlternatingL2 g 2 w‖ ^ 2 = 2 * metricFormL2Inner g w w := by
  rw [← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner]
  norm_num

/-- **Derivative bounds for eigenforms of the odd signature operator `B` on `Λ⁰ ⊕ Λ²`** of a
closed oriented Riemannian three-manifold: for `B ξ = λ ξ`, both components satisfy
`|∇^j ξ_k(x)|² ≤ C (1 + |λ|)^{4(j+2)} ‖ξ‖²`. -/
theorem exists_evenSigEigen_covGrad_bound3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (ξ : DifferentialForm I M 0 × DifferentialForm I M 2),
      evenSignatureOperator3 g o ξ = lam • ξ → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
            ((iteratedCovGrad g 0 0 j (smoothFormToTensor g ξ.1)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (j + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 ∧
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
            ((iteratedCovGrad g 0 2 j (smoothFormToTensor g ξ.2)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (j + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_zeroFormEigen_covGrad_bound3 g o j
  obtain ⟨C₂, hC₂, h2⟩ := exists_twoFormEigen_covGrad_bound3 g o j
  refine ⟨C₀ + 2 * C₂, by positivity, fun lam ξ hξ x => ?_⟩
  have hsq := evenSignatureOperator3_sq g o ξ
  rw [hξ, map_smul, hξ, smul_smul] at hsq
  have hΔ0 : metricHodgeLaplacian3Zero g o ξ.1 = (lam * lam) • ξ.1 :=
    (congrArg Prod.fst hsq).symm
  have hΔ2 : metricHodgeLaplacian3Two g o ξ.2 = (lam * lam) • ξ.2 :=
    (congrArg Prod.snd hsq).symm
  have hnorm : ‖evenFormToL2 g ξ‖ ^ 2 = metricFormL2Inner g ξ.1 ξ.1 + metricFormL2Inner g ξ.2 ξ.2 := by
    rw [← real_inner_self_eq_norm_sq, inner_evenFormToL2]
  have n1 := metricFormL2Inner_self_nonneg g ξ.1
  have n2 := metricFormL2Inner_self_nonneg g ξ.2
  have hX : (1 + |lam * lam|) ^ (2 * (j + 2)) ≤ (1 + |lam|) ^ (4 * (j + 2)) := by
    have h1 : 1 + |lam * lam| ≤ (1 + |lam|) ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg lam]
    calc (1 + |lam * lam|) ^ (2 * (j + 2)) ≤ ((1 + |lam|) ^ 2) ^ (2 * (j + 2)) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (1 + |lam|) ^ (4 * (j + 2)) := by
          rw [← pow_mul]
          congr 1
          ring
  have hP : 0 ≤ (1 + |lam|) ^ (4 * (j + 2)) := by positivity
  constructor
  · refine (h0 _ ξ.1 hΔ0 x).trans ?_
    rw [norm_smoothFormToTensor_zero_sq, hnorm]
    calc C₀ * (1 + |lam * lam|) ^ (2 * (j + 2)) * metricFormL2Inner g ξ.1 ξ.1
        ≤ C₀ * (1 + |lam|) ^ (4 * (j + 2)) * metricFormL2Inner g ξ.1 ξ.1 := by gcongr
      _ ≤ (C₀ + 2 * C₂) * (1 + |lam|) ^ (4 * (j + 2)) *
          (metricFormL2Inner g ξ.1 ξ.1 + metricFormL2Inner g ξ.2 ξ.2) := by
        gcongr
        · linarith
        · linarith
  · refine (h2 _ ξ.2 hΔ2 x).trans ?_
    rw [norm_smoothFormToAlternatingL2_two_sq, hnorm]
    calc C₂ * (1 + |lam * lam|) ^ (2 * (j + 2)) * (2 * metricFormL2Inner g ξ.2 ξ.2)
        ≤ C₂ * (1 + |lam|) ^ (4 * (j + 2)) * (2 * metricFormL2Inner g ξ.2 ξ.2) := by gcongr
      _ ≤ (C₀ + 2 * C₂) * (1 + |lam|) ^ (4 * (j + 2)) *
          (metricFormL2Inner g ξ.1 ξ.1 + metricFormL2Inner g ξ.2 ξ.2) := by
        nlinarith [mul_nonneg hC₀ hP, mul_nonneg hC₂ hP, mul_nonneg (mul_nonneg hC₀ hP) n1,
          mul_nonneg (mul_nonneg hC₂ hP) n1, mul_nonneg (mul_nonneg hC₀ hP) n2]

/-- **Uniform version up to order `k`**: one polynomial bound for all `j ≤ k`. -/
theorem exists_evenSigEigen_covGrad_bound3_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (ξ : DifferentialForm I M 0 × DifferentialForm I M 2),
      evenSignatureOperator3 g o ξ = lam • ξ → ∀ j ≤ k, ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
            ((iteratedCovGrad g 0 0 j (smoothFormToTensor g ξ.1)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (k + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 ∧
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
            ((iteratedCovGrad g 0 2 j (smoothFormToTensor g ξ.2)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (k + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 := by
  choose C hC hb using fun j => exists_evenSigEigen_covGrad_bound3 g o j
  refine ⟨∑ j ∈ Finset.range (k + 1), C j, Finset.sum_nonneg fun j _ => hC j,
    fun lam ξ hξ j hj x => ?_⟩
  have hCj : C j ≤ ∑ j ∈ Finset.range (k + 1), C j :=
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (by omega))
  have hp : (1 + |lam|) ^ (4 * (j + 2)) ≤ (1 + |lam|) ^ (4 * (k + 2)) :=
    pow_le_pow_right₀ (by linarith [abs_nonneg lam]) (by omega)
  have hN := sq_nonneg ‖evenFormToL2 g ξ‖
  have hP : 0 ≤ (1 + |lam|) ^ (4 * (j + 2)) := by positivity
  obtain ⟨b1, b2⟩ := hb j lam ξ hξ x
  have hS : 0 ≤ ∑ j ∈ Finset.range (k + 1), C j := Finset.sum_nonneg fun j _ => hC j
  have key : C j * (1 + |lam|) ^ (4 * (j + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), C j) * (1 + |lam|) ^ (4 * (k + 2)) * ‖evenFormToL2 g ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hCj hp hP hS) hN
  exact ⟨b1.trans key, b2.trans key⟩

end EigenDeriv

end IndexTheory

end
