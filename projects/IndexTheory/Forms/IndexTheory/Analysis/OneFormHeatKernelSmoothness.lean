import IndexTheory.Analysis.OneFormHeatKernel
import DifferentialGeometry.Analysis.Calculus.Smoothness.Tsum
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SlotCorrectionComponent
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.CompactChartJetBound
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Joint smoothness of the one-form heat kernel

Uniform covariant-derivative and chart-derivative bounds for positive-time heat flow on
one-forms, and smoothness of `(x, y) ↦ K_t(x, y)` as a section of the external hom bundle.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory
open Analysis


section PortOneFormHeatJetBound
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear_K1TwoFormHeatJetBound (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →ₗ[ℝ] TensorHs g 0 1 σ :=
  (ccToHsLin g 1 σ).comp ((smoothFormToTensor g).comp (smoothOneFormHeatSemigroup g o t ht))

private theorem heatSobolevLinear_toL2_K1TwoFormHeatJetBound {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ
        (heatSobolevLinear_K1TwoFormHeatJetBound g o σ t ht f) =
      (oneFormHeatSemigroup g o t f : TensorL2 0 1 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 1 σ (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothOneFormHeatSemigroup_toL2 g o t ht f)

private theorem heatSobolevLinear_continuous_K1TwoFormHeatJetBound {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear_K1TwoFormHeatJetBound g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 1
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear_K1TwoFormHeatJetBound g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (oneFormHeatSemigroup g o t (u n) : TensorL2 0 1 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear_K1TwoFormHeatJetBound g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2_K1TwoFormHeatJetBound] using hy
  have hx := (((tensorL2AlternatingProjection g 1).range.subtypeL.comp
    (oneFormHeatSemigroup g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2_K1TwoFormHeatJetBound g o hσ t ht x).symm

private def heatSobolevCLM_K1TwoFormHeatJetBound (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ] TensorHs g 0 1 σ :=
  ⟨heatSobolevLinear_K1TwoFormHeatJetBound g o σ t ht, heatSobolevLinear_continuous_K1TwoFormHeatJetBound g o hσ t ht⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of positive-time heat flow has an intrinsic
bound uniform over the manifold and all alternating L² inputs. The constant
may depend on the derivative order and the positive time. -/
theorem exists_uniform_oneFormHeat_covariantDerivative_bound
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 1).range) (x : M),
      riemannianFiberNormSq g 0 (1 + n) x
        ((iteratedCovGrad g 0 1 n
          (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f))).toSection x) ≤
        C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (1 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (1 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 1 n 3
  let A := heatSobolevCLM_K1TwoFormHeatJetBound g o ((3 + n : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)
  let D := iteratedCovGrad g 0 1 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (1 + n) j D‖) ≤
      C₁ * (C₂ * (‖A‖ * ‖f‖)) := by
    refine (hjet D).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact (hgrad S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (1 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- On every compact subset of a fixed chart, each coordinate derivative of
positive-time heat flow is uniformly bounded by the original L² input norm. -/
theorem exists_oneFormHeat_chartDerivative_bound
    (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 1).range) y, y ∈ K →
      ‖iteratedFDeriv ℝ m
        (tensorComponentEuclideanChart g 0 1
          (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)) α Fin.elim0 J) y‖ ≤
        C * ‖f‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let k : ℕ := 3 + m
  have hk : 2 * k > Module.finrank ℝ E + 2 * m := by rw [o.dimension_eq]; dsimp [k]; omega
  obtain ⟨C₀, hC₀, hchart⟩ := rawPullR_jet_le g 0 1 α Fin.elim0 J m k hk hK hKsub
  obtain ⟨C₁, hC₁, hpou⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g 0 1 (2 * k)
  obtain ⟨C₂, hC₂, hjet⟩ := hsJet_le g 1 (2 * (2 * k))
  let A := heatSobolevCLM_K1TwoFormHeatJetBound g o ((2 * (2 * k) : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f y hy => ?_⟩
  let S := smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)
  have hS := hpou S
  simp only [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm] at hS
  have hJ := (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  calc
    _ ≤ C₀ * ‖IntrinsicSobolev.SmoothCcTensor.toHs (2 * k) S‖ := hchart S y hy
    _ ≤ C₀ * (C₁ * (C₂ * (‖A‖ * ‖f‖))) :=
      mul_le_mul_of_nonneg_left
        (hS.trans (mul_le_mul_of_nonneg_left hJ hC₁)) hC₀
    _ = _ := by ring

end PortOneFormHeatJetBound


section PortOneFormHeatKernelSmoothness
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Bundle


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private abbrev HeatMode_K1TwoFormHeatKernelSmoothness (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))
private abbrev Eucl_K1TwoFormHeatKernelSmoothness := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private def eigenChart_K1TwoFormHeatKernelSmoothness (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E))
    (i : HeatMode_K1TwoFormHeatKernelSmoothness g) : Eucl_K1TwoFormHeatKernelSmoothness (E := E) → ℝ :=
  tensorComponentEuclideanChart g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
    α Fin.elim0 J

private theorem weighted_eigenChart_jet_bound_K1TwoFormHeatKernelSmoothness
    (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl_K1TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_K1TwoFormHeatKernelSmoothness g) y, y ∈ K →
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) *
        ‖iteratedFDeriv ℝ m (eigenChart_K1TwoFormHeatKernelSmoothness g o α J i) y‖ ≤ C := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := exists_oneFormHeat_chartDerivative_bound g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  have h := hbound (oneFormCurvatureShiftedResolventEigenbasis g i) y hy
  rw [(oneFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one i, mul_one] at h
  rw [smoothOneFormHeatSemigroup_eigenbasis, map_smul] at h
  have he : tensorComponentEuclideanChart g 0 1
      (Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) •
        smoothFormToTensor g (hodgeOneFormEigenform g o i)) α Fin.elim0 J =
      fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) •
        eigenChart_K1TwoFormHeatKernelSmoothness g o α J i z := by
    funext z
    simp only [tensorComponentEuclideanChart, Function.comp_apply,
      tensorChartComponentRaw_smul, eigenChart_K1TwoFormHeatKernelSmoothness, smul_eq_mul]
  rw [he, iteratedFDeriv_const_smul_apply'] at h
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact (rawPullR_contDiffAt g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private def cooledChart_K1TwoFormHeatKernelSmoothness (s : ℝ) (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E))
    (i : HeatMode_K1TwoFormHeatKernelSmoothness g) : Eucl_K1TwoFormHeatKernelSmoothness (E := E) → ℝ :=
  fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) *
    eigenChart_K1TwoFormHeatKernelSmoothness g o α J i z

private theorem cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness (s : ℝ) (α : M)
    (J : Fin 1 → Fin (Module.finrank ℝ E)) (i : HeatMode_K1TwoFormHeatKernelSmoothness g) :
    ContDiffOn ℝ ∞ (cooledChart_K1TwoFormHeatKernelSmoothness g o s α J i) (chartTargetEuclid (I := I) α) :=
  contDiffOn_const.mul (rawPullR_contDiffOn g 0 1
    (smoothFormToTensor g (hodgeOneFormEigenform g o i)) α Fin.elim0 J)

private theorem cooledChart_jet_bound_K1TwoFormHeatKernelSmoothness
    (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl_K1TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_K1TwoFormHeatKernelSmoothness g) y, y ∈ K →
      ‖iteratedFDeriv ℝ m (cooledChart_K1TwoFormHeatKernelSmoothness g o s α J i) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := weighted_eigenChart_jet_bound_K1TwoFormHeatKernelSmoothness g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  change ‖iteratedFDeriv ℝ m (fun z => Real.exp (-((i.1 : ℝ)⁻¹ -
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * s) • eigenChart_K1TwoFormHeatKernelSmoothness g o α J i z) y‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply']
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb i y hy
  exact (rawPullR_contDiffAt g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private theorem norm_iteratedFDeriv_comp_contraction_le_K1TwoFormHeatKernelSmoothness
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {O : Set X}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    (m : ℕ) {z : Y} (hz : L z ∈ O) :
    ‖iteratedFDeriv ℝ m (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ m f (L z)‖ := by
  have hpre := hO.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn
    hpre.uniqueDiffOn hz (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hz,
    iteratedFDerivWithin_of_isOpen m hO hz] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL))

private theorem cooledChart_pair_jet_bound_K1TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K L : Set (Eucl_K1TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_K1TwoFormHeatKernelSmoothness g) z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (fun q : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) =>
        cooledChart_K1TwoFormHeatKernelSmoothness g o s α J i q.1 * cooledChart_K1TwoFormHeatKernelSmoothness g o s β Q i q.2) z‖ ≤ C := by
  choose A hA hleft using fun j : ℕ => cooledChart_jet_bound_K1TwoFormHeatKernelSmoothness g o α J j s hs hK hKsub
  choose B hB hright using fun j : ℕ => cooledChart_jet_bound_K1TwoFormHeatKernelSmoothness g o β Q j s hs hL hLsub
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * B (m - j),
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j))
      (hB (m - j))), fun i z hz => ?_⟩
  let Oα := chartTargetEuclid (I := I) (M := M) α
  let Oβ := chartTargetEuclid (I := I) (M := M) β
  have hO : IsOpen (Oα ×ˢ Oβ) := (chartTargetEuclid_isOpen α).prod (chartTargetEuclid_isOpen β)
  have hzO : z ∈ Oα ×ˢ Oβ := ⟨hKsub hz.1, hLsub hz.2⟩
  have hf : ContDiffOn ℝ ∞
      (fun q : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) => cooledChart_K1TwoFormHeatKernelSmoothness g o s α J i q.1) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o s α J i).comp
    (contDiffOn_fst (s := Oα ×ˢ Oβ)) (fun _ h => h.1)
  have hh : ContDiffOn ℝ ∞
      (fun q : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) => cooledChart_K1TwoFormHeatKernelSmoothness g o s β Q i q.2) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o s β Q i).comp
    (contDiffOn_snd (s := Oα ×ˢ Oβ)) (fun _ h => h.2)
  have hb := norm_iteratedFDerivWithin_mul_le hf hh hO.uniqueDiffOn hzO
    (n := m) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hzO] at hb
  refine hb.trans (Finset.sum_le_sum fun j _ => ?_)
  have hl : ‖iteratedFDeriv ℝ j
      (fun q : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) => cooledChart_K1TwoFormHeatKernelSmoothness g o s α J i q.1) z‖ ≤ A j :=
    (norm_iteratedFDeriv_comp_contraction_le_K1TwoFormHeatKernelSmoothness (chartTargetEuclid_isOpen α)
      (cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o s α J i) (ContinuousLinearMap.fst ℝ (Eucl_K1TwoFormHeatKernelSmoothness (E := E)) (Eucl_K1TwoFormHeatKernelSmoothness (E := E)))
      (ContinuousLinearMap.norm_fst_le ..) j hzO.1).trans (hleft j i z.1 hz.1)
  have hr : ‖iteratedFDeriv ℝ (m - j)
      (fun q : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) => cooledChart_K1TwoFormHeatKernelSmoothness g o s β Q i q.2) z‖ ≤ B (m - j) :=
    (norm_iteratedFDeriv_comp_contraction_le_K1TwoFormHeatKernelSmoothness (chartTargetEuclid_isOpen β)
      (cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o s β Q i) (ContinuousLinearMap.snd ℝ (Eucl_K1TwoFormHeatKernelSmoothness (E := E)) (Eucl_K1TwoFormHeatKernelSmoothness (E := E)))
      (ContinuousLinearMap.norm_snd_le ..) (m - j) hzO.2).trans (hright (m - j) i z.2 hz.2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hr
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA j))

private def chartHeatMode_K1TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (J Q : Fin 1 → Fin (Module.finrank ℝ E)) (i : HeatMode_K1TwoFormHeatKernelSmoothness g) :
    Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) → ℝ := fun z =>
  Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
    (eigenChart_K1TwoFormHeatKernelSmoothness g o α J i z.1 * eigenChart_K1TwoFormHeatKernelSmoothness g o β Q i z.2)

private theorem chartHeatMode_contDiffOn_K1TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (J Q : Fin 1 → Fin (Module.finrank ℝ E)) (i : HeatMode_K1TwoFormHeatKernelSmoothness g) :
    ContDiffOn ℝ ∞ (chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β J Q i)
      (chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) := by
  apply contDiffOn_const.mul
  exact ((rawPullR_contDiffOn g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
    α Fin.elim0 J).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((rawPullR_contDiffOn g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
      β Fin.elim0 Q).comp contDiffOn_snd (fun _ h => h.2))

private theorem chartHeatMode_jet_majorant_K1TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t) {K L : Set (Eucl_K1TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ v : HeatMode_K1TwoFormHeatKernelSmoothness g → ℝ, Summable v ∧ ∀ i z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β J Q i) z‖ ≤ v i := by
  obtain ⟨C, _, hbound⟩ := cooledChart_pair_jet_bound_K1TwoFormHeatKernelSmoothness g o α β J Q m
    (t / 4) (by positivity) hK hL hKsub hLsub
  refine ⟨fun i => C * Real.exp (-(t / 2) *
    ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))),
    (summable_oneFormHeat_weights g o (half_pos ht)).mul_left C, fun i z hz => ?_⟩
  let r := (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)
  have he : chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β J Q i = fun q =>
      Real.exp (-(t / 2) * r) •
        (cooledChart_K1TwoFormHeatKernelSmoothness g o (t / 4) α J i q.1 * cooledChart_K1TwoFormHeatKernelSmoothness g o (t / 4) β Q i q.2) := by
    funext q
    change Real.exp (-r * t) * (_ * _) = _
    have hexp : Real.exp (-(t / 2) * r) * Real.exp (-r * (t / 4)) *
        Real.exp (-r * (t / 4)) = Real.exp (-r * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [cooledChart_K1TwoFormHeatKernelSmoothness]
    rw [smul_eq_mul, ← hexp]
    ring
  rw [he, iteratedFDeriv_const_smul_apply']
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hbound i z hz)
      (Real.exp_pos (-(t / 2) * r)).le
  have hO := (chartTargetEuclid_isOpen (I := I) α).prod (chartTargetEuclid_isOpen (I := I) β)
  exact (((cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o (t / 4) α J i).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((cooledChart_contDiffOn_K1TwoFormHeatKernelSmoothness g o (t / 4) β Q i).comp contDiffOn_snd (fun _ h => h.2)))
    |>.contDiffAt (hO.mem_nhds ⟨hKsub hz.1, hLsub hz.2⟩) |>.of_le (by exact_mod_cast le_top)

private theorem joint_chart_series_contDiffOn_K1TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 1 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {K L U V : Set (Eucl_K1TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hUK : U ⊆ K) (hVL : V ⊆ L) :
    ContDiffOn ℝ ∞ (fun z => ∑' i : HeatMode_K1TwoFormHeatKernelSmoothness g, chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β J Q i z) (U ×ˢ V) := by
  choose v hv hb using fun k => chartHeatMode_jet_majorant_K1TwoFormHeatKernelSmoothness g o α β J Q k t ht hK hL hKsub hLsub
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨y, hy⟩ := hVne
  refine DifferentialGeometry.Analysis.contDiffOn_tsum (v := v)
    (hU.prod hV).uniqueDiffOn (hUc.prod hVc) (fun i => ?_)
    (fun k _ => hv k) (fun k i z hz _ => ?_) (x₀ := (x, y)) ⟨hx, hy⟩
  · exact (chartHeatMode_contDiffOn_K1TwoFormHeatKernelSmoothness g o t α β J Q i).mono
      (fun z hz => ⟨hKsub (hUK hz.1), hLsub (hVL hz.2)⟩)
  · rw [iteratedFDerivWithin_of_isOpen k (hU.prod hV) hz]
    exact hb k i z ⟨hUK hz.1, hVL hz.2⟩

private theorem joint_chart_series_contDiffAt_K1TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 1 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {z : Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E)}
    (hz : z ∈ chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) :
    ContDiffAt ℝ ∞ (fun w => ∑' i : HeatMode_K1TwoFormHeatKernelSmoothness g, chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β J Q i w) z := by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) α) z.1 hz.1
  obtain ⟨s, hs, hbs⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) β) z.2 hz.2
  have hKr : Metric.closedBall z.1 (r / 2) ⊆ chartTargetEuclid (I := I) α := by
    intro x hx
    apply hbr
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hx
    linarith
  have hLs : Metric.closedBall z.2 (s / 2) ⊆ chartTargetEuclid (I := I) β := by
    intro y hy
    apply hbs
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hy
    linarith
  have hc := joint_chart_series_contDiffOn_K1TwoFormHeatKernelSmoothness g o α β J Q t ht
    (isCompact_closedBall z.1 (r / 2)) (isCompact_closedBall z.2 (s / 2)) hKr hLs
    (U := Metric.ball z.1 (r / 2)) (V := Metric.ball z.2 (s / 2))
    Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) (convex_ball _ _)
    ⟨z.1, Metric.mem_ball_self (half_pos hr)⟩ ⟨z.2, Metric.mem_ball_self (half_pos hs)⟩
    Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  exact hc.contDiffAt (prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
    (Metric.ball_mem_nhds _ (half_pos hs)))

private theorem elementary_basis_repr_K1TwoFormHeatKernelSmoothness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ X) (a : X [⋀^Fin k]→L[ℝ] ℝ) (P : Fin k ↪o Fin d) :
    (ContinuousAlternatingMap.elementaryCovectorBasis B).repr a P = a (B ∘ P) := by
  classical
  have h := congrArg (fun v : X [⋀^Fin k]→L[ℝ] ℝ => v (B ∘ P))
    ((ContinuousAlternatingMap.elementaryCovectorBasis B).sum_repr a)
  have hd (Q : Fin k ↪o Fin d) :
      Fin.multiKroneckerDelta (⇑Q) (⇑P) = if Q = P then (1 : ℝ) else 0 := by
    split_ifs with hQP
    · subst Q
      simpa using Fin.multiKroneckerDelta_comp_perm (R := ℝ) P.injective (Equiv.refl (Fin k))
    · exact Fin.multiKroneckerDelta_eq_zero (Equiv.Perm.orderEmb_ne_comp_perm hQP)
  simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.elementaryCovectorBasis_apply,
    ContinuousAlternatingMap.elementaryCovector_basis_eval B B.cDualBasis B.cDualBasis_apply_self,
    hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

private abbrev AltFiber_K1TwoFormHeatKernelSmoothness (x : M) := TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
private abbrev AltModel_K1TwoFormHeatKernelSmoothness := E [⋀^Fin 1]→L[ℝ] ℝ
private local instance (x : M) : FiniteDimensional ℝ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I) x) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private abbrev WedgeIndex_K1TwoFormHeatKernelSmoothness := Fin 1 ↪o Fin (Module.finrank ℝ E)
private def wedgeModelBasis_K1TwoFormHeatKernelSmoothness : Module.Basis (WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) ℝ (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) :=
  ContinuousAlternatingMap.elementaryCovectorBasis (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
private abbrev altTriv_K1TwoFormHeatKernelSmoothness (α : M) :=
  trivializationAt (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) (AltFiber_K1TwoFormHeatKernelSmoothness (I := I)) α

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem altTriv_base_K1TwoFormHeatKernelSmoothness {α x : M} (hx : x ∈ (chartAt H α).source) :
    x ∈ (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).baseSet := by
  change x ∈ (chartAt H α).source ∩ Set.univ
  exact ⟨hx, Set.mem_univ x⟩

omit [I.Boundaryless] [T2Space M] in
private theorem raw_form_chart_component_K1TwoFormHeatKernelSmoothness (a : DifferentialForm I M 1) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
    (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x (a x)) P =
      tensorChartComponentRaw g 0 1 (smoothFormToTensor g a) α Fin.elim0 P x := by
  rw [wedgeModelBasis_K1TwoFormHeatKernelSmoothness, elementary_basis_repr_K1TwoFormHeatKernelSmoothness,
    (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_apply_of_mem ℝ (altTriv_base_K1TwoFormHeatKernelSmoothness hx)]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  rw [tensorChartComponentRaw_eq_chartFrame g 0 1 (smoothFormToTensor g a) α hx Fin.elim0 P]
  change (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x) =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (chartFrameBasisModel (I := I) (M := M) α x 0 Fin.elim0)) •
      (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x)
  erw [MixedSection.eval₀_apply, chartFrameBasisModel_apply, Fin.prod_univ_zero, one_smul]

private theorem metric_pairing_hasSum_functional_K1TwoFormHeatKernelSmoothness
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι : Type*} (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (b : B) :
    HasSum (fun i => c i * F.inner b (v i) * l (u i)) (l (K b)) := by
  have hl (a : A) : D.inner a (D.flat.symm l) = l a := by
    rw [D.inner_comm]
    change D.flat (D.flat.symm l) a = l a
    rw [D.flat.apply_symm_apply]
  simpa only [hl] using hs b (D.flat.symm l)

private theorem metric_kernel_coordinate_sum_K1TwoFormHeatKernelSmoothness
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype κ] (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (Bv : Module.Basis κ ℝ B)
    (S : κ → ℝ) (hS : ∀ q, HasSum (fun i => c i * l (u i) * Bv.repr (v i) q) (S q))
    (b : B) : l (K b) = ∑ q, S q * F.inner b (Bv q) := by
  classical
  have hk := metric_pairing_hasSum_functional_K1TwoFormHeatKernelSmoothness D F K u v c hs l b
  have hsum := hasSum_sum (s := Finset.univ) (fun q _ => (hS q).mul_right (F.inner b (Bv q)))
  apply hk.unique
  convert hsum using 1
  ext i
  have hv := congrArg (F.flat b) (Bv.sum_repr (v i))
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  calc
    c i * F.inner b (v i) * l (u i) =
        (c i * l (u i)) * ∑ q, Bv.repr (v i) q * F.inner b (Bv q) := by
      change c i * F.flat b (v i) * l (u i) = _
      rw [← hv]
      simp only [MetricFiberData.inner]
      ring
    _ = ∑ q, c i * l (u i) * Bv.repr (v i) q * F.inner b (Bv q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

private def localWedge_K1TwoFormHeatKernelSmoothness (α : M) (P : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) (x : M) : AltFiber_K1TwoFormHeatKernelSmoothness (I := I) x :=
  (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).symmL ℝ x (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) P)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_contMDiffAt_K1TwoFormHeatKernelSmoothness (α : M) (P : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) {x : M}
    (hx : x ∈ (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, AltModel_K1TwoFormHeatKernelSmoothness (E := E))) ∞
      (fun y => TotalSpace.mk' (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) y (localWedge_K1TwoFormHeatKernelSmoothness (I := I) α P y)) x := by
  apply ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).contMDiffAt_section_iff hx).mpr
  apply (contMDiffAt_const (c := wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) P)).congr_of_eventuallyEq
  filter_upwards [(altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).open_baseSet.mem_nhds hx] with y hy
  rw [localWedge_K1TwoFormHeatKernelSmoothness, ← (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_apply_of_mem ℝ hy,
    (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_symmL hy]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem metric_fiber_inner_exterior_K1TwoFormHeatKernelSmoothness (x : M)
    (v w : AltFiber_K1TwoFormHeatKernelSmoothness (I := I) x) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_gram_contMDiffAt_K1TwoFormHeatKernelSmoothness (α : M) (P Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) {x : M}
    (hx : x ∈ (altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).baseSet) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (oneFormMetricData g y).inner (localWedge_K1TwoFormHeatKernelSmoothness (I := I) α P y) (localWedge_K1TwoFormHeatKernelSmoothness (I := I) α Q y)) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hi := ((Bundle.contMDiff_alternatingRiemannianMetric_inner
    (IB := I) (n := ∞) (F := E) (TangentSpace I) 1) x).clm_bundle_apply₂
    (localWedge_contMDiffAt_K1TwoFormHeatKernelSmoothness α P hx) (localWedge_contMDiffAt_K1TwoFormHeatKernelSmoothness α Q hx)
  have he (y : M) (v w : AltFiber_K1TwoFormHeatKernelSmoothness (I := I) y) :
      (oneFormMetricData g y).inner v w =
        (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 1).inner y v w := by
    rw [metric_fiber_inner_exterior_K1TwoFormHeatKernelSmoothness, metricExteriorInnerAt_eq_inv_factorial_alternatingInner]
    norm_num
  simp only [Bundle.contMDiffAt_totalSpace] at hi
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 1).inner y
        (localWedge_K1TwoFormHeatKernelSmoothness (I := I) α P y) (localWedge_K1TwoFormHeatKernelSmoothness (I := I) α Q y)) x := hi.2
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => he y _ _))

private def rawHeatMatrix_K1TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (P Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) (z : M × M) : ℝ :=
  ∑' i : HeatMode_K1TwoFormHeatKernelSmoothness g,
    Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
      (tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
          α Fin.elim0 P z.1 *
        tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
          β Fin.elim0 Q z.2)

private theorem eigenChart_at_chart_K1TwoFormHeatKernelSmoothness (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) (i : HeatMode_K1TwoFormHeatKernelSmoothness g) :
    eigenChart_K1TwoFormHeatKernelSmoothness g o α P i (toEuclidean (E := E) (extChartAt I α x)) =
      tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
        α Fin.elim0 P x := by
  simp only [eigenChart_K1TwoFormHeatKernelSmoothness, tensorComponentEuclideanChart, Function.comp_apply,
    symm_toEuclidean_symm_toEuclidean_extChartAt α hx]

private theorem rawHeatMatrix_hasSum_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    HasSum (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
            β Fin.elim0 Q y)) (rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) := by
  let a := toEuclidean (E := E) (extChartAt I α x)
  let b := toEuclidean (E := E) (extChartAt I β y)
  have ha := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α hx
  have hb := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β hy
  obtain ⟨v, hv, hbound⟩ := chartHeatMode_jet_majorant_K1TwoFormHeatKernelSmoothness g o α β P Q 0 t ht
    (isCompact_singleton (x := a)) (isCompact_singleton (x := b))
    (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
  have hs : Summable (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g => chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β P Q i (a, b)) :=
    Summable.of_norm_bounded hv (fun i => by
      simpa only [norm_iteratedFDeriv_zero] using hbound i (a, b) ⟨rfl, rfl⟩)
  have he (i : HeatMode_K1TwoFormHeatKernelSmoothness g) : chartHeatMode_K1TwoFormHeatKernelSmoothness g o t α β P Q i (a, b) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 1 (smoothFormToTensor g (hodgeOneFormEigenform g o i))
            β Fin.elim0 Q y) := by
    simp only [chartHeatMode_K1TwoFormHeatKernelSmoothness, a, b, eigenChart_at_chart_K1TwoFormHeatKernelSmoothness g o α hx, eigenChart_at_chart_K1TwoFormHeatKernelSmoothness g o β hy]
  exact (hs.congr he).hasSum

private theorem rawHeatMatrix_contMDiffAt_center_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q) (α, β) := by
  let a := toEuclidean (E := E) (extChartAt I α α)
  let b := toEuclidean (E := E) (extChartAt I β β)
  have hG := joint_chart_series_contDiffAt_K1TwoFormHeatKernelSmoothness g o α β P Q t ht
    (z := (a, b)) ⟨toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α (mem_chart_source H α),
      toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β (mem_chart_source H β)⟩
  let F : M × M → Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E) := fun z =>
    (toEuclidean (E := E) (extChartAt I α z.1), toEuclidean (E := E) (extChartAt I β z.2))
  have hα : ContMDiffAt I 𝓘(ℝ, Eucl_K1TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun x => toEuclidean (E := E) (extChartAt I α x)) α :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp α
      (contMDiffAt_extChartAt (I := I))
  have hβ : ContMDiffAt I 𝓘(ℝ, Eucl_K1TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun y => toEuclidean (E := E) (extChartAt I β y)) β :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp β
      (contMDiffAt_extChartAt (I := I))
  have hF : ContMDiffAt (I.prod I) 𝓘(ℝ, Eucl_K1TwoFormHeatKernelSmoothness (E := E) × Eucl_K1TwoFormHeatKernelSmoothness (E := E)) ∞ F (α, β) :=
    (hα.comp (α, β) contMDiffAt_fst).prodMk_space (hβ.comp (α, β) contMDiffAt_snd)
  apply (hG.comp_contMDiffAt (f := F) (x := (α, β)) hF).congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  apply tsum_congr
  intro i
  simp only [F, chartHeatMode_K1TwoFormHeatKernelSmoothness, eigenChart_at_chart_K1TwoFormHeatKernelSmoothness g o α hx,
    eigenChart_at_chart_K1TwoFormHeatKernelSmoothness g o β hy]

private theorem kernel_chart_coordinate_eq_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x
      (oneFormHeatKernel g o t ht x y (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J y))) P =
      ∑ Q, rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q (x, y) *
        (oneFormMetricData g y).inner (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J y) (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β Q y) := by
  classical
  let l : AltFiber_K1TwoFormHeatKernelSmoothness (I := I) x →ₗ[ℝ] ℝ :=
    ((wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).coord P).comp
      ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x).toLinearMap
  let By : Module.Basis (WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) ℝ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I) y) :=
    (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).map
      ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base_K1TwoFormHeatKernelSmoothness hy)).symm.toLinearEquiv
  have hBy (Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) : By Q = localWedge_K1TwoFormHeatKernelSmoothness (I := I) β Q y := by
    change ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base_K1TwoFormHeatKernelSmoothness hy)).symm
      (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) Q) = _
    rw [(altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).symm_continuousLinearEquivAt_eq (altTriv_base_K1TwoFormHeatKernelSmoothness hy)]
    rfl
  have hrepr (a : AltFiber_K1TwoFormHeatKernelSmoothness (I := I) y) (Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
      By.repr a Q = (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr
        ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).continuousLinearMapAt ℝ y a) Q := by
    simp only [By, Module.Basis.map_repr, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.symm_symm]
    rw [(altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).coe_continuousLinearEquivAt_eq (altTriv_base_K1TwoFormHeatKernelSmoothness hy)]
  have hS (Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
      HasSum (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g =>
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
          l (hodgeOneFormEigenform g o i x) * By.repr (hodgeOneFormEigenform g o i y) Q)
        (rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) := by
    convert rawHeatMatrix_hasSum_K1TwoFormHeatKernelSmoothness g o t ht α β P Q hx hy using 1
    ext i
    change _ * ((wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr
      ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x (hodgeOneFormEigenform g o i x)) P) *
        By.repr (hodgeOneFormEigenform g o i y) Q = _
    rw [hrepr, raw_form_chart_component_K1TwoFormHeatKernelSmoothness g _ α hx, raw_form_chart_component_K1TwoFormHeatKernelSmoothness g _ β hy]
    ring
  have hk := metric_kernel_coordinate_sum_K1TwoFormHeatKernelSmoothness (oneFormMetricData g x) (oneFormMetricData g y)
    (oneFormHeatKernel g o t ht x y) (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g => hodgeOneFormEigenform g o i x)
    (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g => hodgeOneFormEigenform g o i y)
    (fun i : HeatMode_K1TwoFormHeatKernelSmoothness g => Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (fun v w => hasSum_oneFormHeatKernel_inner g o t ht x y v w)
    l By (fun Q => rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) hS (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J y)
  change (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr
    ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x
      (oneFormHeatKernel g o t ht x y (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J y))) P = _ at hk
  simpa only [hBy] using hk

private def kernelInChart_K1TwoFormHeatKernelSmoothness (t : ℝ) (ht : 0 < t) (α β : M) (z : M × M) :
    AltModel_K1TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_K1TwoFormHeatKernelSmoothness (E := E) :=
  ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ z.1).comp
    ((oneFormHeatKernel g o t ht z.1 z.2).comp ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) β).symmL ℝ z.2))

private theorem rawHeatMatrix_gram_sum_contMDiffAt_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
      ∑ Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E), rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q z *
        (oneFormMetricData g z.2).inner (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J z.2)
          (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) := by
  classical
  have hterm (Q : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
      ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        rawHeatMatrix_K1TwoFormHeatKernelSmoothness g o t α β P Q z *
          (oneFormMetricData g z.2).inner (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J z.2)
            (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) := by
    have hgram : ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        (oneFormMetricData g z.2).inner (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J z.2)
          (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) :=
      (localWedge_gram_contMDiffAt_K1TwoFormHeatKernelSmoothness g β J Q (altTriv_base_K1TwoFormHeatKernelSmoothness (mem_chart_source H β))).comp
        (f := fun z : M × M => z.2) (α, β) contMDiffAt_snd
    exact (rawHeatMatrix_contMDiffAt_center_K1TwoFormHeatKernelSmoothness g o t ht α β P Q).mul hgram
  exact contMDiffAt_finsetSum (t := Finset.univ) (fun Q _ => hterm Q)

private theorem kernelInChart_coordinate_contMDiffAt_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z =>
      (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr
        (kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) J)) P) (α, β) := by
  classical
  have hs := rawHeatMatrix_gram_sum_contMDiffAt_K1TwoFormHeatKernelSmoothness g o t ht α β P J
  apply hs.congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  change (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr
    ((altTriv_K1TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ z.1
      (oneFormHeatKernel g o t ht z.1 z.2 (localWedge_K1TwoFormHeatKernelSmoothness (I := I) β J z.2))) P = _
  exact kernel_chart_coordinate_eq_K1TwoFormHeatKernelSmoothness g o t ht α β P J (x := z.1) (y := z.2) hx hy

private theorem kernelInChart_basis_contMDiffAt_K1TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (J : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun z => kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) J)) (α, β) := by
  let e := (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).equivFunL
  have hc : ContMDiffAt (I.prod I) 𝓘(ℝ, WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E) → ℝ) ∞
      (fun z => e (kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) J))) (α, β) :=
    contMDiffAt_pi_space.mpr (fun P => kernelInChart_coordinate_contMDiffAt_K1TwoFormHeatKernelSmoothness g o t ht α β P J)
  convert e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp (α, β) hc using 1
  funext z
  exact (e.symm_apply_apply _).symm

private theorem kernelInChart_contMDiffAt_K1TwoFormHeatKernelSmoothness (t : ℝ) (ht : 0 < t) (α β : M) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_K1TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ∞
      (kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β) (α, β) := by
  classical
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hs : ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ∞ (fun z =>
      ∑ J : WedgeIndex_K1TwoFormHeatKernelSmoothness (E := E), (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr v J •
        kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) J)) (α, β) :=
    contMDiffAt_finsetSum (fun J _ =>
      (contMDiffAt_const (I := I.prod I) (I' := 𝓘(ℝ, ℝ))
        (c := (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr v J)).smul
      (kernelInChart_basis_contMDiffAt_K1TwoFormHeatKernelSmoothness g o t ht α β J))
  convert hs using 1
  funext z
  calc
    _ = kernelInChart_K1TwoFormHeatKernelSmoothness g o t ht α β z
        (∑ J, (wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).repr v J • wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E) J) := by
      rw [(wedgeModelBasis_K1TwoFormHeatKernelSmoothness (E := E)).sum_repr]
    _ = _ := by simp only [map_sum, map_smul]

private local instance pullbackAltNormed_K1TwoFormHeatKernelSmoothness (f : M × M → M) :
    ∀ p, NormedAddCommGroup ((f *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p) :=
  fun p => inferInstanceAs (NormedAddCommGroup (AltFiber_K1TwoFormHeatKernelSmoothness (I := I) (f p)))

private local instance pullbackAltSpace_K1TwoFormHeatKernelSmoothness (f : M × M → M) :
    ∀ p, NormedSpace ℝ ((f *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p) :=
  fun p => inferInstanceAs (NormedSpace ℝ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I) (f p)))

private local instance kernelHomTopology_K1TwoFormHeatKernelSmoothness :
    TopologicalSpace (TotalSpace (AltModel_K1TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_K1TwoFormHeatKernelSmoothness (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p))) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I)))
    (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I)))

private local instance kernelHomFiber_K1TwoFormHeatKernelSmoothness :
    FiberBundle (AltModel_K1TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_K1TwoFormHeatKernelSmoothness (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I))) p)) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I)))
    (AltModel_K1TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_K1TwoFormHeatKernelSmoothness (I := I)))

/-- At each fixed positive time, the actual one-form heat kernel is a jointly
smooth section of the Hom bundle from the second pulled-back fiber to the first. -/
def oneFormHeatKernelSection (t : ℝ) (ht : 0 < t) :
    ContMDiffSection (I.prod I)
      ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)) p)) :=
  ⟨fun p => oneFormHeatKernel g o t ht p.1 p.2, by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply (kernelInChart_contMDiffAt_K1TwoFormHeatKernelSmoothness g o t ht p.1 p.2).congr_of_eventuallyEq
    have hnx := (continuous_fst.tendsto p)
      ((chartAt H p.1).open_source.mem_nhds (mem_chart_source H p.1))
    have hny := (continuous_snd.tendsto p)
      ((chartAt H p.2).open_source.mem_nhds (mem_chart_source H p.2))
    filter_upwards [hnx, hny] with z hx hy
    apply ContinuousLinearMap.ext
    intro v
    let ex := altTriv_K1TwoFormHeatKernelSmoothness (I := I) p.1
    let ey := altTriv_K1TwoFormHeatKernelSmoothness (I := I) p.2
    let fx : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.fst
    let fy : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.snd
    have hx' : z.1 ∈ ex.baseSet := altTriv_base_K1TwoFormHeatKernelSmoothness hx
    have hy' : z.2 ∈ ey.baseSet := altTriv_base_K1TwoFormHeatKernelSmoothness hy
    have hpx : z ∈ (ex.pullback fx).baseSet := hx'
    have hpy : z ∈ (ey.pullback fy).baseSet := hy'
    change (ex.pullback fx).continuousLinearMapAt ℝ z
      (oneFormHeatKernel g o t ht z.1 z.2 ((ey.pullback fy).symmL ℝ z v)) =
        ex.continuousLinearMapAt ℝ z.1
          (oneFormHeatKernel g o t ht z.1 z.2 (ey.symmL ℝ z.2 v))
    have hsymm : (ey.pullback fy).symmL ℝ z v = ey.symmL ℝ z.2 v := by
      rw [(ey.pullback fy).symmL_apply hpy, ey.symmL_apply hy',
        (ey.pullback fy).symm_apply hpy]
      rfl
    rw [hsymm]
    erw [(ex.pullback fx).continuousLinearMapAt_apply_of_mem ℝ hpx]⟩

/-- The smooth section is exactly the kernel constructed from heat evaluation. -/
@[simp] theorem oneFormHeatKernelSection_apply (t : ℝ) (ht : 0 < t) (p : M × M) :
    oneFormHeatKernelSection g o t ht p = oneFormHeatKernel g o t ht p.1 p.2 := rfl

end PortOneFormHeatKernelSmoothness

end IndexTheory
