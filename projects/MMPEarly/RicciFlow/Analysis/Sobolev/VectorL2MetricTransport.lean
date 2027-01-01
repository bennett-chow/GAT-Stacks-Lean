/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorOrthonormalCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Geometry.Measure.MetricComparison
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Native vector L² transport between comparable metrics

The same compact tangent field determines both completed classes. Physical metric
and volume comparison control the extension to the two native L² completions.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pointwise metric domination gives its physical squared vector-L² comparison,
including the determinant factor in the Riemannian volume. -/
theorem norm_sq_compactVectorToL2_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (W : compactlySupportedSmoothTangentSections I M) :
    ‖compactVectorToL2 h W‖ ^ 2 ≤
      (C * Real.sqrt (C ^ Module.finrank ℝ E)) * ‖compactVectorToL2 g W‖ ^ 2 := by
  let R := Real.sqrt (C ^ Module.finrank ℝ E)
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure I M h
  have hμ : ν ≤ ENNReal.ofReal R • μ := by
    apply Measure.le_iff.mpr
    intro s hs
    simpa only [Measure.smul_apply, smul_eq_mul] using
      DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
        g h hC hs (fun x _ v => hgh x v)
  have hi (k : SmoothRiemannianMetric I M) :
      Integrable (fun x => k.inner x (W.val x) (W.val x))
        (riemannianVolumeMeasure I M k) :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.integrable_vectorCore_mass k
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support W W
  have hgν : Integrable (fun x => g.inner x (W.val x) (W.val x)) ν :=
    ((hi g).smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have h₁ := integral_mono (hi h) (hgν.const_mul C) (fun x => hgh x (W.val x))
  have h₂ := integral_mono_measure hμ
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x (W.val x))
    ((hi g).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_const_mul] at h₁
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul] at h₂
  rw [← real_inner_self_eq_norm_sq, inner_compactVectorToL2,
    ← real_inner_self_eq_norm_sq, inner_compactVectorToL2]
  exact h₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hC.le)

private theorem norm_compactVectorToL2_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (W : compactlySupportedSmoothTangentSections I M) :
    ‖compactVectorToL2 h W‖ ≤
      Real.sqrt (C * Real.sqrt (C ^ Module.finrank ℝ E)) * ‖compactVectorToL2 g W‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hC.le (Real.sqrt_nonneg _))]
  exact norm_sq_compactVectorToL2_le_of_inner_le g h hC hgh W

/-- The canonical completion equivalence transports the same raw compact tangent field.
It is constructed from physical comparison bounds in both directions. -/
def vectorL2MetricEquiv (g h : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v) :
    TensorL2 1 0 g ≃L[ℝ] TensorL2 1 0 h :=
  (LinearEquiv.refl ℝ (compactlySupportedSmoothTangentSections I M)).extend
    (compactVectorToL2 g) (compactVectorToL2 h)
    (denseRange_compactTangentTensorL2 g)
    ⟨_, norm_compactVectorToL2_le_of_inner_le g h hC hgh⟩
    (denseRange_compactTangentTensorL2 h)
    ⟨_, norm_compactVectorToL2_le_of_inner_le h g hC hhg⟩

/-- The extension realizes the actual compact field in the target metric. -/
@[simp] theorem vectorL2MetricEquiv_compact (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v)
    (W : compactlySupportedSmoothTangentSections I M) :
    vectorL2MetricEquiv g h hC hgh hhg (compactVectorToL2 g W) = compactVectorToL2 h W := by
  exact LinearEquiv.extend_eq _ _ _ _ _ _ _ W

/-- The inverse extension realizes the same compact field in the original metric. -/
@[simp] theorem vectorL2MetricEquiv_symm_compact (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v)
    (W : compactlySupportedSmoothTangentSections I M) :
    (vectorL2MetricEquiv g h hC hgh hhg).symm (compactVectorToL2 h W) =
      compactVectorToL2 g W := by
  exact LinearEquiv.extend_symm_eq _ _ _ _ _ _ _ W

/-- Physical squared-norm comparison extends to every native completed vector. -/
theorem norm_sq_vectorL2MetricEquiv_le (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v)
    (u : TensorL2 1 0 g) :
    ‖vectorL2MetricEquiv g h hC hgh hhg u‖ ^ 2 ≤
      (C * Real.sqrt (C ^ Module.finrank ℝ E)) * ‖u‖ ^ 2 := by
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro W
  change ‖vectorL2MetricEquiv g h hC hgh hhg (compactVectorToL2 g W)‖ ^ 2 ≤ _
  rw [vectorL2MetricEquiv_compact]
  exact norm_sq_compactVectorToL2_le_of_inner_le g h hC hgh W

/-- The inverse has the same physical squared-norm comparison factor. -/
theorem norm_sq_vectorL2MetricEquiv_symm_le (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v)
    (u : TensorL2 1 0 h) :
    ‖(vectorL2MetricEquiv g h hC hgh hhg).symm u‖ ^ 2 ≤
      (C * Real.sqrt (C ^ Module.finrank ℝ E)) * ‖u‖ ^ 2 := by
  refine (denseRange_compactTangentTensorL2 h).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro W
  change ‖(vectorL2MetricEquiv g h hC hgh hhg).symm (compactVectorToL2 h W)‖ ^ 2 ≤ _
  rw [vectorL2MetricEquiv_symm_compact]
  exact norm_sq_compactVectorToL2_le_of_inner_le h g hC hhg W

/-- Every actually dense compact vector sequence remains dense after metric transport. -/
theorem denseRange_compactVectorToL2_of_metric_comparison
    (g h : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 < C)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ C * g.inner x v v)
    (hhg : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ C * h.inner x v v)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun j => compactVectorToL2 g (U j))) :
    DenseRange (fun j => compactVectorToL2 h (U j)) := by
  let F := vectorL2MetricEquiv g h hC hgh hhg
  have hd := F.surjective.denseRange.comp hU F.continuous
  simpa only [Function.comp_def, F, vectorL2MetricEquiv_compact] using hd

end DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private theorem reversed_metric_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T K : ℝ} (hK : 0 ≤ K)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
    (S.family.metric (c - t)).inner x v v ≤
        Real.exp (2 * K * T) * (S.family.metric c).inner x v v ∧
      (S.family.metric c).inner x v v ≤
        Real.exp (2 * K * T) * (S.family.metric (c - t)).inner x v v := by
  have hregular : Icc (c - t) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith [hr.1, hr.2, ht.2])
    simpa only [sub_sub_cancel] using hh
  have hpde := metricPDE_Icc S hS
    (fun r hr => D.regular_subset (hregular hr))
    (fun r hr => hregular ⟨hr.1.le, hr.2.le⟩)
  have hric : ∀ r ∈ Icc (c - t) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ K * (S.family.metric r).inner x v v := by
    intro r hr x v
    have hh := hRic (c - r) (by constructor <;> linarith [hr.1, hr.2, ht.2]) x v
    simpa only [sub_sub_cancel] using hh
  have hc := metricEquiv_Icc S.family.metric hpde hric c
    (show c ∈ Icc (c - t) c from ⟨by linarith [ht.1], le_rfl⟩) x v
  have htime : c - (c - t) = t := by ring
  rw [htime] at hc
  have hi : (S.family.metric (c - t)).inner x v v ≤
      Real.exp (2 * K * t) * (S.family.metric c).inner x v v := by
    have hh := mul_le_mul_of_nonneg_left hc.1 (Real.exp_pos (2 * K * t)).le
    simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using hh
  have he : Real.exp (2 * K * t) ≤ Real.exp (2 * K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by norm_num) hK))
  exact ⟨hi.trans (mul_le_mul_of_nonneg_right he
      (metric_inner_self_nonneg (S.family.metric c) x v)),
    hc.2.trans (mul_le_mul_of_nonneg_right he
      (metric_inner_self_nonneg (S.family.metric (c - t)) x v))⟩

private theorem metric_volume_exp_factor (K T : ℝ) (d : ℕ) :
    Real.exp (2 * K * T) * Real.sqrt (Real.exp (2 * K * T) ^ d) =
      Real.exp (((d : ℝ) + 2) * K * T) := by
  have hs : Real.sqrt (Real.exp (2 * K * T) ^ d) = Real.exp ((d : ℝ) * K * T) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (Real.exp_pos _).le).mpr
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hs, ← Real.exp_add]
  congr 1
  ring

/-- Actual Ricci control constructs native vector-L² metric equivalences and transports
all dense compact vector sequences. The estimate concerns squared physical norms.
The result also covers an empty or zero-length slab. -/
theorem exists_vectorL2MetricTransport
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (c T K : ℝ) (hK : 0 ≤ K)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v) :
    let g0 := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let Q := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K * T)
    ∃ F : ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 g0 ≃L[ℝ] TensorL2 1 0 (g t.val),
      (∀ t W, F t (compactVectorToL2 g0 W) = compactVectorToL2 (g t.val) W) ∧
      (∀ t u, ‖F t u‖ ^ 2 ≤ Q * ‖u‖ ^ 2) ∧
      (∀ t u, ‖(F t).symm u‖ ^ 2 ≤ Q * ‖u‖ ^ 2) ∧
      ∀ U : ℕ → compactlySupportedSmoothTangentSections I M,
        DenseRange (fun j => compactVectorToL2 g0 (U j)) →
        ∀ t : Icc (0 : ℝ) T,
          DenseRange (fun j => compactVectorToL2 (g t.val) (U j)) := by
  dsimp only
  let C := Real.exp (2 * K * T)
  have hC : 0 < C := Real.exp_pos _
  have hgh (t : Icc (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
      (S.family.metric (c - t.val)).inner x v v ≤ C * (S.family.metric c).inner x v v :=
    (reversed_metric_comparison S hS hK hreg hRic t.property x v).1
  have hhg (t : Icc (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
      (S.family.metric c).inner x v v ≤ C * (S.family.metric (c - t.val)).inner x v v :=
    (reversed_metric_comparison S hS hK hreg hRic t.property x v).2
  let F (t : Icc (0 : ℝ) T) := vectorL2MetricEquiv
    (S.family.metric c) (S.family.metric (c - t.val)) hC (hgh t) (hhg t)
  refine ⟨F, (fun t W => vectorL2MetricEquiv_compact _ _ hC (hgh t) (hhg t) W),
    ?_, ?_, ?_⟩
  · intro t u
    simpa only [C, metric_volume_exp_factor] using
      norm_sq_vectorL2MetricEquiv_le _ _ hC (hgh t) (hhg t) u
  · intro t u
    simpa only [C, metric_volume_exp_factor] using
      norm_sq_vectorL2MetricEquiv_symm_le _ _ hC (hgh t) (hhg t) u
  · intro U hU t
    exact denseRange_compactVectorToL2_of_metric_comparison _ _ hC (hgh t) (hhg t) U hU

end DifferentialGeometry.PDE.RicciFlow
