/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import RicciFlow.Analysis.Integration.L2.ScalarCompletion
import RicciFlow.Analysis.Sobolev.ScalarTensorEnergy

/-!
# The scalar realization of the native H¹ completion

The canonical projection to actual scalar L² is contractive and injective.
Injectivity follows by testing against compact smooth functions using the
first Green identity, without completeness or a finite-volume assumption.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Use the native Borel structure for actual-volume scalar integration. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical scalar L² realization of the native rank-zero H¹ completion. -/
def scalarH1ToL2 (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (tensor00ScalarL2Isometry g).toContinuousLinearMap.comp
    (TensorH1ComplToTensorL2 g 0 0)

/-- On the compact smooth core the scalar realization is the actual scalar quotient class. -/
theorem scalarH1ToL2_smoothToTensorH1Compl (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) =
      (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp
        (TensorRSField.scalar0 S.toCcTensor.toSection) := by
  change tensor00ScalarL2Isometry g
    (TensorH1ComplToTensorL2 g 0 0 (smoothToTensorH1Compl g 0 0 S)) = _
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact tensor00ScalarL2Isometry_toL2 g S.toCcTensor

/-- Forgetting derivative energy contracts the native H¹ norm. -/
theorem norm_scalarH1ToL2_apply_le (g : SmoothRiemannianMetric I M)
    (z : TensorH1Compl g 0 0) : ‖scalarH1ToL2 g z‖ ≤ ‖z‖ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_le (scalarH1ToL2 g).continuous.norm continuous_norm) ?_
  intro S
  change ‖tensor00ScalarL2Isometry g
    (TensorH1ComplToTensorL2 g 0 0 (smoothToTensorH1Compl g 0 0 S))‖ ≤
      ‖(S : TensorH1Compl g 0 0)‖
  rw [(tensor00ScalarL2Isometry g).norm_map,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem scalar0_hasCompactSupport (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) : HasCompactSupport (TensorRSField.scalar0 S.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toFun
  rw [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ)) Fin.elim0 = 0
  rw [hzero]
  rfl

private theorem exists_scalarGreenTest (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensorH1 g 0 0) :
    ∃ k : Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ z : TensorH1Compl g 0 0,
        ⟪z, smoothToTensorH1Compl g 0 0 T⟫_ℝ = ⟪scalarH1ToL2 g z, k⟫_ℝ := by
  let h := TensorRSField.scalar0 T.toCcTensor.toSection
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h := TensorRSField.scalar0_smooth _
  have hc : HasCompactSupport h := scalar0_hasCompactSupport g T.toCcTensor
  let lap := ΔG g ⟨h, hh⟩
  have hlap : ContMDiff I 𝓘(ℝ, ℝ) ∞ lap := Δ_g_contMDiff g ⟨h, hh⟩
  have hlapc : HasCompactSupport lap :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨h, hh⟩ hc)
  let k := h - lap
  have hkc : HasCompactSupport k := hc.sub hlapc
  have hkcont : Continuous k := hh.continuous.sub hlap.continuous
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hkmem : MemLp k 2 (riemannianVolumeMeasure I M g) :=
    hkcont.memLp_of_hasCompactSupport hkc
  refine ⟨hkmem.toLp k, ?_⟩
  intro z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_id.inner continuous_const)
      ((scalarH1ToL2 g).continuous.inner continuous_const)) ?_
  intro S
  change ⟪(S : TensorH1Compl g 0 0), (T : TensorH1Compl g 0 0)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe]
  rw [show scalarH1ToL2 g (S : TensorH1Compl g 0 0) =
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp
      (TensorRSField.scalar0 S.toCcTensor.toSection) from
      scalarH1ToL2_smoothToTensorH1Compl g S]
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := TensorRSField.scalar0_smooth _
  have hfh : Integrable (fun x => f x * h x) (riemannianVolumeMeasure I M g) :=
    (hf.continuous.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hflap : Integrable (fun x => f x * lap x) (riemannianVolumeMeasure I M g) :=
    (hf.continuous.mul hlap.continuous).integrable_of_hasCompactSupport hlapc.mul_left
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hf hh hc
  change (∫ x, g.inner x (gradFun g f x) (gradFun g h x)
    ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * lap x ∂riemannianVolumeMeasure I M g) at hgreen
  rw [SmoothCcTensorH1.inner_eq_scalar0_energy]
  change (∫ x, f x * h x ∂riemannianVolumeMeasure I M g) +
    (∫ x, g.inner x (gradFun g f x) (gradFun g h x)
      ∂riemannianVolumeMeasure I M g) = _
  rw [hgreen, L2.inner_def]
  calc
    _ = ∫ x, f x * k x ∂riemannianVolumeMeasure I M g := by
      simp only [k, Pi.sub_apply, mul_sub]
      rw [integral_sub hfh hflap]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2),
        MemLp.coeFn_toLp hkmem] with x hfx hkx
      rw [hfx, hkx]
      simp only [Real.inner_apply]
      rfl

/-- Compact Green testing makes the canonical scalar H¹ realization injective. -/
theorem scalarH1ToL2_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (scalarH1ToL2 g) := by
  intro u v huv
  apply ext_inner_right ℝ
  intro z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
  intro T
  obtain ⟨k, hk⟩ := exists_scalarGreenTest g T
  change ⟪u, smoothToTensorH1Compl g 0 0 T⟫_ℝ =
    ⟪v, smoothToTensorH1Compl g 0 0 T⟫_ℝ
  rw [hk, hk, huv]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
