/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import RicciFlow.Analysis.Integration.L2.ScalarLift
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The minimal scalar energy form

The existing completion of compact smooth rank-zero tensors carries the
nonnegative scalar energy form. Its shifted norm is exactly the native H¹ norm,
and on the compact core its pairing is the actual Riemannian gradient pairing.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical continuous energy pairing on the native scalar H¹ completion. -/
def scalarMinimalEnergy (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ :=
  (innerSL ℝ : TensorH1Compl g 0 0 →L[ℝ]
    TensorH1Compl g 0 0 →L[ℝ] ℝ) -
  (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] ℝ).bilinearComp
      (scalarH1ToL2 g) (scalarH1ToL2 g)

/-- The real scalar energy is symmetric. -/
theorem scalarMinimalEnergy_symm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a b = scalarMinimalEnergy g b a := by
  change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ =
    ⟪b, a⟫_ℝ - ⟪scalarH1ToL2 g b, scalarH1ToL2 g a⟫_ℝ
  rw [real_inner_comm a b, real_inner_comm (scalarH1ToL2 g a)]

/-- Forgetting derivatives loses precisely the scalar energy. -/
theorem norm_scalarH1ToL2_sq_add_scalarMinimalEnergy (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g a‖ ^ 2 + scalarMinimalEnergy g a a = ‖a‖ ^ 2 := by
  change ‖scalarH1ToL2 g a‖ ^ 2 +
    (⟪a, a⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g a⟫_ℝ) = ‖a‖ ^ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- The minimal scalar energy is nonnegative, including in dimension zero. -/
theorem scalarMinimalEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) : 0 ≤ scalarMinimalEnergy g a a := by
  have h := norm_scalarH1ToL2_apply_le g a
  have hn := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  nlinarith [norm_nonneg a, norm_nonneg (scalarH1ToL2 g a)]

/-- The native compact core has its original gradient pairing with coefficient one. -/
theorem scalarMinimalEnergy_smoothToTensorH1Compl (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensorH1 g 0 0) :
    scalarMinimalEnergy g (smoothToTensorH1Compl g 0 0 S)
      (smoothToTensorH1Compl g 0 0 T) =
      ∫ x, g.inner x
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
        (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  change ⟪(S : TensorH1Compl g 0 0), (T : TensorH1Compl g 0 0)⟫_ℝ -
    ⟪scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S),
      scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_eq_scalar0_energy,
    scalarH1ToL2_smoothToTensorH1Compl, scalarH1ToL2_smoothToTensorH1Compl]
  have hpair :
      ⟪(SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp
          (TensorRSField.scalar0 S.toCcTensor.toSection),
        (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2).toLp
          (TensorRSField.scalar0 T.toCcTensor.toSection)⟫_ℝ =
        ∫ x, TensorRSField.scalar0 S.toCcTensor.toSection x *
          TensorRSField.scalar0 T.toCcTensor.toSection x
          ∂riemannianVolumeMeasure I M g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2),
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)] with x hx hy
    rw [hx, hy, Real.inner_apply]
  rw [hpair]
  ring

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

/-- Actual canonical lifts of compact smooth scalar functions are dense in H¹. -/
theorem dense_scalar_lifts_tensorH1Compl (g : SmoothRiemannianMetric I M) :
    Dense {a : TensorH1Compl g 0 0 | ∃ (f : M → ℝ)
      (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f),
      a = smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩} := by
  have hd : DenseRange (smoothToTensorH1Compl g 0 0) :=
    UniformSpace.Completion.denseRange_coe
  apply Dense.mono ?_ hd
  rintro a ⟨S, rfl⟩
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := TensorRSField.scalar0_smooth _
  have hfc : HasCompactSupport f := scalar0_hasCompactSupport g S.toCcTensor
  refine ⟨f, hf, hfc, ?_⟩
  apply scalarH1ToL2_injective g
  rw [scalarH1ToL2_smoothToTensorH1Compl, scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x =>
    (congrFun (SmoothCcTensor.scalar0_ofScalar g f hf hfc) x).symm

/-- The scalar H¹ realization has dense range in actual-volume scalar L². -/
theorem scalarH1ToL2_denseRange (g : SmoothRiemannianMetric I M) :
    DenseRange (scalarH1ToL2 g) := by
  apply Dense.mono ?_
    (compactlySupportedSmoothFunctions_dense_image_in_Lp (p := 2) g (by norm_num))
  rintro u ⟨f, rfl⟩
  refine ⟨smoothToTensorH1Compl g 0 0
    ⟨SmoothCcTensor.ofScalar g f.1 f.1.contMDiff f.2⟩, ?_⟩
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x =>
    congrFun (SmoothCcTensor.scalar0_ofScalar g f.1 f.1.contMDiff f.2) x

/-- A form-Cauchy sequence with an L² limit converges in the original H¹ completion. -/
theorem scalarMinimalEnergy_closed (g : SmoothRiemannianMetric I M)
    (a : ℕ → TensorH1Compl g 0 0)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖scalarH1ToL2 g (a m - a n)‖ ^ 2 +
        scalarMinimalEnergy g (a m - a n) (a m - a n) < ε)
    (hu : Tendsto (fun n => scalarH1ToL2 g (a n)) atTop (𝓝 u)) :
    ∃ b : TensorH1Compl g 0 0,
      scalarH1ToL2 g b = u ∧ Tendsto a atTop (𝓝 b) ∧
      Tendsto (fun n => ‖scalarH1ToL2 g (a n - b)‖ ^ 2 +
        scalarMinimalEnergy g (a n - b) (a n - b)) atTop (𝓝 0) := by
  have hca : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h := hN m hm n hn
    rw [norm_scalarH1ToL2_sq_add_scalarMinimalEnergy] at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (a m - a n)]
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hca
  refine ⟨b, tendsto_nhds_unique ((scalarH1ToL2 g).continuous.tendsto b |>.comp hb) hu,
    hb, ?_⟩
  simp_rw [norm_scalarH1ToL2_sq_add_scalarMinimalEnergy]
  simpa using (hb.sub_const b).norm.pow 2

/-- An L²-zero limit of a form-Cauchy sequence cannot retain positive energy. -/
theorem scalarMinimalEnergy_closable (g : SmoothRiemannianMetric I M)
    (a : ℕ → TensorH1Compl g 0 0)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖scalarH1ToL2 g (a m - a n)‖ ^ 2 +
        scalarMinimalEnergy g (a m - a n) (a m - a n) < ε)
    (hu : Tendsto (fun n => scalarH1ToL2 g (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => scalarMinimalEnergy g (a n) (a n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, hlim, _⟩ := scalarMinimalEnergy_closed g a 0 hc hu
  have hbzero : b = 0 := by
    apply scalarH1ToL2_injective g
    simpa only [map_zero] using hb
  subst b
  have he (n : ℕ) : scalarMinimalEnergy g (a n) (a n) =
      ‖a n‖ ^ 2 - ‖scalarH1ToL2 g (a n)‖ ^ 2 := by
    have h := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (a n)
    linarith
  simp_rw [he]
  simpa using (hlim.norm.pow 2).sub (hu.norm.pow 2)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
