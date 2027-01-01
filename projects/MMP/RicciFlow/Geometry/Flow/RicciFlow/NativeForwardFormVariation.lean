/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardPhysicalEnergy
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime

/-! # First variation of the moving Dirichlet form on fixed scalar tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Fixed compact lifts in the reference space. At the endpoints only the
derivative within the closed slab is asserted. -/
def nativeForwardCoreVariation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let e := scalarMetricFamilyEnergy q g hb
  let pt := projIcc 0 T hT.le
  ∀ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f),
    let a := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q f hf hc⟩
    ∀ t ∈ Icc (0 : ℝ) T,
      let μ := riemannianVolumeMeasure I M (g t)
      let H := fun x => gradFun (g t) f x
      let W := fun x => 2 * ricciTensor (g t) x (H x) (H x) -
        metricScalarAt (g t) x * normGradSqFun (g t) f x
      e (pt t) a a = ∫ x, normGradSqFun (g t) f x ∂μ ∧
      Integrable W μ ∧
      HasDerivWithinAt (fun r => e (pt r) a a) (∫ x, W x ∂μ) (Icc 0 T) t ∧
      |∫ x, W x ∂μ| ≤ 3 * F.curvatureConstant * e (pt t) a a

/-- The physical variation on every given forward slab. -/
def nativeForwardFormVariationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ F : NativeSlabEvolution (c := c) S hT, nativeForwardCoreVariation S hT F

variable {D : RealTimeInterval}

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Connection

omit [SigmaCompactSpace M] in
private lemma fixed_gradient_rate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (f : M → ℝ) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    let g := S.family.metric t
    let v := gradFun g f x
    HasDerivAt (fun r => normGradSqFun (S.family.metric r) f x)
      (2 * ricciTensor g x v v) t := by
  intro g v
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := normGradSq_time S.family.metric (fun _ => f) (fun _ => 0) (S.ricciAt t x)
    (metricDerivAt S hS ⟨t, ht⟩ x) (fun w => by
      rw [mvfderiv_const, zero_apply]
      exact hasDerivAt_const _ _)
  change HasDerivAt _ (2 * metricRicciAt g x (vec2 v v) +
    2 * g.inner x (gradFun g (fun _ => 0) x) v) t at hd
  rw [metricRicciAt_apply_eq_ricciTensor, gradFun_eq_zero_of_mfderiv_eq_zero g _
    mfderiv_const, (g.inner x).map_zero₂, mul_zero, add_zero] at hd
  exact hd

private lemma compact_energy_rate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : t ∈ D.regular) :
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let H := gradFun (g t) f
    HasDerivAt (fun r => ∫ x, normGradSqFun (g r) f x ∂μ r)
      (∫ x, 2 * ricciTensor (g t) x (H x) (H x) -
        metricScalarAt (g t) x * normGradSqFun (g t) f x ∂μ t) t := by
  intro g μ H
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => normGradSqFun (g p.1) f p.2) (D.regular ×ˢ univ) :=
    gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun _ => f) (hf.comp contMDiff_snd).contMDiffOn
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    g D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl α i j)
    (fun s => normGradSqFun (g s) f) (hq.of_le (by simp)) hc
    (fun s _ x hx => by
      rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero (g s)
        (notMem_tsupport_iff_eventuallyEq.mp hx)]
      simp) ht
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) t := by
    simpa only [g, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨t, ht⟩ x v w
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [(fixed_gradient_rate S hS f ht x).deriv,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  dsimp only [H, g]
  ring

private lemma compact_rate_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hr : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ K * g.inner x v v)
    (hs : ∀ x, |metricScalarAt g x| ≤ K)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    let μ := riemannianVolumeMeasure I M g
    let H := gradFun g f
    let W := fun x => 2 * ricciTensor g x (H x) (H x) -
      metricScalarAt g x * normGradSqFun g f x
    Integrable W μ ∧ |∫ x, W x ∂μ| ≤ 3 * K * ∫ x, normGradSqFun g f x ∂μ := by
  intro μ H W
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hq : Integrable (normGradSqFun g f) μ := by
    apply (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra he
    apply hx
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp he)]
    simp
  have hw : Continuous W :=
    (continuous_const.mul (ricciTensor_pairing_contMDiff g
      (gradFun_contMDiff_total g hf) (gradFun_contMDiff_total g hf)).continuous).sub
      ((metricScalar_smooth g).continuous.mul (normGradSqFun_continuous g hf))
  have hb (x : M) : ‖W x‖ ≤ 3 * K * normGradSqFun g f x := by
    have hn : 0 ≤ normGradSqFun g f x := metric_inner_self_nonneg g x _
    have ha : |ricciTensor g x (H x) (H x)| ≤ K * normGradSqFun g f x := hr x _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn]
    linarith only [ha, mul_le_mul_of_nonneg_right (hs x) hn]
  have hi := hq.const_mul (3 * K)
  refine ⟨hi.mono' hw.aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall hb)

private lemma core_form_eq (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    let a := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q f hf hc⟩
    let b := scalarH1MetricEquiv q g hb a
    scalarMinimalEnergy g b b = ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  rw [scalarH1MetricEquiv_ofScalar, scalarMinimalEnergy_smoothToTensorH1Compl]
  simp only [SmoothCcTensor.scalar0_ofScalar]
  rfl

/-- The positive inverse-metric term and the negative volume term for the
actual minimal form at a fixed compactly supported scalar. -/
theorem native_forward_form_variation
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardFormVariationContract S := by
  intro hS c T hT hKD F
  unfold nativeForwardCoreVariation
  intro q g hb e pt f hf hc a t ht μ H W
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      e (pt r) a a = ∫ x, normGradSqFun (g r) f x ∂riemannianVolumeMeasure I M (g r) := by
    rw [show pt r = ⟨r, hr⟩ from projIcc_of_mem hT.le hr]
    exact core_form_eq q (g r) (hb r hr) f hf hc
  have hj : c - T + t ∈ Icc (c - T) c :=
    ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  obtain ⟨hi, hle⟩ := compact_rate_bound (g t) (F.ricciBound _ hj)
    (F.scalarBound _ hj) f hf hc
  refine ⟨he t ht, hi, ?_, by rw [he t ht]; exact hle⟩
  have hd := (compact_energy_rate S hS f hf hc (hKD hj)).comp t
    ((hasDerivAt_id' t).const_add (c - T))
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt.congr he (he t ht)

end DifferentialGeometry.PDE.RicciFlow
end
