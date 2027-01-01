/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import RicciFlow.Analysis.Integration.L2.ScalarLift
import RicciFlow.Analysis.Sobolev.ScalarTensorEnergy
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Compact tests on open Riemannian submanifolds

Canonical zero extension preserves smooth compact tests, their actual scalar
and gradient energies, and the native rank-zero H¹ core pairing.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem grad_restrict (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (F : M → ℝ) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => F y) x = gradFun g F x := by
  apply metricFlatLinear_injective g (x : M)
  apply LinearMap.ext
  intro v
  change (g.restrictOpen U).inner x
    (gradFun (g.restrictOpen U) (fun y : U => F y) x) v =
    g.inner (x : M) (gradFun g F x) v
  erw [inner_gradFun, inner_gradFun]
  rw [mfderiv_restrict_open]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem extend_off (U : TopologicalSpace.Opens M) (f : U → ℝ)
    (x : M) (hx : x ∉ U) : (Subtype.val : U → M).extend f 0 x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Zero extension preserves the actual compact support and transports the gradient. -/
theorem zeroExtend_compactTest (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : U → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    let z : M → ℝ := (Subtype.val : U → M).extend f 0
    ContMDiff I 𝓘(ℝ, ℝ) ∞ z ∧ HasCompactSupport z ∧
    tsupport z = (Subtype.val : U → M) '' tsupport f ∧
    (∀ x : U, z x = f x) ∧ (∀ x : M, x ∉ U → z x = 0) ∧
    (∀ x : U, mfderiv I I (Subtype.val : U → M) x
      (gradFun (g.restrictOpen U) f x) = gradFun g z x) ∧
    (∀ x : M, x ∉ (Subtype.val : U → M) '' tsupport f → gradFun g z x = 0) := by
  let z : M → ℝ := (Subtype.val : U → M).extend f 0
  have he : ∀ x : U, z x = f x := Subtype.val_injective.extend_apply f 0
  have hs : tsupport z = (Subtype.val : U → M) '' tsupport f :=
    hfc.tsupport_extend_zero continuous_subtype_val Subtype.val_injective
  refine ⟨ContMDiff.extend_zero hfc hf, hfc.extend_zero continuous_subtype_val,
    hs, he, extend_off U f, ?_, ?_⟩
  · intro x
    rw [mfderiv_subtype_val_apply]
    have hr := grad_restrict g U z x
    rw [show (fun y : U => z y) = f from funext he] at hr
    exact hr
  · intro x hx
    by_contra hn
    exact hx (hs ▸ support_gradFun_subset g z hn)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] in
/-- Restriction inverts zero extension on ambient compact tests supported in the open set. -/
theorem restrict_compactTest (U : TopologicalSpace.Opens M) (F : M → ℝ)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hFc : HasCompactSupport F)
    (hFU : tsupport F ⊆ (U : Set M)) :
    let r : U → ℝ := fun x => F x
    ContMDiff I 𝓘(ℝ, ℝ) ∞ r ∧ HasCompactSupport r ∧
    tsupport r = (Subtype.val : U → M) ⁻¹' tsupport F ∧
    (Subtype.val : U → M).extend r 0 = F := by
  let r : U → ℝ := fun x => F x
  have hs : tsupport r = (Subtype.val : U → M) ⁻¹' tsupport F := by
    change closure (Function.support (F ∘ Subtype.val)) =
      Subtype.val ⁻¹' closure (Function.support F)
    rw [Function.support_comp_eq_preimage]
    exact (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val _).symm
  have hc : HasCompactSupport r := by
    change IsCompact (tsupport r)
    rw [hs]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hFc
      (by simpa only [Subtype.range_coe] using hFU)
  refine ⟨hF.comp contMDiff_subtype_val, hc, hs, ?_⟩
  funext x
  by_cases hx : x ∈ U
  · exact Subtype.val_injective.extend_apply r 0 ⟨x, hx⟩
  · rw [extend_off U r x hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hFU h))).symm

private theorem integral_restrict_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {a : M → ℝ} (ha : Continuous a)
    (haU : ∀ x, x ∉ U → a x = 0) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    (∫ x, a x ∂riemannianVolumeMeasure I M g) =
      ∫ x : U, a x ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero haU,
    ← map_riemannianVolumeMeasure_restrictOpen g U]
  exact integral_map continuous_subtype_val.measurable.aemeasurable ha.aestronglyMeasurable

private theorem eLpNorm_restrict_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {a : M → ℝ} (ha : Continuous a)
    (haU : ∀ x, x ∉ U → a x = 0) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    eLpNorm a 2 (riemannianVolumeMeasure I M g) =
      eLpNorm (fun x : U => a x) 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hs : Function.support a ⊆ (U : Set M) := by
    intro x hx
    by_contra hn
    exact hx (haU x hn)
  rw [← eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hs,
    ← map_riemannianVolumeMeasure_restrictOpen g U]
  exact eLpNorm_map_measure ha.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable

omit [T2Space M] [SigmaCompactSpace M] in
private theorem compact_gradient_data (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hfc : HasCompactSupport f) :
    Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) ∧
    HasCompactSupport (fun x => g.inner x (gradFun g f x) (gradFun g h x)) := by
  refine ⟨TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩), ?_⟩
  apply hfc.mono'
  intro x hx
  by_contra hn
  have hg : gradFun g f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset g f hne)
  apply hx
  change g.inner x (gradFun g f x) (gradFun g h x) = 0
  rw [hg, map_zero]
  rfl

private theorem compact_test_finite (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp f 2 (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x ^ 2) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g f x))
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨hcont, hcomp⟩ := compact_gradient_data g hf hf hfc
  have hc : HasCompactSupport (fun x => Real.sqrt
      (g.inner x (gradFun g f x) (gradFun g f x))) := by
    apply hcomp.mono
    intro x hx hz
    change g.inner x (gradFun g f x) (gradFun g f x) = 0 at hz
    apply hx
    change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
    rw [hz, Real.sqrt_zero]
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hfc,
    (Real.continuous_sqrt.comp hcont).memLp_of_hasCompactSupport hc,
    (hf.continuous.pow 2).integrable_of_hasCompactSupport ?_,
    hcont.integrable_of_hasCompactSupport hcomp⟩
  simpa only [pow_two] using (hfc.mul_right : HasCompactSupport (f * f))

/-- Zero extension preserves finite scalar and actual metric-gradient L² data separately. -/
theorem zeroExtend_compactTest_L2 (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : U → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let gU := g.restrictOpen U
    let μ := riemannianVolumeMeasure I M g
    let μU := riemannianVolumeMeasure I U gU
    let z : M → ℝ := (Subtype.val : U → M).extend f 0
    let nU : U → ℝ := fun x => Real.sqrt (gU.inner x (gradFun gU f x) (gradFun gU f x))
    let nM : M → ℝ := fun x => Real.sqrt (g.inner x (gradFun g z x) (gradFun g z x))
    MemLp f 2 μU ∧ MemLp nU 2 μU ∧ MemLp z 2 μ ∧ MemLp nM 2 μ ∧
    eLpNorm z 2 μ = eLpNorm f 2 μU ∧ eLpNorm nM 2 μ = eLpNorm nU 2 μU ∧
    Integrable (fun x => z x ^ 2) μ ∧ Integrable (fun x => f x ^ 2) μU ∧
    Integrable (fun x => g.inner x (gradFun g z x) (gradFun g z x)) μ ∧
    Integrable (fun x => gU.inner x (gradFun gU f x) (gradFun gU f x)) μU ∧
    (∫ x, z x ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μU) ∧
    (∫ x, g.inner x (gradFun g z x) (gradFun g z x) ∂μ) =
      (∫ x, gU.inner x (gradFun gU f x) (gradFun gU f x) ∂μU) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let z : M → ℝ := (Subtype.val : U → M).extend f 0
  obtain ⟨hz, hzc, hs, he, ho, hg, hgo⟩ := zeroExtend_compactTest g U f hf hfc
  obtain ⟨hf2, hnU2, hfsq, hfe⟩ := compact_test_finite (g.restrictOpen U) hf hfc
  obtain ⟨hz2, hnM2, hzsq, hze⟩ := compact_test_finite g hz hzc
  have he' : (fun x : U => z x) = f := funext he
  have hg' (x : U) : gradFun g z x = gradFun (g.restrictOpen U) f x := by
    have h := hg x
    rw [mfderiv_subtype_val_apply] at h
    exact h.symm
  have hp (x : U) : g.inner (x : M) (gradFun g z x) (gradFun g z x) =
      (g.restrictOpen U).inner x (gradFun (g.restrictOpen U) f x)
        (gradFun (g.restrictOpen U) f x) := by
    change g.inner (x : M) (gradFun g z x) (gradFun g z x) =
      g.inner (x : M) (gradFun (g.restrictOpen U) f x) (gradFun (g.restrictOpen U) f x)
    rw [hg' x]
  have hgo' (x : M) (hx : x ∉ U) : gradFun g z x = 0 := by
    apply hgo x
    rintro ⟨y, _, rfl⟩
    exact hx y.property
  have hnorm := eLpNorm_restrict_open g U hz.continuous ho
  rw [he'] at hnorm
  have hnc : Continuous (fun x => Real.sqrt
      (g.inner x (gradFun g z x) (gradFun g z x))) :=
    Real.continuous_sqrt.comp (compact_gradient_data g hz hz hzc).1
  have hn := eLpNorm_restrict_open g U hnc (by
    intro x hx
    rw [hgo' x hx, map_zero]
    exact Real.sqrt_zero)
  have hnfun : (fun x : U => Real.sqrt (g.inner (x : M)
      (gradFun g z x) (gradFun g z x))) =
      fun x : U => Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) f x) (gradFun (g.restrictOpen U) f x)) := by
    funext x
    rw [hp x]
  rw [hnfun] at hn
  refine ⟨hf2, hnU2, hz2, hnM2, hnorm, hn, hzsq, hfsq, hze, hfe, ?_, ?_⟩
  · have ht := integral_restrict_open g U (hz.continuous.pow 2) (by
      intro x hx
      change z x ^ 2 = 0
      exact (congrArg (fun r : ℝ => r ^ 2) (ho x hx)).trans
        (zero_pow (by decide : 2 ≠ 0)))
    simpa only [Pi.pow_apply, he] using ht
  · have ht := integral_restrict_open g U (compact_gradient_data g hz hz hzc).1 (by
      intro x hx
      rw [hgo' x hx, map_zero])
    exact ht.trans (integral_congr_ae (Filter.Eventually.of_forall hp))

/-- Scalar and gradient cross integrals are separately preserved by canonical zero extension. -/
theorem integral_zeroExtend_pairings (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f h : U → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hhc : HasCompactSupport h) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let gU := g.restrictOpen U
    let μ := riemannianVolumeMeasure I M g
    let μU := riemannianVolumeMeasure I U gU
    let zf : M → ℝ := (Subtype.val : U → M).extend f 0
    let zh : M → ℝ := (Subtype.val : U → M).extend h 0
    Integrable (fun x => zf x * zh x) μ ∧ Integrable (fun x => f x * h x) μU ∧
    Integrable (fun x => g.inner x (gradFun g zf x) (gradFun g zh x)) μ ∧
    Integrable (fun x => gU.inner x (gradFun gU f x) (gradFun gU h x)) μU ∧
    (∫ x, zf x * zh x ∂μ) = (∫ x, f x * h x ∂μU) ∧
    (∫ x, g.inner x (gradFun g zf x) (gradFun g zh x) ∂μ) =
      (∫ x, gU.inner x (gradFun gU f x) (gradFun gU h x) ∂μU) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g.restrictOpen U)
  let zf : M → ℝ := (Subtype.val : U → M).extend f 0
  let zh : M → ℝ := (Subtype.val : U → M).extend h 0
  obtain ⟨hzf, hzfc, _, hef, hof, hgf, hgf0⟩ := zeroExtend_compactTest g U f hf hfc
  obtain ⟨hzh, hzhc, _, heh, _, hgh, _⟩ := zeroExtend_compactTest g U h hh hhc
  obtain ⟨hpM, hcM⟩ := compact_gradient_data g hzf hzh hzfc
  obtain ⟨hpU, hcU⟩ := compact_gradient_data (g.restrictOpen U) hf hh hfc
  have hfp : HasCompactSupport (fun x => zf x * zh x) := hzfc.mul_right
  have hup : HasCompactSupport (fun x => f x * h x) := hfc.mul_right
  refine ⟨(hzf.continuous.mul hzh.continuous).integrable_of_hasCompactSupport hfp,
    (hf.continuous.mul hh.continuous).integrable_of_hasCompactSupport hup,
    hpM.integrable_of_hasCompactSupport hcM, hpU.integrable_of_hasCompactSupport hcU,
    ?_, ?_⟩
  · have ht := integral_restrict_open g U (hzf.continuous.mul hzh.continuous) (by
      intro x hx
      change zf x * zh x = 0
      exact (congrArg (fun r : ℝ => r * zh x) (hof x hx)).trans (zero_mul _))
    simpa only [Pi.mul_apply, hef, heh] using ht
  · have ht := integral_restrict_open g U hpM (by
      intro x hx
      have hz : gradFun g zf x = 0 := hgf0 x (by
        rintro ⟨y, _, rfl⟩
        exact hx y.property)
      rw [hz, map_zero]
      rfl)
    apply ht.trans
    apply integral_congr_ae
    filter_upwards with x
    have hfx := hgf x
    have hhx := hgh x
    rw [mfderiv_subtype_val_apply] at hfx hhx
    change g.inner (x : M) (gradFun g zf x) (gradFun g zh x) =
      g.inner (x : M) (gradFun (g.restrictOpen U) f x) (gradFun (g.restrictOpen U) h x)
    rw [hfx, hhx]

/-- The canonical compact scalar lifts preserve the native coefficient-one H¹ pairing. -/
theorem inner_scalarCore_zeroExtend (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f h : U → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hhc : HasCompactSupport h) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let zf : M → ℝ := (Subtype.val : U → M).extend f 0
    let zh : M → ℝ := (Subtype.val : U → M).extend h 0
    let hzf := zeroExtend_compactTest g U f hf hfc
    let hzh := zeroExtend_compactTest g U h hh hhc
    ⟪(⟨SmoothCcTensor.ofScalar g zf hzf.1 hzf.2.1⟩ : SmoothCcTensorH1 g 0 0),
      (⟨SmoothCcTensor.ofScalar g zh hzh.1 hzh.2.1⟩ : SmoothCcTensorH1 g 0 0)⟫_ℝ =
    ⟪(⟨SmoothCcTensor.ofScalar (g.restrictOpen U) f hf hfc⟩ :
        SmoothCcTensorH1 (g.restrictOpen U) 0 0),
      (⟨SmoothCcTensor.ofScalar (g.restrictOpen U) h hh hhc⟩ :
        SmoothCcTensorH1 (g.restrictOpen U) 0 0)⟫_ℝ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨_, _, _, _, hs, hg⟩ := integral_zeroExtend_pairings g U f h hf hfc hh hhc
  dsimp only
  simp only [SmoothCcTensorH1.inner_eq_scalar0_energy, SmoothCcTensor.scalar0_ofScalar]
  rw [hs, hg]

end DifferentialGeometry.Analysis.Sobolev
