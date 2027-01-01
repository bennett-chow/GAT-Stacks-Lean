/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalSNCSectionCapacity
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import RicciFlow.Analysis.Integration.L2.ScalarLift
import RicciFlow.Analysis.Sobolev.ScalarTensorEnergy
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Native scalar H¹ realization of geometric SNC cutoffs

The same localized profiles converge in the native rank-zero tensor completion.
The scalar projection identifies the resulting element with the ambient localization.
-/

noncomputable section

open Set Filter MeasureTheory Bundle Manifold
open scoped Bundle Manifold ContDiff Topology BigOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.ComplexDifferential.GeometricSNCCutoffH1

section ScalarCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def scalarCore (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0)

private theorem scalarCore_sub_norm_sq (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hfc : HasCompactSupport f)
    (hhc : HasCompactSupport h) :
    ‖scalarCore g f hf hfc - scalarCore g h hh hhc‖ ^ 2 =
      (∫ x, (f x - h x) ^ 2 ∂riemannianVolumeMeasure I M g) + 
      ∫ x, normGradSqFun g (fun y => f y - h y) x ∂riemannianVolumeMeasure I M g := by
  let Sf : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
  let Sh : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g h hh hhc⟩
  change ‖smoothToTensorH1Compl g 0 0 Sf - smoothToTensorH1Compl g 0 0 Sh‖ ^ 2 = _
  rw [← map_sub, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  have hs : TensorRSField.scalar0 (Sf - Sh).toCcTensor.toSection =
      fun x => f x - h x := by
    simp only [SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub,
      TensorRSField.scalar0_sub, Sf, Sh, SmoothCcTensor.scalar0_ofScalar]
    rfl
  rw [hs]
  simp only [pow_two, normGradSqFun]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem gradient_sub_energy_le (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    normGradSqFun g (fun y => f y - h y) x ≤
      2 * normGradSqFun g f x + 2 * normGradSqFun g h x := by
  unfold normGradSqFun
  have he : gradFun g (fun y => f y - h y) x = gradFun g f x - gradFun g h x := by
    change metricSharp g x (mfderiv I 𝓘(ℝ, ℝ) (f - h) x).toLinearMap =
      metricSharp g x (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap -
        metricSharp g x (mfderiv I 𝓘(ℝ, ℝ) h x).toLinearMap
    rw [mfderiv_sub (hf.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x)]
    exact map_sub (metricFlatMap g x).symm _ _
  rw [he]
  have hn := metric_inner_self_nonneg g x (gradFun g f x + gradFun g h x)
  simp only [map_add, add_apply, map_sub, sub_apply] at hn ⊢
  linarith

private theorem scalarCore_pair_bound (g : SmoothRiemannianMetric I M)
    (f h u : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h)
    (hfv : Integrable (fun x => (f x - u x) ^ 2) (riemannianVolumeMeasure I M g))
    (hhv : Integrable (fun x => (h x - u x) ^ 2) (riemannianVolumeMeasure I M g))
    (hfg : Integrable (normGradSqFun g (fun x => f x - u x))
      (riemannianVolumeMeasure I M g))
    (hhg : Integrable (normGradSqFun g (fun x => h x - u x))
      (riemannianVolumeMeasure I M g)) :
    ‖scalarCore g f hf hfc - scalarCore g h hh hhc‖ ^ 2 ≤
      2 * ((∫ x, (f x - u x) ^ 2 ∂riemannianVolumeMeasure I M g) + 
        ∫ x, normGradSqFun g (fun y => f y - u y) x ∂riemannianVolumeMeasure I M g) + 
      2 * ((∫ x, (h x - u x) ^ 2 ∂riemannianVolumeMeasure I M g) + 
        ∫ x, normGradSqFun g (fun y => h y - u y) x ∂riemannianVolumeMeasure I M g) := by
  rw [scalarCore_sub_norm_sq]
  have hv := integral_mono_of_nonneg (Eventually.of_forall (fun x => sq_nonneg (f x - h x)))
    ((hfv.const_mul 2).add (hhv.const_mul 2))
    (Eventually.of_forall (fun x => (show (f x - h x) ^ 2 ≤
      2 * (f x - u x) ^ 2 + 2 * (h x - u x) ^ 2 by
        nlinarith [sq_nonneg (f x + h x - 2 * u x)])))
  have he : (fun x => f x - h x) = fun x => (f x - u x) - (h x - u x) := by
    funext x; ring
  have hg := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => normGradSqFun_nonneg g (fun y => f y - h y) x))
    ((hfg.const_mul 2).add (hhg.const_mul 2))
    (Eventually.of_forall (fun x => (show normGradSqFun g (fun y => f y - h y) x ≤
      2 * normGradSqFun g (fun y => f y - u y) x + 
      2 * normGradSqFun g (fun y => h y - u y) x by
        rw [he]; exact gradient_sub_energy_le g (hf.sub hu) (hh.sub hu) x)))
  simp only [Pi.add_apply] at hv hg
  rw [integral_add (hfv.const_mul 2) (hhv.const_mul 2), integral_const_mul,
    integral_const_mul] at hv
  rw [integral_add (hfg.const_mul 2) (hhg.const_mul 2), integral_const_mul,
    integral_const_mul] at hg
  linarith

end ScalarCore

private theorem sequence_limit_of_squared_errors {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] (s : ℕ → X) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hpair : ∀ k l, ‖s k - s l‖ ^ 2 ≤ a k + a l) :
    ∃ u : X, CauchySeq s ∧ Tendsto s atTop (𝓝 u) ∧ ∀ k, ‖s k - u‖ ^ 2 ≤ a k := by
  have hc : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (ha.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity)))
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    have hb := hpair k l
    have hsq : ‖s k - s l‖ ^ 2 < ε ^ 2 := by linarith [hN k hk, hN l hl]
    nlinarith [norm_nonneg (s k - s l)]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, hc, hu, fun k => ?_⟩
  have hl : Tendsto (fun l => ‖s k - s l‖ ^ 2) atTop (𝓝 (‖s k - u‖ ^ 2)) :=
    ((tendsto_const_nhds.sub hu).norm.pow 2)
  have hr : Tendsto (fun l => a k + a l) atTop (𝓝 (a k)) := by simpa using tendsto_const_nhds.add ha
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (hpair k))


private theorem rate_tendsto (B : ℝ) :
    Tendsto (fun k : ℕ => B / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B

private theorem norm_tendsto_of_squared_bound {X : Type*} [NormedAddCommGroup X]
    (s : ℕ → X) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hs : ∀ k, ‖s k‖ ^ 2 ≤ a k) : Tendsto (fun k => ‖s k‖) atTop (𝓝 0) := by
  have hh := squeeze_zero (fun k => sq_nonneg ‖s k‖) hs ha
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, Function.comp_def] using ht

private theorem raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

section ScalarLimit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem scalar_core_realization (g : SmoothRiemannianMetric I M)
    (F : ℕ → M → ℝ) (u : M → ℝ)
    (hs : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F k))
    (hc : ∀ k, HasCompactSupport (F k)) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (P Q : ℝ)
    (herr : ∀ k,
      Integrable (fun x => (F k x - u x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      Integrable (normGradSqFun g (fun x => F k x - u x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, (F k x - u x) ^ 2 ∂riemannianVolumeMeasure I M g) ≤ P / ((k : ℝ) + 1) ∧
      (∫ x, normGradSqFun g (fun y => F k y - u y) x ∂riemannianVolumeMeasure I M g) ≤
        Q / ((k : ℝ) + 1)) :
    ∃ a : TensorH1Compl g 0 0, ∃ huL2 : MemLp u 2 (riemannianVolumeMeasure I M g),
      scalarH1ToL2 g a = huL2.toLp u ∧
      (∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = huL2.toLp u → b = a) ∧
      CauchySeq (fun k => scalarCore g (F k) (hs k) (hc k)) ∧
      Tendsto (fun k => scalarCore g (F k) (hs k) (hc k)) atTop (𝓝 a) ∧
      ∀ k, ‖scalarCore g (F k) (hs k) (hc k) - a‖ ^ 2 ≤ 2 * (P + Q) / ((k : ℝ) + 1) := by
  let s := fun k => scalarCore g (F k) (hs k) (hc k)
  have hpair (k l : ℕ) : ‖s k - s l‖ ^ 2 ≤
      2*(P + Q)/((k : ℝ) + 1) + 2*(P + Q)/((l : ℝ) + 1) := by
    have hh := scalarCore_pair_bound g (F k) (F l) u (hs k) (hs l) hu (hc k) (hc l)
      (herr k).1 (herr l).1 (herr k).2.1 (herr l).2.1
    have hp := (herr k).2.2
    have hq := (herr l).2.2
    dsimp only [s]
    calc
      _ ≤ _ := hh
      _ ≤ 2*(P/((k : ℝ) + 1) + Q/((k : ℝ) + 1)) + 
          2*(P/((l : ℝ) + 1) + Q/((l : ℝ) + 1)) := by linarith [hp.1, hp.2, hq.1, hq.2]
      _ = _ := by ring
  obtain ⟨a, hca, hta, hra⟩ := sequence_limit_of_squared_errors s
    (fun k => 2*(P + Q)/((k : ℝ) + 1)) (rate_tendsto _) hpair
  have hF (k : ℕ) : MemLp (F k) 2 (riemannianVolumeMeasure I M g) := by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g (F k) (hs k) (hc k)) 2
  have he (k : ℕ) : MemLp (fun x => F k x - u x) 2 (riemannianVolumeMeasure I M g) :=
    (memLp_two_iff_integrable_sq ((hs k).sub hu).continuous.aestronglyMeasurable).2 (herr k).1
  have hum : MemLp u 2 (riemannianVolumeMeasure I M g) := by
    have heq : (F 0 - fun x => F 0 x - u x) = u := by funext x; simp
    exact heq ▸ (hF 0).sub (he 0)
  have hLp : Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 (hum.toLp u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply norm_tendsto_of_squared_bound _ (fun k => P/((k : ℝ) + 1)) (rate_tendsto P)
    intro k
    rw [← (hF k).toLp_sub hum, raw_norm_sq]
    exact (herr k).2.2.1
  have hproj (k : ℕ) : scalarH1ToL2 g (s k) = (hF k).toLp (F k) := by
    dsimp only [s, scalarCore]
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun x =>
      congrFun (SmoothCcTensor.scalar0_ofScalar g (F k) (hs k) (hc k)) x)
  have ha : scalarH1ToL2 g a = hum.toLp u :=
    tendsto_nhds_unique ((scalarH1ToL2 g).continuous.tendsto a |>.comp hta)
      (hLp.congr' (Eventually.of_forall (fun k => (hproj k).symm)))
  exact ⟨a, hum, ha, fun b hb => scalarH1ToL2_injective g (hb.trans ha.symm), hca, hta, hra⟩
end ScalarLimit

private theorem cast_integrable {X : Type*} {m b : MeasurableSpace X}
    (hb : m = b) (μ : @Measure X b) (f : X → ℝ) :
    (letI : MeasurableSpace X := m
     Integrable f (Eq.mp (congrArg (fun z => @Measure X z) hb.symm) μ)) ↔
    (letI : MeasurableSpace X := b; Integrable f μ) := by
  subst b
  rfl

private theorem cast_integral {X : Type*} {m b : MeasurableSpace X}
    (hb : m = b) (μ : @Measure X b) (f : X → ℝ) :
    (letI : MeasurableSpace X := m
     ∫ x, f x ∂(Eq.mp (congrArg (fun z => @Measure X z) hb.symm) μ)) =
    (letI : MeasurableSpace X := b; ∫ x, f x ∂μ) := by
  subst b
  rfl

universe u v w
section Native
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

/-- Realization of the SAME geometric localized profiles, not an arbitrary supplied sequence.
The regular-domain topology and native scalar completion are the original ones. -/
def RealizationContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w}
    (d : SNCData σ α) : Prop :=
  let U := sectionDomain h σ
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace U := inferInstance
  ∀ (χ : M → ℝ), ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ →
    HasCompactSupport χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    (∀ x ∈ tsupport χ, ∃ i : α, x ∈ d.q i '' Metric.ball 0 (d.r i / 2)) →
    let F : ℕ → U → ℝ := localizedProfile h σ χ
    ∃ (hs : ∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (F k))
      (hc : ∀ k, HasCompactSupport (F k)),
      (∀ k, tsupport (F k) ⊆ {x : U | x.val ∈ tsupport χ}) ∧
      (∀ k x, 0 ≤ F k x ∧ F k x ≤ χ x.val) ∧
      (∀ K : Set U, IsCompact K → ∀ᶠ k in atTop, ∀ x ∈ K, F k x = χ x.val) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (τ : Type) (v : τ → α → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
          (∀ t i, ContDiffOn ℝ ∞ (v t i) (d.Ω i)) →
          (∀ t i, IsPSHOn (v t i) (d.Ω i)) →
          (∀ t i x, x ∈ Metric.closedBall 0 (d.R i) → |v t i x| ≤ A) →
        ∀ g : τ → SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) U,
          (∀ t i, Hermitian (regularMetric h d (g t) i)) →
          (∀ t i x, x ∈ (coordinateDomain d i : Set (Model (n + 2))) →
            fundamentalForm (regularMetric h d (g t) i) x = ddC (v t i) x) →
          let core := fun (t : τ) (k : ℕ) => smoothToTensorH1Compl (g t) 0 0
            (⟨SmoothCcTensor.ofScalar (g t) (F k) (hs k) (hc k)⟩ :
              SmoothCcTensorH1 (g t) 0 0)
          (∀ t, LocalizedBounds h σ χ (g t) C A) ∧
          ∃ u : ∀ t : τ, TensorH1Compl (g t) 0 0,
            (∀ t : τ,
              ∃ hχL2 : MemLp (fun x : U => χ x.val) 2
                (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g t)),
                scalarH1ToL2 (g t) (u t) = hχL2.toLp (fun x : U => χ x.val) ∧
                (∀ a : TensorH1Compl (g t) 0 0,
                  scalarH1ToL2 (g t) a = hχL2.toLp (fun x : U => χ x.val) → a = u t) ∧
                CauchySeq (core t) ∧ Tendsto (core t) atTop (𝓝 (u t)) ∧
                (∀ k, ‖core t k - u t‖ ^ 2 ≤
                  2 * C * (A ^ (n + 2) + A ^ (n + 1)) / ((k : ℝ) + 1))) ∧
            (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t : τ,
              ‖core t k - u t‖ < ε)

/-- The zero section is treated on its actual empty regular locus, without a fictitious
nonempty SNC cover or an assumption that the ambient localization vanishes. -/
def ZeroSectionRealization (h : LineMetric (E := Model (n + 2)) (V := V)) : Prop :=
  let σ : HolSection (E := Model (n + 2)) (V := V) := 0
  let U := sectionDomain h σ
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace U := inferInstance
  IsEmpty U ∧ ∀ χ : M → ℝ,
    let F : ℕ → U → ℝ := localizedProfile h σ χ
    ∃ (hs : ∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (F k))
      (hc : ∀ k, HasCompactSupport (F k)),
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) U,
        (∀ k, smoothToTensorH1Compl g 0 0
          (⟨SmoothCcTensor.ofScalar g (F k) (hs k) (hc k)⟩ : SmoothCcTensorH1 g 0 0) = 0) ∧
        scalarH1ToL2 g (0 : TensorH1Compl g 0 0) = 0 ∧
        (∀ a : TensorH1Compl g 0 0, a = 0)
end Native

/-- Complete original context is inside the proposition, including all seven geometric
context classes restored for #734/#740. No target lift, compact-core support, H1 bound,
Cauchy property or convergence is a premise. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
    (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
    (h : LineMetric (E := Model (n + 2)) (V := V)), IsHermitian h →
      ZeroSectionRealization h ∧
      ∀ (σ : HolSection (E := Model (n + 2)) (V := V))
        (α : Type w) [Fintype α] (d : SNCData σ α), RealizationContract h σ d

/-- One original geometric producer; no generic completion theorem is substituted for it. -/
def FullContract : Prop := NativeContract.{u, v, w}

section Geometry
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The same localized geometric cutoffs converge to their unique native scalar H¹ realization. -/
theorem realization (h : LineMetric (E := Model (n + 2)) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w} [Finite α]
    (d : SNCData σ α) : RealizationContract h σ d := by
  classical
  let U := sectionDomain h σ
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  intro χ hχ hcχ hbχ hcover
  let F : ℕ → U → ℝ := localizedProfile h σ χ
  have hf := localizedProfile_geometry h σ χ hχ hcχ hbχ
  let hs := fun k => (hf k).1
  let hc := fun k => (hf k).2.1
  refine ⟨hs, hc, (fun k => (hf k).2.2.1), (fun k => (hf k).2.2.2),
    localizedProfile_eventually_eq h σ χ, ?_⟩
  obtain ⟨C, hC, hbound⟩ := global_localized_bounds h hh σ d χ hχ hbχ hcover
  refine ⟨C, hC, ?_⟩
  intro τ v A hA hv hp hb g hg he
  have H := hbound τ v A hA hv hp hb g hg he
  refine ⟨H, ?_⟩
  have hχU : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (fun x : U => χ x.val) :=
    hχ.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 2))))
  have hnative (t : τ) (k : ℕ) := H t k
  have hμ : (inferInstance : MeasurableSpace U) = borel U := BorelSpace.measurable_eq
  unfold volumeOn at hnative
  simp only [cast_integrable hμ] at hnative
  have hint (t : τ) (f : U → ℝ) := cast_integral hμ
    (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g t)) f
  have hnative' (t : τ) (k : ℕ) := by
    have hval := (hnative t k).2.2.1
    have hgrad := (hnative t k).2.2.2
    have hi := hint t (fun x => localizedError h σ χ k x ^ 2)
    have hgint := hint t (normGradSqFun (g t) (localizedError h σ χ k))
    rw [hi] at hval
    rw [hgint] at hgrad
    exact And.intro (hnative t k).1 (And.intro (hnative t k).2.1 (And.intro hval hgrad))
  have hlim (t : τ) := scalar_core_realization (g t) F (fun x : U => χ x.val) hs hc hχU
    (C*A ^ (n + 2)) (C*A ^ (n + 1)) (hnative' t)
  choose u hu using hlim
  refine ⟨u, ?_, ?_⟩
  · intro t
    obtain ⟨hm, heq, huniq, hca, ht, hr⟩ := hu t
    refine ⟨hm, heq, huniq, hca, ht, fun k => ?_⟩
    have hrate : 2 * (C*A ^ (n + 2) + C*A ^ (n + 1)) / ((k : ℝ) + 1) =
        2*C*(A ^ (n + 2) + A ^ (n + 1))/((k : ℝ) + 1) := by ring
    simpa only [scalarCore, F, hrate] using hr k
  · intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((rate_tendsto (2*C*(A ^ (n + 2) + A ^ (n + 1)))).eventually
        (gt_mem_nhds (show 0 < ε ^ 2 by positivity)))
    refine ⟨K, fun k hk t => ?_⟩
    obtain ⟨_, _, _, _, _, hr⟩ := hu t
    have hh := hr k
    have hsmall := hK k hk
    have heq : 2 * (C * A ^ (n + 2) + C * A ^ (n + 1)) / ((k : ℝ) + 1) =
        2*C*(A ^ (n + 2) + A ^ (n + 1))/((k : ℝ) + 1) := by ring
    rw [heq] at hh
    change ‖scalarCore (g t) (F k) (hs k) (hc k) - u t‖ < ε
    nlinarith [norm_nonneg (scalarCore (g t) (F k) (hs k) (hc k) - u t)]
omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The zero section has an empty regular domain and the native completion there is zero. -/
theorem zero_realization (h : LineMetric (E := Model (n + 2)) (V := V)) :
    ZeroSectionRealization h := by
  let σ : HolSection (E := Model (n + 2)) (V := V) := 0
  let U := sectionDomain h σ
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  have hU : IsEmpty U := ⟨fun x => x.property rfl⟩
  let := hU
  refine ⟨hU, fun χ => ?_⟩
  let F : ℕ → U → ℝ := localizedProfile h σ χ
  have hz (k : ℕ) : F k = 0 := by funext x; exact isEmptyElim x
  have hs (k : ℕ) : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (F k) := by
    rw [hz]; exact contMDiff_const
  have hc (k : ℕ) : HasCompactSupport (F k) := by rw [hz]; exact HasCompactSupport.zero
  refine ⟨hs, hc, fun g => ?_⟩
  have ha (a : TensorH1Compl g 0 0) : a = 0 := by
    apply scalarH1ToL2_injective g
    rw [map_zero]
    apply Lp.ext
    filter_upwards with x
    exact isEmptyElim x
  exact ⟨fun k => ha _, map_zero _, ha⟩
end Geometry

/-- The entire original geometric family, including the empty regular locus. -/
theorem full_contract : FullContract.{u, v, w} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ h hh
  exact ⟨zero_realization h, fun σ α _ d => realization h hh σ d⟩


end DifferentialGeometry.ComplexDifferential.GeometricSNCCutoffH1
