/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeTimeTests
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Native relative projected variational time tests

One supported countable family supplies the same literal finite tests for every
positive rate, scalar L² forcing path and native relative test path. The named
relative variational solution has actual projected temporal derivatives. Physical
mass, gradient and forcing pairings converge uniformly on compact time sets;
the doubly projected residual tends to zero. Explicit temporal integrability
precedes oriented FTC and integral limits, including absolute residual integrals.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private lemma uniform_compacts_pair
    {V W : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]
    {x : ℕ → ℝ → V} {y : ℕ → ℝ → W} {f : ℝ → V} {h : ℝ → W}
    (hx : ∀ T : Set ℝ, IsCompact T → TendstoUniformlyOn x f atTop T)
    (hy : ∀ T : Set ℝ, IsCompact T → TendstoUniformlyOn y h atTop T) :
    ∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn (fun n t => (x n t, y n t)) (fun t => (f t, h t)) atTop T := by
  intro T hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hx T hT)) ε hε,
    (Metric.tendstoUniformlyOn_iff.mp (hy T hT)) ε hε] with n hn hn' t ht
  simpa only [Prod.dist_eq] using max_lt (hn t ht) (hn' t ht)

private lemma uniform_compacts_continuous
    {V W : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]
    {x : ℕ → ℝ → V} {f : ℝ → V}
    (hx : ∀ n, Continuous (x n)) (hf : Continuous f)
    (hlim : ∀ T : Set ℝ, IsCompact T → TendstoUniformlyOn x f atTop T)
    (φ : V → W) (hφ : Continuous φ) :
    ∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn (fun n t => φ (x n t)) (fun t => φ (f t)) atTop T := by
  let X : ℕ → C(ℝ, V) := fun n => ⟨x n, hx n⟩
  let F : C(ℝ, V) := ⟨f, hf⟩
  let Φ : C(V, W) := ⟨φ, hφ⟩
  have hX : Tendsto X atTop (𝓝 F) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hlim
  have h := (ContinuousMap.continuous_postcomp Φ).tendsto F |>.comp hX
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h

private lemma uniform_compacts_continuous₂
    {V W Z : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W] [PseudoMetricSpace Z]
    {x : ℕ → ℝ → V} {y : ℕ → ℝ → W} {f : ℝ → V} {h : ℝ → W}
    (hx : ∀ n, Continuous (x n)) (hy : ∀ n, Continuous (y n))
    (hf : Continuous f) (hh : Continuous h)
    (hxl : ∀ T : Set ℝ, IsCompact T → TendstoUniformlyOn x f atTop T)
    (hyl : ∀ T : Set ℝ, IsCompact T → TendstoUniformlyOn y h atTop T)
    (φ : V × W → Z) (hφ : Continuous φ) :
    ∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn (fun n t => φ (x n t, y n t)) (fun t => φ (f t, h t)) atTop T :=
  uniform_compacts_continuous (fun n => (hx n).prodMk (hy n)) (hf.prodMk hh)
    (uniform_compacts_pair hxl hyl) φ hφ

private lemma forcing_pairing
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℝ 2 μ) (v : X → ℝ) (hv : MemLp v 2 μ) :
    Integrable (fun x => f x * v x) μ ∧
      (∫ x, f x * v x ∂μ) = ⟪f, hv.toLp v⟫_ℝ := by
  have hae : (fun x => f x * (hv.toLp v) x) =ᵐ[μ] (fun x => f x * v x) := by
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  have hi : Integrable (fun x => f x * (hv.toLp v) x) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f (hv.toLp v)
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae hae.symm

private lemma scalar_pairing
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f v : X → ℝ) (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => f x * v x) μ ∧
      (∫ x, f x * v x ∂μ) = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  have h := forcing_pairing μ (hf.toLp f) v hv
  have hae : (fun x => (hf.toLp f) x * v x) =ᵐ[μ] (fun x => f x * v x) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  exact ⟨h.1.congr hae, (integral_congr_ae hae).symm.trans h.2⟩

private lemma linear_path_regular
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] W) (F : ℝ → V) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun t => A (F t)) ∧ Continuous (fun t => A (deriv F t)) ∧
      ∀ t, HasDerivAt (fun s => A (F s)) (A (deriv F t)) t ∧
        deriv (fun s => A (F s)) t = A (deriv F t) := by
  have hd t : HasDerivAt (fun s => A (F s)) (A (deriv F t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t ((hF.differentiable (by norm_num)) t).hasDerivAt
  exact ⟨A.contDiff.comp hF, A.continuous.comp hF.continuous_deriv_one,
    fun t => ⟨hd t, (hd t).deriv⟩⟩

private lemma compact_uniform_zero_integral {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n, IntegrableOn (f n) (Icc a b) (volume : Measure ℝ))
    (hlim : TendstoUniformlyOn f (fun _ => (0 : ℝ)) atTop (Icc a b)) :
    Tendsto (fun n => ∫ t in Icc a b, f n t ∂(volume : Measure ℝ)) atTop (𝓝 0) := by
  have hb : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(volume.restrict (Icc a b)), ‖f n t‖ ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using hn t ht)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_norm_le_const (f := fun _ : ℝ => (0 : ℝ))
      (Eventually.of_forall fun n => (hf n).aestronglyMeasurable) hb
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact hlim.tendsto_at ht)

private def intervalProperties (r : ℝ) (mass massd energy force : ℝ → ℝ)
    (massn massdn energyn forcen residual : ℕ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ,
    IntervalIntegrable mass volume a b ∧
    IntervalIntegrable massd volume a b ∧
    IntervalIntegrable energy volume a b ∧
    IntervalIntegrable force volume a b ∧
    (∀ n,
      IntervalIntegrable (massn n) volume a b ∧
      IntervalIntegrable (massdn n) volume a b ∧
      IntervalIntegrable (energyn n) volume a b ∧
      IntervalIntegrable (forcen n) volume a b ∧
      IntervalIntegrable (residual n) volume a b ∧
      IntegrableOn (fun t => |residual n t|) (Icc a b) (volume : Measure ℝ)) ∧
    (∀ n, (∫ t in a..b, massdn n t) = massn n b - massn n a) ∧
    ((∫ t in a..b, massd t) = mass b - mass a) ∧
    Tendsto (fun n => ∫ t in a..b, massn n t) atTop (𝓝 (∫ t in a..b, mass t)) ∧
    Tendsto (fun n => ∫ t in a..b, massdn n t) atTop (𝓝 (∫ t in a..b, massd t)) ∧
    Tendsto (fun n => ∫ t in a..b, energyn n t) atTop (𝓝 (∫ t in a..b, energy t)) ∧
    Tendsto (fun n => ∫ t in a..b, forcen n t) atTop (𝓝 (∫ t in a..b, force t)) ∧
    Tendsto (fun n => ∫ t in a..b, residual n t) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in Icc a b, |residual n t| ∂(volume : Measure ℝ))
      atTop (𝓝 0) ∧
    ((∫ t in a..b, energy t) + r * (∫ t in a..b, mass t) =
      ∫ t in a..b, force t) ∧
    (S ⊆ Ioo a b →
      mass a = 0 ∧ mass b = 0 ∧ (∫ t in a..b, massd t) = 0 ∧
      ∀ n, massn n a = 0 ∧ massn n b = 0 ∧
        (∫ t in a..b, massdn n t) = 0)

private lemma variational_interval_properties (r : ℝ) (mass massd energy force : ℝ → ℝ)
    (massn massdn energyn forcen residual : ℕ → ℝ → ℝ) (S : Set ℝ)
    (hm : Continuous mass) (hmd : Continuous massd) (he : Continuous energy) (hf : Continuous force)
    (hn : ∀ n, Continuous (massn n) ∧ Continuous (massdn n) ∧
      Continuous (energyn n) ∧ Continuous (forcen n) ∧ Continuous (residual n))
    (hd : ∀ t, HasDerivAt mass (massd t) t)
    (hdn : ∀ n t, HasDerivAt (massn n) (massdn n t) t)
    (hlim : ∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn massn mass atTop T ∧
      TendstoUniformlyOn massdn massd atTop T ∧
      TendstoUniformlyOn energyn energy atTop T ∧
      TendstoUniformlyOn forcen force atTop T ∧
      TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T)
    (hweak : ∀ t, energy t + r * mass t = force t)
    (hends : ∀ a b : ℝ, S ⊆ Ioo a b →
      mass a = 0 ∧ mass b = 0 ∧ ∀ n, massn n a = 0 ∧ massn n b = 0) :
    intervalProperties r mass massd energy force massn massdn energyn forcen residual S := by
  intro a b
  have hmi : IntervalIntegrable mass volume a b := hm.intervalIntegrable a b
  have hmdi : IntervalIntegrable massd volume a b := hmd.intervalIntegrable a b
  have hei : IntervalIntegrable energy volume a b := he.intervalIntegrable a b
  have hfi : IntervalIntegrable force volume a b := hf.intervalIntegrable a b
  have hni n : IntervalIntegrable (massn n) volume a b ∧
      IntervalIntegrable (massdn n) volume a b ∧ IntervalIntegrable (energyn n) volume a b ∧
      IntervalIntegrable (forcen n) volume a b ∧ IntervalIntegrable (residual n) volume a b ∧
      IntegrableOn (fun t => |residual n t|) (Icc a b) (volume : Measure ℝ) :=
    ⟨(hn n).1.intervalIntegrable a b, (hn n).2.1.intervalIntegrable a b,
      (hn n).2.2.1.intervalIntegrable a b, (hn n).2.2.2.1.intervalIntegrable a b,
      (hn n).2.2.2.2.intervalIntegrable a b, (hn n).2.2.2.2.abs.integrableOn_Icc⟩
  have hFTC : (∫ t in a..b, massd t) = mass b - mass a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hmdi
  have hFTCn n : (∫ t in a..b, massdn n t) = massn n b - massn n a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdn n t) (hni n).2.1
  have hl := hlim (uIcc a b) isCompact_uIcc
  have hLm := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).1.continuousOn) hl.1
  have hLmd := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.1.continuousOn) hl.2.1
  have hLe := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.2.1.continuousOn) hl.2.2.1
  have hLf := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.2.2.1.continuousOn) hl.2.2.2.1
  have hLr : Tendsto (fun n => ∫ t in a..b, residual n t) atTop (𝓝 0) := by
    simpa only [intervalIntegral.integral_zero] using
      TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (μ := (volume : Measure ℝ))
        (Eventually.of_forall fun n => (hn n).2.2.2.2.continuousOn) hl.2.2.2.2
  have hAbs : TendstoUniformlyOn (fun n t => |residual n t|) (fun _ => (0 : ℝ))
      atTop (Icc a b) := by
    simpa only [abs_zero] using
      uniform_compacts_continuous (fun n => (hn n).2.2.2.2) continuous_const
        (fun T hT => (hlim T hT).2.2.2.2) abs continuous_abs (Icc a b) isCompact_Icc
  refine ⟨hmi, hmdi, hei, hfi, hni, hFTCn, hFTC, hLm, hLmd, hLe, hLf, hLr,
    compact_uniform_zero_integral (fun n => (hni n).2.2.2.2.2) hAbs, ?_, ?_⟩
  · calc
      (∫ t in a..b, energy t) + r * (∫ t in a..b, mass t) =
          ∫ t in a..b, energy t + r * mass t := by
        rw [intervalIntegral.integral_add hei (hmi.const_mul r),
          intervalIntegral.integral_const_mul]
      _ = ∫ t in a..b, force t := intervalIntegral.integral_congr (fun t _ => hweak t)
  · intro hs
    obtain ⟨ha, hb, hns⟩ := hends a b hs
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [hFTC, ha, hb, sub_self]
    · intro n
      obtain ⟨hna, hnb⟩ := hns n
      exact ⟨hna, hnb, by rw [hFTCn n, hna, hnb, sub_self]⟩


private def variationalProperties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  ∀ (r : ℝ) (hr : 0 < r) (F : ℝ → Lp ℝ 2 μ), ContDiff ℝ 1 F →
  ∀ u : ℝ → Q, ContDiff ℝ 1 u →
    let A := scalarRelativeVariationalSolution g D r hr
    let Y : ℝ → Q := fun t => A (F t)
    let Yd : ℝ → Q := fun t => A (deriv F t)
    let p : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (Y t)
    let pd : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (Yd t)
    let q : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (u t)
    let qd : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (deriv u t)
    let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
    let wp : ℕ → ℝ → M → ℝ := fun n t => J n (pd n t)
    let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
    let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
    let mass : ℝ → ℝ := fun t => ⟪j (Y t), j (u t)⟫_ℝ
    let massd : ℝ → ℝ := fun t =>
      ⟪j (Yd t), j (u t)⟫_ℝ + ⟪j (Y t), j (deriv u t)⟫_ℝ
    let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (u t)
    let force : ℝ → ℝ := fun t => ⟪F t, j (u t)⟫_ℝ
    let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, w n t x * z n t x ∂μ
    let massdn : ℕ → ℝ → ℝ := fun n t =>
      (∫ x, wp n t x * z n t x ∂μ) + ∫ x, w n t x * zp n t x ∂μ
    let energyn : ℕ → ℝ → ℝ := fun n t =>
      ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
    let forcen : ℕ → ℝ → ℝ := fun n t => ∫ x, (F t) x * z n t x ∂μ
    let residual : ℕ → ℝ → ℝ := fun n t =>
      energyn n t + r * massn n t - forcen n t
    ContDiff ℝ 1 Y ∧ Continuous Yd ∧
    (∀ t, HasDerivAt Y (Yd t) t ∧ deriv Y t = Yd t) ∧
    (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
      wp n t = scalarRelativeTimeStageDerivative g D v hv J n Y t ∧
      z n t = scalarRelativeTimeStage g D v hv J n u t ∧
      zp n t = scalarRelativeTimeStageDerivative g D v hv J n u t) ∧
    (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
      ContDiff ℝ 1 (fun t => z n t x)) ∧
    (∀ n x t, HasDerivAt (fun s => w n s x) (wp n t x) t ∧
      HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
    (∀ n x, Continuous (fun t => wp n t x) ∧
      Continuous (fun t => zp n t x)) ∧
    (∀ n t,
      Integrable (fun x => w n t x * z n t x) μ ∧
      Integrable (fun x => wp n t x * z n t x) μ ∧
      Integrable (fun x => w n t x * zp n t x) μ ∧
      Integrable (fun x =>
        g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ ∧
      Integrable (fun x => (F t) x * z n t x) μ) ∧
    (∀ n t,
      massn n t = ⟪j (p n t : Q), j (q n t : Q)⟫_ℝ ∧
      massdn n t =
        ⟪j (pd n t : Q), j (q n t : Q)⟫_ℝ +
          ⟪j (p n t : Q), j (qd n t : Q)⟫_ℝ ∧
      energyn n t = scalarMinimalEnergy g
        ((p n t : Q) : TensorH1Compl g 0 0)
        ((q n t : Q) : TensorH1Compl g 0 0) ∧
      forcen n t = ⟪F t, (hmem n (q n t)).toLp (z n t)⟫_ℝ) ∧
    (∀ n t, scalarMinimalEnergy g (Y t) (q n t : Q) +
      r * ⟪j (Y t), j (q n t : Q)⟫_ℝ = forcen n t) ∧
    (∀ t, energy t + r * mass t = force t) ∧
    ContDiff ℝ 1 mass ∧ Continuous massd ∧
    Continuous energy ∧ Continuous force ∧
    (∀ t, HasDerivAt mass (massd t) t) ∧
    (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
      Continuous (energyn n) ∧ Continuous (forcen n) ∧ Continuous (residual n)) ∧
    (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
    (∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn massn mass atTop T ∧
      TendstoUniformlyOn massdn massd atTop T ∧
      TendstoUniformlyOn energyn energy atTop T ∧
      TendstoUniformlyOn forcen force atTop T ∧
      TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
    (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport u ∧
      tsupport (fun t => zp n t x) ⊆ tsupport u) ∧
    ∀ a b : ℝ,
      IntervalIntegrable mass volume a b ∧
      IntervalIntegrable massd volume a b ∧
      IntervalIntegrable energy volume a b ∧
      IntervalIntegrable force volume a b ∧
      (∀ n,
        IntervalIntegrable (massn n) volume a b ∧
        IntervalIntegrable (massdn n) volume a b ∧
        IntervalIntegrable (energyn n) volume a b ∧
        IntervalIntegrable (forcen n) volume a b ∧
        IntervalIntegrable (residual n) volume a b ∧
        IntegrableOn (fun t => |residual n t|) (Icc a b) (volume : Measure ℝ)) ∧
      (∀ n, (∫ t in a..b, massdn n t) = massn n b - massn n a) ∧
      ((∫ t in a..b, massd t) = mass b - mass a) ∧
      Tendsto (fun n => ∫ t in a..b, massn n t) atTop (𝓝 (∫ t in a..b, mass t)) ∧
      Tendsto (fun n => ∫ t in a..b, massdn n t) atTop (𝓝 (∫ t in a..b, massd t)) ∧
      Tendsto (fun n => ∫ t in a..b, energyn n t) atTop (𝓝 (∫ t in a..b, energy t)) ∧
      Tendsto (fun n => ∫ t in a..b, forcen n t) atTop (𝓝 (∫ t in a..b, force t)) ∧
      Tendsto (fun n => ∫ t in a..b, residual n t) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, |residual n t| ∂(volume : Measure ℝ))
        atTop (𝓝 0) ∧
      ((∫ t in a..b, energy t) + r * (∫ t in a..b, mass t) =
        ∫ t in a..b, force t) ∧
      (tsupport u ⊆ Ioo a b →
        mass a = 0 ∧ mass b = 0 ∧ (∫ t in a..b, massd t) = 0 ∧
        ∀ n, massn n a = 0 ∧ massn n b = 0 ∧
          (∫ t in a..b, massdn n t) = 0)

private lemma variational_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hgrad : ∀ n (b c : scalarRelativeCountableSpan g D v hv n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g))
    (henergy : ∀ n (b c : scalarRelativeCountableSpan g D v hv n),
      scalarMinimalEnergy g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0)
        ((c : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g)
    (hproj : ∀ (b : ℝ → scalarRelativeFormDomain g D), ContDiff ℝ 1 b →
      ∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn (fun n t => (scalarRelativeCountableProjection g D v hv n (b t) :
          scalarRelativeFormDomain g D)) b atTop T ∧
        TendstoUniformlyOn (fun n t => (scalarRelativeCountableProjection g D v hv n (deriv b t) :
          scalarRelativeFormDomain g D)) (deriv b) atTop T) :
    variationalProperties g D v hv J hmem := by
  intro r hr F hF u hu
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let A := scalarRelativeVariationalSolution g D r hr
  let Y : ℝ → Q := fun t => A (F t)
  let Yd : ℝ → Q := fun t => A (deriv F t)
  let proj := scalarRelativeCountableProjection g D v hv
  let p : ∀ n, ℝ → P n := fun n t => proj n (Y t)
  let pd : ∀ n, ℝ → P n := fun n t => proj n (Yd t)
  let q : ∀ n, ℝ → P n := fun n t => proj n (u t)
  let qd : ∀ n, ℝ → P n := fun n t => proj n (deriv u t)
  let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
  let wp : ℕ → ℝ → M → ℝ := fun n t => J n (pd n t)
  let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
  let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
  let mass : ℝ → ℝ := fun t => ⟪j (Y t), j (u t)⟫_ℝ
  let massd : ℝ → ℝ := fun t =>
    ⟪j (Yd t), j (u t)⟫_ℝ + ⟪j (Y t), j (deriv u t)⟫_ℝ
  let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (u t)
  let force : ℝ → ℝ := fun t => ⟪F t, j (u t)⟫_ℝ
  let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, w n t x * z n t x ∂μ
  let massdn : ℕ → ℝ → ℝ := fun n t =>
    (∫ x, wp n t x * z n t x ∂μ) + ∫ x, w n t x * zp n t x ∂μ
  let energyn : ℕ → ℝ → ℝ := fun n t =>
    ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
  let forcen : ℕ → ℝ → ℝ := fun n t => ∫ x, (F t) x * z n t x ∂μ
  let residual : ℕ → ℝ → ℝ := fun n t =>
    energyn n t + r * massn n t - forcen n t
  let projQ : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
  let ev : ℕ → M → Q →L[ℝ] ℝ := fun n x =>
    (scalarRelativeTimeEval g D v hv n (J n) x).comp (proj n)
  have hY := linear_path_regular A F hF
  have hYderiv : deriv Y = Yd := funext (fun t => (hY.2.2 t).2)
  have hp n := linear_path_regular ((projQ n).comp A) F hF
  have hq n := linear_path_regular (projQ n) u hu
  have hw n x := linear_path_regular ((ev n x).comp A) F hF
  have hz n x := linear_path_regular (ev n x) u hu
  have hYj := linear_path_regular (j.comp A) F hF
  have huj := linear_path_regular j u hu
  have hpj n := linear_path_regular ((j.comp (projQ n)).comp A) F hF
  have hqj n := linear_path_regular (j.comp (projQ n)) u hu
  have hm (n : ℕ) (b c : P n) :
      (∫ x, J n b x * J n c x ∂μ) = ⟪j (b : Q), j (c : Q)⟫_ℝ := by
    calc
      (∫ x, J n b x * J n c x ∂μ) =
          ⟪(hmem n b).toLp (J n b), (hmem n c).toLp (J n c)⟫_ℝ :=
        (scalar_pairing μ (J n b) (J n c) (hmem n b) (hmem n c)).2
      _ = ⟪j (b : Q), j (c : Q)⟫_ℝ := by
        rw [← hclass, ← hclass]
        rfl
  have hmn n t : massn n t = ⟪j (p n t : Q), j (q n t : Q)⟫_ℝ :=
    hm n (p n t) (q n t)
  have hmdn n t : massdn n t =
      ⟪j (pd n t : Q), j (q n t : Q)⟫_ℝ +
        ⟪j (p n t : Q), j (qd n t : Q)⟫_ℝ :=
    congrArg₂ (· + ·) (hm n (pd n t) (q n t)) (hm n (p n t) (qd n t))
  have hen n t : energyn n t = scalarMinimalEnergy g
      ((p n t : Q) : TensorH1Compl g 0 0) ((q n t : Q) : TensorH1Compl g 0 0) :=
    (henergy n (p n t) (q n t)).symm
  have hfn n t : forcen n t = ⟪F t, (hmem n (q n t)).toLp (z n t)⟫_ℝ :=
    (forcing_pairing μ (F t) (z n t) (hmem n (q n t))).2
  have hfnnative n t : forcen n t = ⟪F t, j (q n t : Q)⟫_ℝ := by
    calc
      forcen n t = ⟪F t, (hmem n (q n t)).toLp (J n (q n t))⟫_ℝ := hfn n t
      _ = ⟪F t, j (q n t : Q)⟫_ℝ := by
        rw [← hclass]
        rfl
  have hmne n : massn n = (fun t => ⟪j (p n t : Q), j (q n t : Q)⟫_ℝ) := funext (hmn n)
  have hmdne n : massdn n = (fun t =>
      ⟪j (pd n t : Q), j (q n t : Q)⟫_ℝ +
        ⟪j (p n t : Q), j (qd n t : Q)⟫_ℝ) := funext (hmdn n)
  have hene n : energyn n = (fun t => scalarMinimalEnergy g
      ((p n t : Q) : TensorH1Compl g 0 0) ((q n t : Q) : TensorH1Compl g 0 0)) :=
    funext (hen n)
  have hfne n : forcen n = (fun t => ⟪F t, j (q n t : Q)⟫_ℝ) := funext (hfnnative n)
  have hweak t : energy t + r * mass t = force t :=
    scalarRelativeVariationalSolution_spec g D r hr (F t) (u t)
  have hweakn n t : scalarMinimalEnergy g (Y t) (q n t : Q) +
      r * ⟪j (Y t), j (q n t : Q)⟫_ℝ = forcen n t :=
    (scalarRelativeVariationalSolution_spec g D r hr (F t) (q n t : Q)).trans
      (hfnnative n t).symm
  have hmass : ContDiff ℝ 1 mass := hYj.1.inner ℝ huj.1
  have hmassd : Continuous massd :=
    (hYj.2.1.inner huj.1.continuous).add (hYj.1.continuous.inner huj.2.1)
  have hE : Continuous energy :=
    ((scalarMinimalEnergy g).continuous.comp (Q.subtypeL.continuous.comp hY.1.continuous)).clm_apply
      (Q.subtypeL.continuous.comp hu.continuous)
  have hForce : Continuous force := hF.continuous.inner huj.1.continuous
  have hmassDeriv t : HasDerivAt mass (massd t) t := by
    exact ((hYj.2.2 t).1.inner ℝ (huj.2.2 t).1).congr_deriv (add_comm _ _)
  have hmassn n : ContDiff ℝ 1 (massn n) := by
    rw [hmne]
    exact (hpj n).1.inner ℝ (hqj n).1
  have hmassdn n : Continuous (massdn n) := by
    rw [hmdne]
    exact ((hpj n).2.1.inner (hqj n).1.continuous).add
      ((hpj n).1.continuous.inner (hqj n).2.1)
  have hEn n : Continuous (energyn n) := by
    rw [hene]
    exact ((scalarMinimalEnergy g).continuous.comp
      (Q.subtypeL.continuous.comp (hp n).1.continuous)).clm_apply
        (Q.subtypeL.continuous.comp (hq n).1.continuous)
  have hFn n : Continuous (forcen n) := by
    rw [hfne]
    exact hF.continuous.inner (hqj n).1.continuous
  have hRes n : Continuous (residual n) :=
    ((hEn n).add (continuous_const.mul (hmassn n).continuous)).sub (hFn n)
  have hmassnDeriv n t : HasDerivAt (massn n) (massdn n t) t := by
    rw [hmne, hmdn]
    exact (((hpj n).2.2 t).1.inner ℝ ((hqj n).2.2 t).1).congr_deriv (add_comm _ _)
  have hpu := hproj u hu
  have hpY := hproj Y hY.1
  have hpYd T (hT : IsCompact T) :
      TendstoUniformlyOn (fun n t => (pd n t : Q)) Yd atTop T := by
    simpa only [hYderiv] using (hpY T hT).2
  have hφm : Continuous (fun b : Q × Q => ⟪j b.1, j b.2⟫_ℝ) :=
    (j.continuous.comp continuous_fst).inner (j.continuous.comp continuous_snd)
  have hφe : Continuous (fun b : Q × Q => scalarMinimalEnergy g b.1 b.2) :=
    ((scalarMinimalEnergy g).continuous.comp (Q.subtypeL.continuous.comp continuous_fst)).clm_apply
      (Q.subtypeL.continuous.comp continuous_snd)
  have hML := uniform_compacts_continuous₂ (fun n => (hp n).1.continuous)
    (fun n => (hq n).1.continuous) hY.1.continuous hu.continuous
    (fun T hT => (hpY T hT).1) (fun T hT => (hpu T hT).1) _ hφm
  have hMDL1 := uniform_compacts_continuous₂ (fun n => (hp n).2.1)
    (fun n => (hq n).1.continuous) hY.2.1 hu.continuous hpYd
    (fun T hT => (hpu T hT).1) _ hφm
  have hMDL2 := uniform_compacts_continuous₂ (fun n => (hp n).1.continuous)
    (fun n => (hq n).2.1) hY.1.continuous hu.continuous_deriv_one
    (fun T hT => (hpY T hT).1) (fun T hT => (hpu T hT).2) _ hφm
  have hEL := uniform_compacts_continuous₂ (fun n => (hp n).1.continuous)
    (fun n => (hq n).1.continuous) hY.1.continuous hu.continuous
    (fun T hT => (hpY T hT).1) (fun T hT => (hpu T hT).1) _ hφe
  have hFc T (hT : IsCompact T) : TendstoUniformlyOn (fun _ : ℕ => F) F atTop T := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  have hFL := uniform_compacts_continuous₂ (fun _ : ℕ => hF.continuous)
    (fun n => (hqj n).1.continuous) hF.continuous huj.1.continuous hFc
    (fun T hT => j.uniformContinuous.comp_tendstoUniformlyOn (hpu T hT).1)
    (fun b => ⟪b.1, b.2⟫_ℝ) (continuous_fst.inner continuous_snd)
  have hMLp T (hT : IsCompact T) : TendstoUniformlyOn massn mass atTop T := by
    rw [show massn = (fun n t => ⟪j (p n t : Q), j (q n t : Q)⟫_ℝ) from funext hmne]
    exact hML T hT
  have hMDLp T (hT : IsCompact T) : TendstoUniformlyOn massdn massd atTop T := by
    rw [show massdn = (fun n t => ⟪j (pd n t : Q), j (q n t : Q)⟫_ℝ +
      ⟪j (p n t : Q), j (qd n t : Q)⟫_ℝ) from funext hmdne]
    exact (hMDL1 T hT).add (hMDL2 T hT)
  have hELp T (hT : IsCompact T) : TendstoUniformlyOn energyn energy atTop T := by
    rw [show energyn = (fun n t => scalarMinimalEnergy g
      ((p n t : Q) : TensorH1Compl g 0 0) ((q n t : Q) : TensorH1Compl g 0 0)) from funext hene]
    exact hEL T hT
  have hFLp T (hT : IsCompact T) : TendstoUniformlyOn forcen force atTop T := by
    rw [show forcen = (fun n t => ⟪F t, j (q n t : Q)⟫_ℝ) from funext hfne]
    exact hFL T hT
  have hRM := uniform_compacts_continuous (fun n => (hmassn n).continuous) hmass.continuous
    hMLp (fun x => r * x) (continuous_const.mul continuous_id)
  have hRL T (hT : IsCompact T) : TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T := by
    apply (((hELp T hT).add (hRM T hT)).sub (hFLp T hT)).congr_right
    intro t ht
    exact sub_eq_zero.mpr (hweak t)
  have hUniform T (hT : IsCompact T) :
      TendstoUniformlyOn massn mass atTop T ∧
      TendstoUniformlyOn massdn massd atTop T ∧
      TendstoUniformlyOn energyn energy atTop T ∧
      TendstoUniformlyOn forcen force atTop T ∧
      TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T :=
    ⟨hMLp T hT, hMDLp T hT, hELp T hT, hFLp T hT, hRL T hT⟩
  have hts (b : ℝ → Q) n x : tsupport (fun t => ev n x (b t)) ⊆ tsupport b := by
    apply closure_mono
    intro t ht hb
    exact ht (by simp only [hb, map_zero])
  have hTs n x : tsupport (fun t => z n t x) ⊆ tsupport u ∧
      tsupport (fun t => zp n t x) ⊆ tsupport u :=
    ⟨hts u n x, (hts (deriv u) n x).trans tsupport_deriv_subset⟩
  have hEnds a b (hab : tsupport u ⊆ Ioo a b) :
      mass a = 0 ∧ mass b = 0 ∧ ∀ n, massn n a = 0 ∧ massn n b = 0 := by
    have hua : u a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => (lt_irrefl a) (hab ht).1)
    have hub : u b = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => (lt_irrefl b) (hab ht).2)
    refine ⟨?_, ?_, ?_⟩
    · change ⟪j (Y a), j (u a)⟫_ℝ = 0
      rw [hua, map_zero, inner_zero_right]
    · change ⟪j (Y b), j (u b)⟫_ℝ = 0
      rw [hub, map_zero, inner_zero_right]
    · intro n
      constructor
      · rw [hmn]
        change ⟪j (projQ n (Y a)), j (projQ n (u a))⟫_ℝ = 0
        rw [hua, map_zero, map_zero, inner_zero_right]
      · rw [hmn]
        change ⟪j (projQ n (Y b)), j (projQ n (u b))⟫_ℝ = 0
        rw [hub, map_zero, map_zero, inner_zero_right]
  refine ⟨hY.1, hY.2.1, hY.2.2, ?_, (fun n x => ⟨(hw n x).1, (hz n x).1⟩),
    (fun n x t => ⟨((hw n x).2.2 t).1, ((hz n x).2.2 t).1⟩),
    (fun n x => ⟨(hw n x).2.1, (hz n x).2.1⟩), ?_,
    (fun n t => ⟨hmn n t, hmdn n t, hen n t, hfn n t⟩), hweakn, hweak,
    hmass, hmassd, hE, hForce, hmassDeriv,
    (fun n => ⟨hmassn n, hmassdn n, hEn n, hFn n, hRes n⟩), hmassnDeriv,
    hUniform, hTs, ?_⟩
  · intro n t
    refine ⟨rfl, ?_, rfl, rfl⟩
    change J n (proj n (Yd t)) = J n (proj n (deriv Y t))
    exact congrArg (fun b : Q => J n (proj n b)) (congrFun hYderiv t).symm
  · intro n t
    exact ⟨(scalar_pairing μ _ _ (hmem n (p n t)) (hmem n (q n t))).1,
      (scalar_pairing μ _ _ (hmem n (pd n t)) (hmem n (q n t))).1,
      (scalar_pairing μ _ _ (hmem n (p n t)) (hmem n (qd n t))).1,
      hgrad n (p n t) (q n t),
      (forcing_pairing μ (F t) _ (hmem n (q n t))).1⟩
  · exact variational_interval_properties r mass massd energy force massn massdn energyn
      forcen residual (tsupport u) hmass.continuous hmassd hE hForce
      (fun n => ⟨(hmassn n).continuous, hmassdn n, hEn n, hFn n, hRes n⟩)
      hmassDeriv hmassnDeriv hUniform hweak hEnds


private def completeVariationalProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  DenseRange a ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 μ),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), j (b : Q) = (hmem n b).toLp (J n b)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    ∀ (r : ℝ) (hr : 0 < r) (F : ℝ → Lp ℝ 2 μ), ContDiff ℝ 1 F →
    ∀ u : ℝ → Q, ContDiff ℝ 1 u →
      let A := scalarRelativeVariationalSolution g D r hr
      let Y : ℝ → Q := fun t => A (F t)
      let Yd : ℝ → Q := fun t => A (deriv F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let pd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Yd t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (u t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv u t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let wp : ℕ → ℝ → M → ℝ := fun n t => J n (pd n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Y t), j (u t)⟫_ℝ
      let massd : ℝ → ℝ := fun t =>
        ⟪j (Yd t), j (u t)⟫_ℝ + ⟪j (Y t), j (deriv u t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (u t)
      let force : ℝ → ℝ := fun t => ⟪F t, j (u t)⟫_ℝ
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, w n t x * z n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, wp n t x * z n t x ∂μ) + ∫ x, w n t x * zp n t x ∂μ
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let forcen : ℕ → ℝ → ℝ := fun n t => ∫ x, (F t) x * z n t x ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        energyn n t + r * massn n t - forcen n t
      ContDiff ℝ 1 Y ∧ Continuous Yd ∧
      (∀ t, HasDerivAt Y (Yd t) t ∧ deriv Y t = Yd t) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        wp n t = scalarRelativeTimeStageDerivative g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n u t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n u t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => w n s x) (wp n t x) t ∧
        HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n x, Continuous (fun t => wp n t x) ∧
        Continuous (fun t => zp n t x)) ∧
      (∀ n t,
        Integrable (fun x => w n t x * z n t x) μ ∧
        Integrable (fun x => wp n t x * z n t x) μ ∧
        Integrable (fun x => w n t x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ ∧
        Integrable (fun x => (F t) x * z n t x) μ) ∧
      (∀ n t,
        massn n t = ⟪j (p n t : Q), j (q n t : Q)⟫_ℝ ∧
        massdn n t =
          ⟪j (pd n t : Q), j (q n t : Q)⟫_ℝ +
            ⟪j (p n t : Q), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g
          ((p n t : Q) : TensorH1Compl g 0 0)
          ((q n t : Q) : TensorH1Compl g 0 0) ∧
        forcen n t = ⟪F t, (hmem n (q n t)).toLp (z n t)⟫_ℝ) ∧
      (∀ n t, scalarMinimalEnergy g (Y t) (q n t : Q) +
        r * ⟪j (Y t), j (q n t : Q)⟫_ℝ = forcen n t) ∧
      (∀ t, energy t + r * mass t = force t) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous force ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (forcen n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn forcen force atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport u ∧
        tsupport (fun t => zp n t x) ⊆ tsupport u) ∧
      ∀ a b : ℝ,
        IntervalIntegrable mass volume a b ∧
        IntervalIntegrable massd volume a b ∧
        IntervalIntegrable energy volume a b ∧
        IntervalIntegrable force volume a b ∧
        (∀ n,
          IntervalIntegrable (massn n) volume a b ∧
          IntervalIntegrable (massdn n) volume a b ∧
          IntervalIntegrable (energyn n) volume a b ∧
          IntervalIntegrable (forcen n) volume a b ∧
          IntervalIntegrable (residual n) volume a b ∧
          IntegrableOn (fun t => |residual n t|) (Icc a b) (volume : Measure ℝ)) ∧
        (∀ n, (∫ t in a..b, massdn n t) = massn n b - massn n a) ∧
        ((∫ t in a..b, massd t) = mass b - mass a) ∧
        Tendsto (fun n => ∫ t in a..b, massn n t) atTop (𝓝 (∫ t in a..b, mass t)) ∧
        Tendsto (fun n => ∫ t in a..b, massdn n t) atTop (𝓝 (∫ t in a..b, massd t)) ∧
        Tendsto (fun n => ∫ t in a..b, energyn n t) atTop (𝓝 (∫ t in a..b, energy t)) ∧
        Tendsto (fun n => ∫ t in a..b, forcen n t) atTop (𝓝 (∫ t in a..b, force t)) ∧
        Tendsto (fun n => ∫ t in a..b, residual n t) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, |residual n t| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        ((∫ t in a..b, energy t) + r * (∫ t in a..b, mass t) =
          ∫ t in a..b, force t) ∧
        (tsupport u ⊆ Ioo a b →
          mass a = 0 ∧ mass b = 0 ∧ (∫ t in a..b, massd t) = 0 ∧
          ∀ n, massn n a = 0 ∧ massn n b = 0 ∧
            (∫ t in a..b, massdn n t) = 0)

private lemma complete_variational_tests (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeVariationalProp g D := by
  obtain ⟨v, hv, hdense, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hmass, hgrad, hinner, henergy, hnorm, hCF, hFR, hA, hK0, hK, hJs, htime⟩ :=
    exists_dense_scalarRelativeTimeTests g D
  let Q := scalarRelativeFormDomain g D
  have hproj (b : ℝ → Q) (hb : ContDiff ℝ 1 b) :
      ∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn (fun n t => (scalarRelativeCountableProjection g D v hv n (b t) :
          Q)) b atTop T ∧
        TendstoUniformlyOn (fun n t => (scalarRelativeCountableProjection g D v hv n (deriv b t) :
          Q)) (deriv b) atTop T := by
    intro T hT
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUniform, _⟩ := htime b hb
    exact ⟨(hUniform T hT).1, (hUniform T hT).2.1⟩
  refine ⟨v, hv, hdense, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass, hK0, hK, hJs, ?_⟩
  exact variational_properties g D v hv J hmem hclass hgrad henergy hproj

/-- A single supported family gives physical projected variational tests for all positive
rates, named solution paths and C¹ native tests, with whole uniform and integral limits.
The transparent private predicate retains the complete native statement. -/
theorem exists_dense_scalarRelativeVariationalTests
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeVariationalProp g D := complete_variational_tests g D

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
