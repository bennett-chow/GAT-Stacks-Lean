/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeVariationalTests
import RicciFlow.Analysis.Sobolev.ScalarRelativeBoundedEvolution
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fixed-rate native relative evolution weak tests

A single supported family supplies physical finite tests for every positive rate,
native initial datum and C¹ test path. The named bounded evolution gives the true
mixed scalar-mass derivative and exact finite native balance. The doubly projected
physical gradient residual tends to zero uniformly on compact times and under
oriented and absolute integration, with explicit integrability and endpoints.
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

private lemma projection_uniform_compact
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : ℕ → Submodule ℝ V) [∀ n, (P n).HasOrthogonalProjection]
    (hmono : Monotone P) (w : ℝ → V) (hw : Continuous w)
    (hlim : ∀ t, Tendsto (fun n => (P n).starProjection (w t)) atTop (𝓝 (w t)))
    {T : Set ℝ} (hT : IsCompact T) :
    TendstoUniformlyOn (fun n t => (P n).starProjection (w t)) w atTop T := by
  have hnorm : TendstoUniformlyOn
      (fun n t => ‖w t - (P n).starProjection (w t)‖) (fun _ => 0) atTop T := by
    apply Antitone.tendstoUniformlyOn_of_forall_tendsto hT
    · intro n
      exact (hw.sub ((P n).starProjection.continuous.comp hw)).norm.continuousOn
    · intro t ht m n hmn
      simp only [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
      exact Metric.infDist_le_infDist_of_subset (hmono hmn) ⟨0, (P m).zero_mem⟩
    · exact continuous_const.continuousOn
    · intro t ht
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => w t) atTop (𝓝 (w t))).sub (hlim t)).norm
  rw [Metric.tendstoUniformlyOn_iff] at hnorm ⊢
  intro ε hε
  filter_upwards [hnorm ε hε] with n hn t ht
  rw [dist_eq_norm]
  simpa [Real.dist_eq] using hn t ht

private lemma prefixes_dense (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hd : DenseRange (fun i => scalarRelativeCompactLift g D (v i)
      (hv i).1 (hv i).2.1 (hv i).2.2)) :
    Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D))) := by
  apply hd.mono
  rintro _ ⟨i, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨i + 1, ?_⟩
  exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩

private lemma projections_uniform (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D))))
    (u : ℝ → scalarRelativeFormDomain g D) (hu : Continuous u)
    (T : Set ℝ) (hT : IsCompact T) :
    TendstoUniformlyOn (fun n t => (scalarRelativeCountableProjection g D v hv n (u t) :
      scalarRelativeFormDomain g D)) u atTop T := by
  let P := scalarRelativeCountableSpan g D v hv
  let : ∀ n, FiniteDimensional ℝ (P n) :=
    fun n => instFiniteDimensionalScalarRelativeCountableSpan g D v hv n
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  let : ∀ n, (P n).HasOrthogonalProjection := fun n => .ofCompleteSpace (P n)
  have hdSup : Dense ((iSup P : Submodule ℝ (scalarRelativeFormDomain g D)) :
      Set (scalarRelativeFormDomain g D)) := by
    apply hd.mono
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup P n) hn
  have htop : ⊤ ≤ (⨆ n, P n).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdSup).symm.le
  have hl t := Submodule.starProjection_tendsto_self P hmono (u t) htop
  simpa only [scalarRelativeCountableProjection,
    Submodule.coe_orthogonalProjectionOnto_apply] using
    projection_uniform_compact P hmono u hu hl hT

private lemma evolution_regular (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) (b : scalarRelativeFormDomain g D) :
    let Z : ℝ → scalarRelativeFormDomain g D := fun t =>
      scalarRelativeBoundedEvolution g D r hr t b
    let Zd : ℝ → scalarRelativeFormDomain g D := fun t =>
      -(scalarRelativeBoundedGenerator g D r hr (Z t))
    Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) := by
  intro Z Zd
  have hd t : HasDerivAt Z (Zd t) t :=
    hasDerivAt_scalarRelativeBoundedEvolution g D r hr b t
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hZd : Continuous Zd :=
    ((scalarRelativeBoundedGenerator g D r hr).continuous.comp hZ).neg
  have hc : ContDiff ℝ 1 Z := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, by simpa only [funext (fun t => (hd t).deriv)] using hZd⟩
  exact ⟨by simp [Z], hc, hZd, fun t => ⟨hd t, (hd t).deriv⟩⟩

private def evolutionIntervalProperties
    (mass massd energy test : ℝ → ℝ)
    (massn massdn energyn testn residual : ℕ → ℝ → ℝ) (S : Set ℝ) : Prop :=
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (S ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))

private lemma evolution_interval_properties
    (mass massd energy test : ℝ → ℝ)
    (massn massdn energyn testn residual : ℕ → ℝ → ℝ) (S : Set ℝ)
    (hm : Continuous mass) (hmd : Continuous massd) (he : Continuous energy) (ht : Continuous test)
    (hn : ∀ n, Continuous (massn n) ∧ Continuous (massdn n) ∧
      Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n))
    (hd : ∀ t, HasDerivAt mass (massd t) t)
    (hdn : ∀ n t, HasDerivAt (massn n) (massdn n t) t)
    (hlim : ∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn massn mass atTop T ∧
      TendstoUniformlyOn massdn massd atTop T ∧
      TendstoUniformlyOn energyn energy atTop T ∧
      TendstoUniformlyOn testn test atTop T ∧
      TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T)
    (hbal : ∀ t, massd t + energy t - test t = 0)
    (hres : ∀ n t, residual n t = massdn n t + energyn n t - testn n t)
    (hends : ∀ s t : ℝ, S ⊆ Ioo s t →
      mass s = 0 ∧ mass t = 0 ∧ ∀ n, massn n s = 0 ∧ massn n t = 0) :
    evolutionIntervalProperties mass massd energy test massn massdn energyn testn residual S := by
  intro s t
  have hmi : IntervalIntegrable mass volume s t := hm.intervalIntegrable s t
  have hmdi : IntervalIntegrable massd volume s t := hmd.intervalIntegrable s t
  have hei : IntervalIntegrable energy volume s t := he.intervalIntegrable s t
  have hti : IntervalIntegrable test volume s t := ht.intervalIntegrable s t
  have hni n : IntervalIntegrable (massn n) volume s t ∧
      IntervalIntegrable (massdn n) volume s t ∧ IntervalIntegrable (energyn n) volume s t ∧
      IntervalIntegrable (testn n) volume s t ∧ IntervalIntegrable (residual n) volume s t ∧
      IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ) :=
    ⟨(hn n).1.intervalIntegrable s t, (hn n).2.1.intervalIntegrable s t,
      (hn n).2.2.1.intervalIntegrable s t, (hn n).2.2.2.1.intervalIntegrable s t,
      (hn n).2.2.2.2.intervalIntegrable s t, (hn n).2.2.2.2.abs.integrableOn_Icc⟩
  have hFTC : (∫ τ in s..t, massd τ) = mass t - mass s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) hmdi
  have hFTCn n : (∫ τ in s..t, massdn n τ) = massn n t - massn n s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hdn n τ) (hni n).2.1
  have hbalance : mass t - mass s + (∫ τ in s..t, energy τ) -
      (∫ τ in s..t, test τ) = 0 := by
    rw [← hFTC, ← intervalIntegral.integral_add hmdi hei,
      ← intervalIntegral.integral_sub (hmdi.add hei) hti]
    simp only [hbal, intervalIntegral.integral_zero]
  have hresint n : (∫ τ in s..t, residual n τ) = massn n t - massn n s +
      (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ) := by
    simp only [hres]
    rw [intervalIntegral.integral_sub ((hni n).2.1.add (hni n).2.2.1) (hni n).2.2.2.1,
      intervalIntegral.integral_add (hni n).2.1 (hni n).2.2.1, hFTCn]
  have hl := hlim (uIcc s t) isCompact_uIcc
  have hLm := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).1.continuousOn) hl.1
  have hLmd := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.1.continuousOn) hl.2.1
  have hLe := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.2.1.continuousOn) hl.2.2.1
  have hLt := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := (volume : Measure ℝ))
    (Eventually.of_forall fun n => (hn n).2.2.2.1.continuousOn) hl.2.2.2.1
  have hLr : Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) := by
    simpa only [intervalIntegral.integral_zero] using
      TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (μ := (volume : Measure ℝ))
        (Eventually.of_forall fun n => (hn n).2.2.2.2.continuousOn) hl.2.2.2.2
  have hAbs : TendstoUniformlyOn (fun n τ => |residual n τ|) (fun _ => (0 : ℝ))
      atTop (Icc s t) := by
    simpa only [abs_zero] using
      uniform_compacts_continuous (fun n => (hn n).2.2.2.2) continuous_const
        (fun T hT => (hlim T hT).2.2.2.2) abs continuous_abs (Icc s t) isCompact_Icc
  refine ⟨hmi, hmdi, hei, hti, hni, hFTCn, hFTC, hbalance, hresint,
    hLm, hLmd, hLe, hLt, hLr,
    compact_uniform_zero_integral (fun n => (hni n).2.2.2.2.2) hAbs, ?_⟩
  intro hs
  obtain ⟨hs0, ht0, hn0⟩ := hends s t hs
  have heq : (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) := by
    rw [hs0, ht0] at hbalance
    linarith
  exact ⟨hs0, ht0, heq, hn0, by simpa only [heq, sub_self] using hLe.sub hLt⟩

private def completeEvolutionProp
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
  DenseRange a ∧ Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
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
    ∀ (r : ℝ) (hr : 0 < r) (b : Q) (φ : ℝ → Q), ContDiff ℝ 1 φ →
      let B := scalarRelativeBoundedGenerator g D r hr
      let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
      let Zd : ℝ → Q := fun t => -(B (Z t))
      let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
      let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (φ t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv φ t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
      let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
      let massd : ℝ → ℝ := fun t => test t - energy t
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
      let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        massdn n t + energyn n t - testn n t
      Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 Y ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) ∧
      (∀ t (c : Q), scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n φ t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n φ t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x) ∧ Continuous (fun t => zp n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n t,
        Integrable (fun x => (j (Z t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Zd t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Z t)) x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ) ∧
      (∀ n t,
        massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ ∧
        testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
          ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q)) ∧
      (∀ n t, massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
        testn n t = 0) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous test ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn testn test atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport φ ∧
        tsupport (fun t => zp n t x) ⊆ tsupport φ) ∧
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (tsupport φ ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))

private lemma complete_evolution_tests (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeEvolutionProp g D := by
  obtain ⟨v, hv, hdense, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hvar⟩ := exists_dense_scalarRelativeVariationalTests g D
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  have hd := prefixes_dense g D v hv hdense
  refine ⟨v, hv, hdense, hd, (fun n => inferInstance), hmono, J, hJ, hmem,
    hinj, hcoh, hcom, hclass, hK0, hK, hJs, ?_⟩
  intro r hr b φ hφ
  let B := scalarRelativeBoundedGenerator g D r hr
  let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
  let Zd : ℝ → Q := fun t => -(B (Z t))
  let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
  let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
  let proj := scalarRelativeCountableProjection g D v hv
  let projQ : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
  let p : ∀ n, ℝ → P n := fun n t => proj n (Y t)
  let q : ∀ n, ℝ → P n := fun n t => proj n (φ t)
  let qd : ∀ n, ℝ → P n := fun n t => proj n (deriv φ t)
  let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
  let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
  let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
  let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
  let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
  let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
  let massd : ℝ → ℝ := fun t => test t - energy t
  let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
  let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
  let massdn : ℕ → ℝ → ℝ := fun n t =>
    (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
  let energyn : ℕ → ℝ → ℝ := fun n t =>
    ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
  let residual : ℕ → ℝ → ℝ := fun n t => massdn n t + energyn n t - testn n t
  obtain ⟨hZ0, hZ, hZd, hODE⟩ := evolution_regular g D r hr b
  have hZj := linear_path_regular j Z hZ
  have hφj := linear_path_regular j φ hφ
  have hF : ContDiff ℝ 1 F := (r • j).contDiff.comp hZ
  have hY : ContDiff ℝ 1 Y :=
    (scalarRelativeVariationalSolution g D r hr).contDiff.comp hF
  obtain ⟨_, _, _, hraw, hrawC, hrawD, hrawDC, hspatial, hphysical,
    _, _, _, _, hEnergyC, _, _, hfinite, _, hvarUniform, hsupport, _⟩ :=
    hvar r hr F hF φ hφ
  have hE t (c : Q) : scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ := by
    have h := scalarRelativeBoundedGenerator_inner g D r hr (Z t) c
    change ⟪j (B (Z t)), j c⟫_ℝ = scalarMinimalEnergy g (Y t) c at h
    change scalarMinimalEnergy g (Y t) c = -⟪j (-(B (Z t))), j c⟫_ℝ
    rw [map_neg, inner_neg_left, neg_neg]
    exact h.symm
  have hpair (f : Lp ℝ 2 μ) n (c : P n) :
      Integrable (fun x => f x * J n c x) μ ∧
        (∫ x, f x * J n c x ∂μ) = ⟪f, j (c : Q)⟫_ℝ := by
    have h := forcing_pairing μ f (J n c) (hmem n c)
    refine ⟨h.1, h.2.trans ?_⟩
    exact congrArg (fun a : Lp ℝ 2 μ => ⟪f, a⟫_ℝ) (hclass n c).symm
  have hmn n t : massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ :=
    (hpair (j (Z t)) n (q n t)).2
  have htn n t : testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ :=
    (hpair (j (Z t)) n (qd n t)).2
  have hmdn n t : massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
      ⟪j (Z t), j (qd n t : Q)⟫_ℝ :=
    congrArg₂ (· + ·) (hpair (j (Zd t)) n (q n t)).2 (htn n t)
  have hen n t : energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q) :=
    (hphysical n t).2.2.1
  have hmd t : massd t = ⟪j (Zd t), j (φ t)⟫_ℝ + test t := by
    change test t - energy t = _
    rw [show energy t = -⟪j (Zd t), j (φ t)⟫_ℝ from hE t (φ t)]
    ring
  have hweakn n t : massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
      testn n t = 0 := by
    rw [hmdn, htn, hE]
    ring
  have hq n := linear_path_regular (projQ n) φ hφ
  have hqj n := linear_path_regular (j.comp (projQ n)) φ hφ
  have hmass : ContDiff ℝ 1 mass := hZj.1.inner ℝ hφj.1
  have htest : Continuous test := hZj.1.continuous.inner hφj.2.1
  have hmassd : Continuous massd := htest.sub hEnergyC
  have hmassDeriv t : HasDerivAt mass (massd t) t := by
    have h := ((j.hasFDerivAt.comp_hasDerivAt t (hODE t).1).inner ℝ (hφj.2.2 t).1)
    rw [hmd]
    exact h.congr_deriv (add_comm _ _)
  have hmne n : massn n = (fun t => ⟪j (Z t), j (q n t : Q)⟫_ℝ) := funext (hmn n)
  have htne n : testn n = (fun t => ⟪j (Z t), j (qd n t : Q)⟫_ℝ) := funext (htn n)
  have hmdne n : massdn n = (fun t => ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
      ⟪j (Z t), j (qd n t : Q)⟫_ℝ) := funext (hmdn n)
  have hmassn n : ContDiff ℝ 1 (massn n) := by
    rw [hmne]
    exact hZj.1.inner ℝ (hqj n).1
  have htestn n : Continuous (testn n) := by
    rw [htne]
    exact hZj.1.continuous.inner (hqj n).2.1
  have hmassdn n : Continuous (massdn n) := by
    rw [hmdne]
    exact ((j.continuous.comp hZd).inner (hqj n).1.continuous).add
      (hZj.1.continuous.inner (hqj n).2.1)
  have henergyn n : Continuous (energyn n) := (hfinite n).2.2.1
  have hres n : Continuous (residual n) := ((hmassdn n).add (henergyn n)).sub (htestn n)
  have hmassnDeriv n t : HasDerivAt (massn n) (massdn n t) t := by
    rw [hmne, hmdn]
    have h := (j.hasFDerivAt.comp_hasDerivAt t (hODE t).1).inner ℝ ((hqj n).2.2 t).1
    exact h.congr_deriv (add_comm _ _)
  have hφlim := projections_uniform g D v hv hmono hd φ hφ.continuous
  have hφdlim := projections_uniform g D v hv hmono hd (deriv φ) hφ.continuous_deriv_one
  have hconstant (c : ℝ → Q) T : TendstoUniformlyOn (fun _ : ℕ => c) c atTop T := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  have hpairC : Continuous (fun c : Q × Q => ⟪j c.1, j c.2⟫_ℝ) :=
    (j.continuous.comp continuous_fst).inner (j.continuous.comp continuous_snd)
  have hML := uniform_compacts_continuous₂ (fun _ : ℕ => hZ.continuous)
    (fun n => (hq n).1.continuous) hZ.continuous hφ.continuous
    (fun T _ => hconstant Z T) hφlim _ hpairC
  have hMDL1 := uniform_compacts_continuous₂ (fun _ : ℕ => hZd)
    (fun n => (hq n).1.continuous) hZd hφ.continuous
    (fun T _ => hconstant Zd T) hφlim _ hpairC
  have hTL := uniform_compacts_continuous₂ (fun _ : ℕ => hZ.continuous)
    (fun n => (hq n).2.1) hZ.continuous hφ.continuous_deriv_one
    (fun T _ => hconstant Z T) hφdlim _ hpairC
  have hMLp T (hT : IsCompact T) : TendstoUniformlyOn massn mass atTop T := by
    rw [show massn = (fun n t => ⟪j (Z t), j (q n t : Q)⟫_ℝ) from funext hmne]
    exact hML T hT
  have hTLp T (hT : IsCompact T) : TendstoUniformlyOn testn test atTop T := by
    rw [show testn = (fun n t => ⟪j (Z t), j (qd n t : Q)⟫_ℝ) from funext htne]
    exact hTL T hT
  have hMDLp T (hT : IsCompact T) : TendstoUniformlyOn massdn massd atTop T := by
    rw [show massdn = (fun n t => ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
      ⟪j (Z t), j (qd n t : Q)⟫_ℝ) from funext hmdne]
    apply ((hMDL1 T hT).add (hTL T hT)).congr_right
    intro t _
    exact (hmd t).symm
  have hELp T (hT : IsCompact T) : TendstoUniformlyOn energyn energy atTop T :=
    (hvarUniform T hT).2.2.1
  have hRL T (hT : IsCompact T) : TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T := by
    apply (((hMDLp T hT).add (hELp T hT)).sub (hTLp T hT)).congr_right
    intro t _
    change test t - energy t + energy t - test t = 0
    ring
  have hUniform T (hT : IsCompact T) :
      TendstoUniformlyOn massn mass atTop T ∧
      TendstoUniformlyOn massdn massd atTop T ∧
      TendstoUniformlyOn energyn energy atTop T ∧
      TendstoUniformlyOn testn test atTop T ∧
      TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T :=
    ⟨hMLp T hT, hMDLp T hT, hELp T hT, hTLp T hT, hRL T hT⟩
  have hends s t (hst : tsupport φ ⊆ Ioo s t) :
      mass s = 0 ∧ mass t = 0 ∧ ∀ n, massn n s = 0 ∧ massn n t = 0 := by
    have hs : φ s = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl s) (hst h).1)
    have ht : φ t = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl t) (hst h).2)
    refine ⟨?_, ?_, ?_⟩
    · change ⟪j (Z s), j (φ s)⟫_ℝ = 0
      rw [hs, map_zero, inner_zero_right]
    · change ⟪j (Z t), j (φ t)⟫_ℝ = 0
      rw [ht, map_zero, inner_zero_right]
    · intro n
      constructor
      · rw [hmn]
        change ⟪j (Z s), j (projQ n (φ s))⟫_ℝ = 0
        rw [hs, map_zero, map_zero, inner_zero_right]
      · rw [hmn]
        change ⟪j (Z t), j (projQ n (φ t))⟫_ℝ = 0
        rw [ht, map_zero, map_zero, inner_zero_right]
  refine ⟨hZ0, hZ, hZd, hF, hY, hODE, hE,
    (fun n t => ⟨rfl, rfl, rfl⟩),
    (fun n x => ⟨(hrawC n x).1, (hrawC n x).2, (hrawDC n x).2⟩),
    (fun n x t => (hrawD n x t).2), ?_,
    (fun n t => ⟨hmn n t, htn n t, hmdn n t, hen n t⟩), hweakn,
    hmass, hmassd, hEnergyC, htest, hmassDeriv,
    (fun n => ⟨hmassn n, hmassdn n, henergyn n, htestn n, hres n⟩),
    hmassnDeriv, hUniform, hsupport, ?_⟩
  · intro n t
    exact ⟨(hpair (j (Z t)) n (q n t)).1, (hpair (j (Zd t)) n (q n t)).1,
      (hpair (j (Z t)) n (qd n t)).1, (hspatial n t).2.2.2.1⟩
  · exact evolution_interval_properties mass massd energy test massn massdn energyn testn residual
      (tsupport φ) hmass.continuous hmassd hEnergyC htest
      (fun n => ⟨(hmassn n).continuous, hmassdn n, henergyn n, htestn n, hres n⟩)
      hmassDeriv hmassnDeriv hUniform (fun t => by dsimp [massd]; ring)
      (fun _ _ => rfl) hends

/-- One supported family gives physical weak tests for every fixed positive rate,
native bounded evolution and C¹ test path, with complete uniform and integral limits.
The transparent private predicate retains the entire native statement. -/
theorem exists_dense_scalarRelativeBoundedEvolutionWeakTests
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeEvolutionProp g D := complete_evolution_tests g D

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
