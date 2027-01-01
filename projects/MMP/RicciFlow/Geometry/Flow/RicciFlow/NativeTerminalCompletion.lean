/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCore
import RicciFlow.Geometry.Measure.TerminalCutoffTransfer

/-! # The intrinsic completion at the terminal time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

open UniformSpace

/-- The same proper exhaustion on the regular locus, with a uniform
integral bound only on the open interval of physical times. -/
def nativeUniformOpenLog {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (a T : ℝ) (W : TopologicalSpace.Opens M) : Prop :=
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  ∃ (L : C^∞⟮II, W; ℝ⟯) (K : ℝ), (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
    ∀ r ∈ Ioo a T, let g := (S.family.metric r).restrictOpen W
      let μ := riemannianVolumeMeasure II W g
      ∃ f : W → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
        ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x

/-- The terminal volume and compactness are outputs. There is no
endpoint assumption on the proper family of metrics. -/
def nativeTerminalCompletionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a T B q C : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    a < T → 0 ≤ B → 1 < q → 0 < C → Ico a T ⊆ D.regular →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
    IsFiniteMeasure (riemannianVolumeMeasure II M (S.family.metric a)) →
    (∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → nativeTerminalMetricLimit S T W h →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    ∀ [PreconnectedSpace W],
      let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace W := h.toPseudoMetricSpace
      (∀ s ∈ Ioo a T, ∃ b ∈ Ioo s T, nativeOpenLogSlab S W b (b - s)) ∧
        IsFiniteMeasure (riemannianVolumeMeasure II W h) ∧ CompactSpace (Completion W)

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
variable {D : RealTimeInterval}

private lemma open_domination (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {a T B : ℝ} (hB : 0 ≤ B) (hr : Ico a T ⊆ D.regular)
    (hR : ∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x)
    (hf : IsFiniteMeasure (riemannianVolumeMeasure II M (S.family.metric a)))
    (W : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    ∃ Ω : Measure W, IsFiniteMeasure Ω ∧ ∀ t ∈ Ioo a T,
      riemannianVolumeMeasure II W ((S.family.metric t).restrictOpen W) ≤ Ω := by
  intro σ
  let V := fun t => riemannianVolumeMeasure II W ((S.family.metric t).restrictOpen W)
  let c := ENNReal.ofReal (Real.exp (B * (T - a)))
  have hv : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hvf : IsFiniteMeasure (V a) := by
    have hx := hv.map_apply (V a) univ
    rw [preimage_univ, map_riemannianVolumeMeasure_restrictOpen (S.family.metric a) W] at hx
    exact ⟨hx ▸ measure_lt_top _ _⟩
  refine ⟨c • V a, Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_⟩
  intro t ht
  have hle := Measure.restrict_mono_measure (regular_volume_bound S hS hB hr hR ht) (W : Set M)
  rw [Measure.restrict_smul, ← map_riemannianVolumeMeasure_restrictOpen (S.family.metric t) W,
    ← map_riemannianVolumeMeasure_restrictOpen (S.family.metric a) W] at hle
  apply Measure.le_iff.mpr
  intro s _
  have he := hle (Subtype.val '' s)
  rw [Measure.smul_apply, hv.map_apply, hv.map_apply, hv.injective.preimage_image] at he
  exact he

private lemma terminal_cutoffs (S : SolutionOn (I := II) (M := M) D)
    {a T : ℝ} (ha : a < T) (W : TopologicalSpace.Opens M)
    {h : SmoothRiemannianMetric II W} (hm : nativeTerminalMetricLimit S T W h)
    (ho : nativeUniformOpenLog S a T W) (Ω : Measure W) [IsFiniteMeasure Ω] :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    (∀ r ∈ Ioo a T, riemannianVolumeMeasure II W ((S.family.metric r).restrictOpen W) ≤ Ω) →
    let ν := riemannianVolumeMeasure II W h
    IsFiniteMeasure ν ∧ ∃ χ : ℕ → W → ℝ,
      (∀ i, ContMDiff II 𝓘(ℝ) ∞ (χ i) ∧ HasCompactSupport (χ i)) ∧
      (∀ i x, χ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂ν, Tendsto (fun i => χ i x) atTop (𝓝 1)) ∧
      Tendsto (fun i => ∫ x, normGradSqFun h (χ i) x ∂ν) atTop (𝓝 0) := by
  intro σ hdom ν
  obtain ⟨seq, hseq⟩ := Filter.exists_seq_tendsto (𝓝[<] T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually (Ioo_mem_nhdsLT ha))
  let t (n : ℕ) := seq (n + N)
  have ht (n : ℕ) : t n ∈ Ioo a T := hN _ (Nat.le_add_left N n)
  have hu : Tendsto t atTop (𝓝[<] T) := hseq.comp (tendsto_add_atTop_nat N)
  let g := fun i => (S.family.metric (t i)).restrictOpen W
  have hc (K : Set W) (hK : IsCompact K) : MetricCPConvergenceOn K 0 g h h := by
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (hm K hK (ε / 2) (half_pos hε)))
    refine ⟨k, fun i hi => lt_of_le_of_lt
      (metricDerivNormSupOn_le_of_forall K 0 (g i) h h (ε / 2) (half_pos hε).le ?_)
      (half_lt_self hε)⟩
    intro a ha x hx
    obtain rfl := Nat.eq_zero_of_le_zero ha
    exact hk i hi x hx
  have hd (n : ℕ) : riemannianVolumeMeasure II W (g n) ≤ Ω := hdom _ (ht n)
  have hν : ν ≤ Ω := Geometry.Measure.volume_measure_le_of_compact_c0_limit g h h hc Ω hd
  obtain ⟨L, K, hL, hp, hΔ⟩ := ho
  let χ := logCut L
  have hs := logCut_support L hp
  have hb (i : ℕ) (x : W) : χ i x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec i).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have hlim : Tendsto (fun i : ℕ => 2 * K / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hχ (i : ℕ) : ContMDiff II 𝓘(ℝ) ∞ (χ i) ∧ HasCompactSupport (χ i) :=
    ⟨(χ i).contMDiff, hs i⟩
  have he := Geometry.Measure.ae_cutoffs_of_compact_c0_limit g h h hc Ω hd
    (fun i x => χ i x) hχ (Eventually.of_forall fun x => tendsto_cutoff (-L x)) _ hlim
  have hh := he (fun i n => by
    obtain ⟨hi, hi'⟩ := lap_cost (g n) L i (hs i) K (hΔ _ (ht n))
    exact (gradient_cost (g n) (χ i) (hs i) (hb i) hi).2.trans hi')
  exact ⟨isFiniteMeasure_of_le Ω hν, _, hχ, hb, hh.1, hh.2.2⟩

/-- Keep each cutoff fixed in the metric limit. The energy tends
to zero only in the subsequent limit of the cutoff index. -/
theorem native_terminal_completion (S : SolutionOn (I := II) (M := M) D) :
    nativeTerminalCompletionContract S := by
  intro hS a T B q C W h ha hB hq hC hr hR hf hs ho hm σ hp
  obtain ⟨Ω, hΩ, hdom⟩ := open_domination S hS hB hr hR hf W
  obtain ⟨hν, χ, hc, hb, hl, he⟩ := terminal_cutoffs S ha W hm ho Ω hdom
  refine ⟨?_, hν, ?_⟩
  · intro s hst
    obtain ⟨b, hsb, hbt⟩ := exists_between hst.2
    obtain ⟨L, K, hL, hcomp, hΔ⟩ := ho
    refine ⟨b, ⟨hsb, hbt⟩, L, K, hL, hcomp, ?_⟩
    intro r h'
    rw [sub_sub_cancel]
    exact hΔ (s + r) ⟨by linarith [h'.1, hst.1], by linarith [h'.2]⟩
  obtain ⟨A, hA, hsob⟩ := native_core_sobolev (E := E) (M := M) q C hq hC
  have hterm := native_terminal_core S T A q W h hq hm
    (hs.mono fun t ht => hsob _ ht)
  exact (Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    h hA hq χ hc hb hl he hterm).1

end DifferentialGeometry.PDE.RicciFlow
end
