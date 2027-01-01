/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit
import OriginalCompactTrialsSources

/-! # The frozen potential against a fixed coherent row -/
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

/-- Use the actual mixed traces. The corrected initial potential has a
one-sided cap. Its nonnegativity and the limiting trace integrals are outputs. -/
def nativeMetricTraceActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ (s B : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (F : ℝ → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (E₀ : M → ℝ) (τ : ℝ → M → ℝ),
    let n : ℝ := Module.finrank ℂ E
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (g r)
    a ≤ s → s < T → 0 ≤ B →
    (∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    (∀ r ∈ Ioo s T, CanonicalKahler.Hermitian (g r) ∧ (∀ x, -B ≤ metricScalarAt (g r) x) ∧
      IsFiniteMeasure (μ r) ∧ (∀ᵐ x ∂μ r, x ∈ (W : Set M)) ∧
        ∃ K : ℝ, ν r ≤ ENNReal.ofReal K • μ r) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ r ∈ D.regular, ∀ x : W, τ r x = nativeMixedTrace ((g r).restrictOpen W) h x) →
    (∀ b ∈ Ioo s T, nativeBoundedTrial s b T (F b) ∧ (∀ x, F b b x = 0) ∧
      ∀ r ∈ Ioc s b, ∀ x,
        deriv (fun t => F b t x) r = -2 * (b - r) * metricScalarAt (g r) x ∧
        ΔG (g r) (F b r) x = 2 * n - 2 * (b - r) * metricScalarAt (g r) x -
          2 * nativeMixedTrace (g r) (g b) x) →
    (∃ L : ℝ, ∀ b ∈ Ioo s T, ∀ᵐ x ∂ν s, F b s x + B * (b - s) ^ 2 ≤ L) →
    (∀ᵐ x ∂ν s, Tendsto (fun b => F b s x + B * (b - s) ^ 2) (𝓝[<] T) (𝓝 (E₀ x))) →
    (∀ r ∈ Ioo s T, Integrable (τ r) (μ r)) ∧ nativeJointTraceBound s T n B ν E₀ τ

open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

/-- Use the physical volume at each proper clock before passing to the pole measure.
The inner metric is fixed at r throughout this limit. -/
theorem native_metric_trace_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeMetricTraceActionContract S a T ν P := by
  intro hS hν s B W h F E₀ τ n g μ hs hst hB hg hk hh hm he hf hu hl
  obtain ⟨b, _, hb, ht⟩ := exists_seq_strictMono_tendsto' hst
  have ht' : Tendsto b atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun j => (hb j).2⟩
  have hr : Ico s T ⊆ D.regular := (hg _ (hb 0)).1.1
  have ha : ∀ᶠ t in 𝓝[<] T, CanonicalKahler.Hermitian (g t) := by
    filter_upwards [Ioo_mem_nhdsLT hst] with t h
    exact (hk t h).1
  obtain ⟨hp, hw, hlim⟩ := native_mixed_trace_limit S hS T W h τ ha hh hm he
  have hi (r : ℝ) (h' : r ∈ Ioo s T) : Integrable (τ r) (μ r) := by
    obtain ⟨c, hrc, hcT⟩ := exists_between h'.2
    obtain ⟨hgr, hR, hμ, hW, _⟩ := hk r h'
    have hc := ((hg c ⟨h'.1.trans hrc, hcT⟩).1.2 r ⟨h'.1.le, hrc⟩).1
    refine (native_terminal_trace_slice.{_, _, _, 0, 0} S r T hμ
      ⟨_, sub_pos.mpr hrc, hc⟩ h'.2
      n B (by unfold n; positivity) hB hR (fun t => F t r)
      (fun t => nativeMixedTrace (g r) (g t)) (τ r) ?_ ?_).1
    · intro t ht
      have hs' : t ∈ Ioo s T := ⟨h'.1.trans ht.1, ht.2⟩
      obtain ⟨htrial, _, hid⟩ := hf t hs'
      obtain ⟨L, hL⟩ := htrial.2.2
      exact ⟨(MixedTrace.contMDiff_complexTrace (g r)
        (ComplexManifold.canonicalFundamentalForm (g t))).continuous,
        fun x => (native_hermitian_trace (g r) (g t) hgr (hk t hs').1 x).1,
        ⟨max L 0, le_max_right _ _, fun x =>
          (hL r ⟨h'.1.le, ht.1.le⟩ x).trans (le_max_left _ _)⟩,
        fun x => (hid r ⟨h'.1, ht.1.le⟩ x).2⟩
    filter_upwards [hW] with x hx
    exact hlim r (hr ⟨h'.1.le, h'.2⟩) ⟨x, hx⟩
  refine ⟨hi, native_cut_trace_action S a T ν P hS hν s n B b hs hst hb ht
    (fun j => hg _ (hb j)) W (fun j => F (b j))
    (fun j r => nativeMixedTrace (g r) (g (b j))) E₀ τ
    (fun j => (hf _ (hb j)).1) (fun j => (hf _ (hb j)).2.1) ?_ ?_ ?_
    (fun j => (hp (b j)).mono (prod_mono_right (subset_univ _))) hw ?_⟩
  · intro j r h' x
    obtain ⟨hd, hΔ⟩ := (hf _ (hb j)).2.2 r h' x
    refine ⟨(native_hermitian_trace _ _ (hk r ⟨h'.1, h'.2.trans_lt (hb j).2⟩).1
      (hk _ (hb j)).1 x).1, ?_⟩
    rw [hd, hΔ]
    linarith
  · obtain ⟨L, hL⟩ := hu
    refine ⟨L, fun j => ?_⟩
    let t := b j
    obtain ⟨htr, hz, hid⟩ := hf t (hb j)
    filter_upwards [hL t (hb j)] with x hx
    refine ⟨?_, hx⟩
    let U (r : ℝ) := F t r x + B * (t - r) ^ 2
    have hc : ContinuousOn (fun r => F t r x) (Icc s t) :=
      htr.1.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, mem_univ _⟩)
    have hu : AntitoneOn U (Icc s t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun r => -2 * (t - r) * (metricScalarAt (g r) x + B))
        (convex_Icc s t) (hc.add (by fun_prop)) ?_ ?_
      · rw [interior_Icc]
        intro r hr'
        have hrt : r ∈ Ioo s T := ⟨hr'.1, hr'.2.trans (hb j).2⟩
        have hd := heat_slice_dt isOpen_Ioo htr.2.1 hrt x
        have hsum := hd.add ((((hasDerivAt_id' r).const_sub t).pow 2).const_mul B)
        rw [(hid r ⟨hr'.1, hr'.2.le⟩ x).1] at hsum
        apply HasDerivAt.hasDerivWithinAt
        convert hsum using 1
        ring
      rw [interior_Icc]
      intro r hr'
      have hR := (hk r ⟨hr'.1, hr'.2.trans (hb j).2⟩).2.1 x
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hr'.2.le))
        (by linarith)
    have hst' : s ≤ t := (hb j).1.le
    simpa [U, hz] using hu (left_mem_Icc.mpr hst') (right_mem_Icc.mpr hst') hst'
  · filter_upwards [hl] with x hx
    exact hx.comp ht'
  intro r h'
  obtain ⟨_, _, _, hW, K, hK⟩ := hk r h'
  exact ⟨((hi r h').smul_measure ENNReal.ofReal_ne_top).mono_measure hK,
    (Measure.absolutelyContinuous_of_le_smul hK).ae_le hW,
    fun x hx => (hlim r (hr ⟨h'.1.le, h'.2⟩) ⟨x, hx⟩).comp ht'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_trace_action))

end DifferentialGeometry.PDE.RicciFlow
end
