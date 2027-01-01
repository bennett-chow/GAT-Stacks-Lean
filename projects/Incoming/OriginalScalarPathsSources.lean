/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import OriginalRegularHeatLimitSources

/-! # Coherent physical rows for the same scalar paths -/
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

/-- One family for every source and pole. The only comparison between
the two limiting distances on input is contraction of the projection. -/
def nativeCoherentHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → LipschitzWith 1 p →
    ∀ (α a T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    α < a → a < T → nativeVarianceGeometry S α T → nativeScalarSmoothing S a T A K →
    (∀ y, j y ∈ (W : Set M)) → nativeTerminalMetricLimit S T W h →
    (∀ x y : G, Tendsto (fun r => riemannianEDistOf (S.family.metric r) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
        (k : ∀ r, X → Lp ℝ 2 (μ r)),
      (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
        CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
        nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
        (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
        ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
      ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
        nativeFixedPoleHeat a T ν P ∧
          ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
            ∀ f : M → ℝ, Integrable f (μ r) →
              Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z

local notation "II" => 𝓘(ℝ, E)
variable {D : RealTimeInterval}

private lemma proper_clock (S : SolutionOn (I := II) (M := M) D)
    {α s T : ℝ} (hg : nativeVarianceGeometry S α T) (hα : α < s) (hs : s < T) :
    s ∈ D.regular ∧ nativeVarianceGeometry S s T ∧
      CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
      IsFiniteMeasure (riemannianVolumeMeasure II M (S.family.metric s)) ∧
      ∀ b ∈ Ioo s T, nativeForcingSlab S s b T := by
  obtain ⟨d, hαd, hds⟩ := exists_between hα
  obtain ⟨c, hsc, hct⟩ := exists_between hs
  have hl := (hg.2 d c hαd (hds.trans hsc) hct).1
  obtain ⟨_, _, _, _, _, _, hv, _⟩ := hl.2.2
  refine ⟨hg.1 ⟨hα, hs⟩, ⟨fun r hr => hg.1 ⟨hα.trans hr.1, hr.2⟩,
    fun r b hr => hg.2 r b (hα.trans hr)⟩, hl.1 s ⟨hds, hsc⟩, (hv s ⟨hds.le, hsc.le⟩).1,
    fun b hb => ⟨fun r hr => hg.1 ⟨hα.trans_le hr.1, hr.2⟩, ?_⟩⟩
  intro v hv'
  obtain ⟨w, hbw, hwt⟩ := exists_between hb.2
  have hαv := hα.trans_le hv'.1
  obtain ⟨K, hK, hcurv⟩ := (hg.2 v w hαv (hv'.2.trans hbw) hwt).2.2.2
  exact ⟨(hg.2 v b hαv hv'.2 hb.2).2.1, K, hK,
    fun r hr => hcurv r ⟨hr.1, hr.2.trans_lt hbw⟩⟩

/-- Select the proper paths first. Their regular limits then determine
the unique family of classes used for both comparison and forcing. -/
theorem native_coherent_heat (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) :
    nativeCoherentHeatContract S G j p := by
  classical
  intro hS hG hp α a T W h A K hα hat hg hsm hj hm hd μ
  have hc (s) (hs : s ∈ Ico a T) := proper_clock S hg (hα.trans_le hs.1) hs.2
  have hsl := fun s hs => (hc s hs).2.2.2.2
  have hμ : ∀ s ∈ Ico a T, IsFiniteMeasure (μ s) := fun s hs => (hc s hs).2.2.2.1
  have hK : ∀ᶠ r in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric r) := by
    filter_upwards [Ioo_mem_nhdsLT hat] with r hr
    exact (hc r ⟨hr.1.le, hr.2⟩).2.2.1
  obtain ⟨P, hP⟩ := native_scalar_paths S hS a T A K hsl hsm
  obtain ⟨hforce, hcomp, hlin⟩ := native_proper_heat_operators S a T P hS hsl
    (fun s hs f => (hP s hs f).1)
  have one : ∀ s ∈ Ico a T, ∃ F : G → (M →ᵇ ℝ) → ℝ,
      (∀ y f, Tendsto (fun r => P s r f (j y)) (𝓝[<] T) (𝓝 (F y f))) ∧
      (∃! k, nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) F k) ∧
      ∀ k, nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) F k →
        nativeRegularClock S G j s T k := by
    intro s hs
    have hv := (hc s hs).2.1
    choose! L he h1 hpos hb using hlin s hs
    choose u hu he' hui using fun f => (hP s hs f).2.2
    have hL : ∀ r ∈ Ioo s T, ∀ x, nativeHeatFunctional (μ s) (A s r) (L r x) := by
      intro r hr x
      have hr' : r ∈ Ico s T := ⟨hr.1.le, hr.2⟩
      refine ⟨h1 r hr' x, fun f hf => ⟨hpos r hr' x f hf, ?_⟩⟩
      rw [he r hr' x f]
      exact (hP s hs f).2.1 hf r hr x
    have huL (f) (r) (hr : r ∈ Ioo s T) (x) : u f r x = L r x f :=
      (he' f r hr x).trans (he r ⟨hr.1.le, hr.2⟩ x f).symm
    have limits (y : G) (f : M →ᵇ ℝ) :
        ∃ l, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 l) := by
      refine native_regular_heat_limit S hS s T W h hs.2 hv hK hm (u f) (hu f)
        ‖f‖ (norm_nonneg f) ?_ ⟨j y, hj y⟩
      intro r hr x
      rw [huL f r hr x]
      exact hb r ⟨hr.1.le, hr.2⟩ x f
    choose F hF using limits
    refine ⟨F, ?_, ?_, ?_⟩
    · intro y f
      apply (hF y f).congr'
      filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
      exact he' f r hr (j y)
    · refine native_regular_to_rows S j (Subtype.val : G → X) hS hG.denseRange_val
        s T hs.2 hv (hμ s hs) (A s) (K s) (hsm s hs).1 (hsm s hs).2.1 ?_
        L u hL hu huL F hF
      intro x y
      let d r := riemannianEDistOf (S.family.metric r) (j x) (j y)
      refine ⟨fun r => (d r).toReal, dist (p x) (p y), ?_, ?_, ?_⟩
      · rw [dist_edist]
        exact (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hd x y)
      · simpa using hp.dist_le_mul x.val y.val
      · filter_upwards [(hd x y).eventually (gt_mem_nhds (edist_lt_top _ _))] with r hr
        exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hr.ne).symm.le⟩
    · intro k hk
      exact ⟨hs.2, (hc s hs).1, hv, fun b h' => (hsl s hs b h').2 s ⟨le_rfl, h'.1⟩,
        hμ s hs, A s, L, u, fun r hr => ⟨(hsm s hs).2.1 r hr, hL r hr⟩, hu, huL,
        fun f _ => hui f, F, K s, hF, hk⟩
  choose! F hlim hk hclock using one
  obtain ⟨k, hrow, hall⟩ := native_terminal_clock_rows S j (Subtype.val : G → X)
    hG.denseRange_val a T hat hμ K F P hk hlim hcomp
  exact ⟨P, F, k, fun s hs =>
    ⟨hclock s hs (k s) (hrow s hs), (hc s hs).2.2.1, hrow s hs, hlim s hs,
      fun b hb => ⟨hsl s hs b hb, hforce s hs b hb⟩⟩, hall⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_coherent_heat))

end DifferentialGeometry.PDE.RicciFlow
end
