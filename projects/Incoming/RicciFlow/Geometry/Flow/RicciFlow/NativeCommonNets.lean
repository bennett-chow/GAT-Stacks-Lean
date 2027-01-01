/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNetDiameter
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoreSobolev
import RicciFlow.Geometry.Measure.IntrinsicCompletionAE
import RicciFlow.Geometry.Integration.RicciFlow

/-! # Common regular nets from the proper support estimate -/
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
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Finite domination uses a single earlier physical volume.
No uniform upper comparison on the deleted locus is needed. -/
def nativeCommonNetsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G →
  ∀ (a T B q C : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    a < T → 0 ≤ B → 1 < q → 0 < C → Ico a T ⊆ D.regular →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
    IsFiniteMeasure (μ a) → (∀ᵐ x ∂μ a, x ∈ (W : Set M)) →
    (∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    (∀ t ∈ Ioo a T, ∃ b ∈ Ioo t T, nativeOpenLogSlab S W b (b - t)) →
    (∀ x : W, ∃ z : G, j z = x.val) → nativeTerminalMetricLimit S T W h →
    (∀ t ∈ Ioo a T, μ t ≤ ENNReal.ofReal (Real.exp (B * (T - a))) • μ a ∧
      ∀ᵐ x ∂μ t, x ∈ (W : Set M)) ∧ nativeCommonHeatNets S G j T

open UniformSpace
variable {D : RealTimeInterval}

omit [PreconnectedSpace M] in
private lemma regular_volume_bound (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {a T B : ℝ} (hB : 0 ≤ B) (hr : Ico a T ⊆ D.regular)
    (hR : ∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x)
    {t : ℝ} (ht : t ∈ Ioo a T) :
    riemannianVolumeMeasure II M (S.family.metric t) ≤ ENNReal.ofReal (Real.exp (B * (T - a))) •
      riemannianVolumeMeasure II M (S.family.metric a) := by
  rw [riemannianVolumeMeasure_eq_withDensity (S.family.metric a) (S.family.metric t),
    ← withDensity_const]
  refine withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
  let ρ := fun r => riemannianVolumeDensity (S.family.metric a) (S.family.metric r) x
  let w := fun r => Real.exp (B * (T - r))
  let f := fun r => w r * ρ r
  have hf (r : ℝ) (h : r ∈ Icc a t) :
      HasDerivAt f ((-B - S.scalar r x) * w r * ρ r) r := by
    have hd := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS (S.family.metric a)
      (hr (show r ∈ Ico a T from ⟨h.1, h.2.trans_lt ht.2⟩)) x
    have he := (((hasDerivAt_const r T).sub (hasDerivAt_id' r)).const_mul B).exp
    have hd' : HasDerivAt ρ (-S.scalar r x * ρ r) r := hd
    exact (he.mul hd').congr_deriv (by dsimp [w, Pi.sub_apply]; ring)
  have hmono : AntitoneOn f (Icc a t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r h => (hf r h).continuousAt.continuousWithinAt)
      (fun r h => (hf r (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro r h
    rw [(hf r (interior_subset h)).deriv]
    rw [interior_Icc] at h
    have hs : -B ≤ S.scalar r x := hR r ⟨h.1, h.2.trans ht.2⟩ x
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (Real.exp_pos _).le)
      (riemannianVolumeDensity_pos _ _ _).le
  have h := hmono (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
  have hw : 1 ≤ w t := Real.one_le_exp_iff.mpr (mul_nonneg hB (sub_nonneg.mpr ht.2.le))
  refine (le_mul_of_one_le_left (riemannianVolumeDensity_pos _ _ _).le hw).trans ?_
  simpa only [f, w, ρ, riemannianVolumeDensity_self, mul_one] using h

omit [MetricSpace X] [PreconnectedSpace M] [SigmaCompactSpace M] in
private lemma regular_net (S : SolutionOn (I := II) (M := M) D)
    {T : ℝ} {W : TopologicalSpace.Opens M} {h : SmoothRiemannianMetric II W}
    (hm : nativeTerminalMetricLimit S T W h) {G : Set X} {j : G → M}
    (hj : ∀ x : W, ∃ z : G, j z = x.val)
    {K : Set M} (hk : IsCompact K) (hw : K ⊆ W) {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset G, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∃ z ∈ A,
      riemannianEDistOf (S.family.metric t) (j z) x ≤ ENNReal.ofReal r := by
  classical
  choose V hv ht using fun x : K =>
    (native_terminal_upper S T W h hm).1 ⟨x, hw x.property⟩ r hr
  choose z hz using fun x : K => hj ⟨x, hw x.property⟩
  obtain ⟨A, hA⟩ := hk.elim_nhds_subcover' (fun x hx => V ⟨x, hx⟩)
    (fun x hx => hv ⟨x, hx⟩)
  have hf := (eventually_all_finset A (l := 𝓝[<] T)
    (p := fun y t => ∀ u ∈ V y,
      riemannianEDistOf (S.family.metric t) y.val u ≤ ENNReal.ofReal r)).mpr fun y _ => ht y
  refine ⟨A.image z, ?_⟩
  filter_upwards [hf] with t h
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hA hx)
  refine ⟨z y, Finset.mem_image_of_mem _ hy, ?_⟩
  rw [hz]
  exact h y hy x hxy

private lemma common_slice (g : SmoothRiemannianMetric II M)
    [IsFiniteMeasure (riemannianVolumeMeasure II M g)] {S q r : ℝ}
    (hs : 0 < S) (hq : 1 < q) (hr : 0 < r) (hr' : r ≤ 1)
    (χ : ℕ → C^∞⟮II, M; ℝ⟯)
    (hc : ∀ i, HasCompactSupport (χ i)) (hb : ∀ i x, χ i x ∈ Icc 0 1)
    (hl : ∀ᵐ x ∂riemannianVolumeMeasure II M g, Tendsto (fun i => χ i x) atTop (𝓝 1))
    (he : Tendsto (fun i => ∫ x, normGradSqFun g (χ i) x ∂riemannianVolumeMeasure II M g)
      atTop (𝓝 0))
    (hSob : ∀ f : M → ℝ, ContMDiff II 𝓘(ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ (2 * q) ∂riemannianVolumeMeasure II M g) ^ (1 / q) ≤ S *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure II M g) +
          ∫ x, f x ^ 2 ∂riemannianVolumeMeasure II M g))
    {K : Set M}
    (hK : (riemannianVolumeMeasure II M g) Kᶜ < ENNReal.ofReal
      (((5 * S) ^ (-(q / (q - 1))) * (2 : ℝ) ^ (-(2 * q / (q - 1) ^ 2))) *
        r ^ (2 * q / (q - 1)))) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    CompactSpace (Completion M) ∧ ∀ z : Completion M, ∃ x ∈ K, dist z (x : Completion M) < r := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MeasurableSpace (Completion M) := borel _
  let : BorelSpace (Completion M) := ⟨rfl⟩
  obtain ⟨hcomp, _, hvol⟩ := Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    g hs hq (fun i x => χ i x) (fun i => ⟨(χ i).contMDiff, hc i⟩) hb hl he hSob
  refine ⟨hcomp, fun z => ?_⟩
  have h := hvol z r hr hr'
  rw [Measure.map_apply (Completion.continuous_coe M).measurable Metric.isOpen_eball.measurableSet]
    at h
  by_contra! hbad
  refine (not_le_of_gt hK) (h.trans (measure_mono ?_))
  intro x hx hxK
  change edist (x : Completion M) z < ENNReal.ofReal r at hx
  rw [edist_comm, edist_dist] at hx
  exact (not_lt_of_ge (hbad x hxK)) ((ENNReal.ofReal_lt_ofReal_iff hr).mp hx)

variable [CompactSpace X]

/-- Fix the Sobolev constant and a regular compact core before choosing
the moving completion. Its small balls meet the core by noncollapse. -/
theorem native_common_nets (S : SolutionOn (I := II) (M := M) D)
    (G : Set X) (j : G → M) : nativeCommonNetsContract S G j := by
  classical
  intro hS hG a T B q C W h μ ha hB hq hC hr hR hμ hw hs ho hj hm
  let Ω := ENNReal.ofReal (Real.exp (B * (T - a))) • μ a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hd (t : ℝ) (ht : t ∈ Ioo a T) : μ t ≤ Ω ∧ ∀ᵐ x ∂μ t, x ∈ (W : Set M) := by
    refine ⟨regular_volume_bound S hS hB hr hR ht, ?_⟩
    have hac : μ t ≪ μ a := by
      dsimp only [μ]
      rw [riemannianVolumeMeasure_eq_withDensity (S.family.metric a) (S.family.metric t)]
      exact withDensity_absolutelyContinuous _ _
    exact hac.ae_le hw
  refine ⟨hd, ?_⟩
  obtain ⟨L, hL, hl⟩ := native_core_sobolev (E := E) (M := M) q C hq hC
  intro ε hε
  let r := min (ε / 2) 1
  have hrp : 0 < r := lt_min (half_pos hε) zero_lt_one
  let H := ((5 * L) ^ (-(q / (q - 1))) * (2 : ℝ) ^ (-(2 * q / (q - 1) ^ 2))) *
    r ^ (2 * q / (q - 1))
  have hH : 0 < H := by unfold H; positivity
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := (S.family.metric a).toPseudoMetricSpace
  obtain ⟨K, hKW, hK, hsmall⟩ := W.isOpen.measurableSet.exists_isCompact_sdiff_lt
    (μ := Ω) (measure_ne_top Ω _) (ENNReal.ofReal_pos.mpr hH).ne'
  obtain ⟨A, hA⟩ := regular_net S hm hj hK hKW hrp
  obtain ⟨U, hU⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun z : G => Metric.ball (z : X) ε) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr (hG.denseRange_val.exists_dist_lt x hε))
  refine ⟨U ∪ A, ?_, ?_⟩
  · intro x
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hU (mem_univ x))
    exact ⟨z, Finset.mem_union_left _ hz, hx⟩
  filter_upwards [hs, hA, Ioo_mem_nhdsLT ha] with t hst hat ht
  obtain ⟨hdom, hW⟩ := hd t ht
  have : IsFiniteMeasure (μ t) := isFiniteMeasure_of_le Ω hdom
  have hcost : μ t Kᶜ < ENNReal.ofReal H := by
    refine lt_of_le_of_lt ?_ ((hdom _).trans_lt hsmall)
    exact measure_mono_ae (hW.mono fun _ hx hk => ⟨hx, hk⟩)
  obtain ⟨b, hb, hb'⟩ := ho t ht
  obtain ⟨χ, hc, hlim, _, he⟩ := native_open_sequence S W t b hb.1 hb'
  let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
  obtain ⟨hcomp, hmeet⟩ := common_slice (S.family.metric t) hL hq hrp (min_le_right _ _)
    χ (fun i => (hc i).1) (fun i => (hc i).2.2) (hW.mono hlim) he (hl _ hst) hcost
  refine ⟨hcomp, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hmeet x
  obtain ⟨z, hz, hzy⟩ := hat y hy
  have hyz : dist (y : Completion M) (j z : Completion M) ≤ r := by
    rw [dist_comm, dist_edist, Completion.edist_eq, (S.family.metric t).toPseudoMetricSpace_edist]
    exact ENNReal.toReal_le_of_le_ofReal hrp.le hzy
  refine ⟨z, Finset.mem_union_right _ hz, (dist_triangle x (y : Completion M) _).trans_lt ?_⟩
  exact (add_lt_add_of_lt_of_le hxy hyz).trans_le
    ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (add_halves ε))

end DifferentialGeometry.PDE.RicciFlow
end
