/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiniteTransfer
import OriginalDensityFloorSources

/-! # The marked heat limit from ordinary projective tests -/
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
open UniformSpace
universe uV uW

/-- Each fiber has finitely many points or closures of pieces.
All constants here are local to a single piece. Only the product
of the overlap error and the logarithmic cost has to vanish. -/
def nativeProjectivePieces {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (W : ℝ → X → ℝ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Set X), (∀ a, ∃ i, a ∈ closure (S i)) ∧
    ∀ i, (∃ x, S i = {x}) ∨
      ∃ (μ : Measure X) (n : ℕ) (c D L C J : ℝ) (α : ℝ → ℝ),
        IsFiniteMeasure μ ∧ 0 < c ∧ 0 < D ∧ 0 < L ∧ 0 ≤ C ∧ 0 ≤ J ∧
        Tendsto (fun r => α r * (-2 * Real.log (r ^ 2))) (𝓝[>] 0) (𝓝 0) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ o ∈ closure (S i),
          let t := r ^ 2
          let d := 2 * (n + 1)
          (∀ᶠ y in 𝓝[S i] o, nativeLogarithmicTest (μ.restrict (Metric.ball o t))
            d c D (L / t ^ d) (fun _ => 1) y) ∧
          nativeProjectiveTest μ o n C t (W r) (α r) J

section Patches
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
variable [IsManifold 𝓘(ℝ, V) ∞ W] [RegularSpace W] [PreconnectedSpace W]
variable {R : Type*} [MetricSpace R] [MeasurableSpace R]

/-- Fix the charts before the completion pole. The projective tests
use the actual sum of the translated distance averages. -/
def nativeProjectiveAtlas [BorelSpace R] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
    (j : W → R) (ν : Measure W) (Z : Set R) : Prop :=
  let : PseudoMetricSpace W := h.toPseudoMetricSpace
  ∃ m : ℕ, let E := EuclideanSpace ℂ (Fin m)
  ∃ (ρ : Measure E) (N : Set R) (n : ℕ)
    (w : Fin n → R → ℝ) (χ : Fin n → R → E) (F : Fin n → E → W) (S : Fin n → Set E),
    Measure.IsAddHaarMeasure ρ ∧ MeasurableSet N ∧ (∀ p ∈ Z, N ∈ 𝓝 p) ∧
    (∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) ∧
    (∀ i, nativeGeometricPatch ρ h j (ν.restrict (j ⁻¹' N)) Z (w i) (χ i) (F i) (S i)) ∧
    ∀ (law : Measure E) (C L : ℝ), nativeSpatialLaw.{0, uV, uW} ρ law C L →
      ∀ z : Completion W,
      let u := fun i => (S i).indicator (fun x => dist z (F i x : Completion W))
      nativeProjectivePieces (fun r (x : Z) => ∑ i, w i x *
        ∫ b, u i (χ i x + r • b) ∂law)

end Patches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Marked limit with the chart observations constructed directly
from the geometric patch data and projective tests. -/
def nativeProjectiveMarkedHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B q C : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (φ v : ℝ → C^∞⟮II, M; ℝ⟯) (ψ : M → ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    α < a → a < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s b : ℝ, α < s → s < b → b < T →
      slabLogLaplacian S s (b - s) ∧
      (∃ L : C^∞⟮II, M; ℝ⟯, exceptionalSlabBounds S s (b - s) L) ∧
      ∃ (W : TopologicalSpace.Opens M) (L : M → ℝ) (A V : ℝ),
        nativeProperLog (E := E) W L ∧ 0 ≤ A ∧
        (∀ t ∈ Icc s b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧
          ∀ x ∈ (W : Set M),
            laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) L x ≤ A) ∧
        (∀ᵐ r ∂volume.restrict (Ioo 0 (b - s)),
          (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian (S.family.metric (s + r)) L x Y Y) ∧
          (∀ᵐ x ∂μ (s + r), x ∈ (W : Set M)))) →
    1 < q → 0 < C → (∀ᵐ y ∂μ a, y ∈ (W : Set M)) →
    (∀ t ∈ Ioo a T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    ∀ [PreconnectedSpace W],
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    let X := Completion W
    let ι : W → X := fun x => x
    let G := Set.range ι
    ∀ {R Y : Type*} [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]
        [MetricSpace Y] [CompleteSpace Y] (j₀ : M → R) (f : R → Y) (L : ℝ≥0)
        (η : Measure R) [IsFiniteMeasure η] (p q' : ℝ) (H : R → ℝ),
      let i := fun x : W => j₀ x
      let ρ := η.comap i
      MeasurableEmbedding j₀ → p.HolderConjugate q' → (∀ x, 0 ≤ H x) →
      MemLp H (ENNReal.ofReal p) η →
      Measure.map j₀ (μ a) = η.withDensity (fun x => ENNReal.ofReal (H x)) →
      Continuous f → LipschitzWith L (f ∘ i) → DenseRange (f ∘ i) →
      (∀ y, nativeMarkedGraphCharts f y) → (∀ y, IsPreconnected {b | f b = y}) →
      (∀ y, nativeProjectiveAtlas h i ρ {b | f b = y}) →
      ∃ hc : CompactSpace X, let : CompactSpace X := hc
      ∃ j : G → M, (∀ x : W, j ⟨ι x, x, rfl⟩ = x.val) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧
      let K := fun r => K₀ / (T - r) ^ (q / (q - 1))
      ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
          (k : ∀ r, X → Lp ℝ 2 (μ r)),
        (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
          CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
          nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
          (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
          ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
        (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
          nativeFixedPoleHeat a T ν P ∧
            ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
              ∀ f : M → ℝ, Integrable f (μ r) →
                Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z) ∧
        let V := fun s => {g : X → ℝ | ∃ u : M →ᵇ ℝ,
          (∀ x y, edist (u x) (u y) ≤ riemannianEDistOf (S.family.metric s) x y) ∧
          (fun z => ∫ x, u x ∂nativeRowMeasure (μ s) (k s z)) = g}
        TendstoUniformly (fun t (w : X × X) => nativeHeatGap (V t) w.1 w.2)
          (fun w => dist w.1 w.2) (𝓝[<] T) ∧
        ∃ e : X ≃ₜ Y, LipschitzWith L e ∧ (∀ x : W, e (ι x) = f (i x)) ∧
          (∀ mark : X → Y, Continuous mark → (∀ x : W, mark (ι x) = f (i x)) → mark = e) ∧
          let U := fun t => (fun g : X → ℝ => g ∘ e.symm) '' V t
          let D₀ := fun y z => dist (e.symm y) (e.symm z)
          (∀ t y z, nativeHeatGap (U t) y z = nativeHeatGap (V t) (e.symm y) (e.symm z)) ∧
          TendstoUniformly (fun t (w : Y × Y) => nativeHeatGap (U t) w.1 w.2)
            (fun w => D₀ w.1 w.2) (𝓝[<] T) ∧
          ∀ δ : Y → Y → ℝ,
            (∀ y z, Tendsto (fun t => nativeHeatGap (U t) y z) (𝓝[<] T) (𝓝 (δ y z))) →
            D₀ = δ

private theorem pieces_transfer {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (W : ℝ → X → ℝ)
    (hw : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (W r)) (hp : nativeProjectivePieces W) :
    nativeLocalTransfer W univ := by
  obtain ⟨m, S, hcov, hs⟩ := hp
  refine native_finite_transfer W m (fun i => closure (S i)) hcov ?_
  intro i
  rcases hs i with ⟨x, hx⟩ | ⟨μ, n, c, D, L, C, J, α, hμ, hc, hD, hL, hC, hJ, hl, hg⟩
  · rw [hx, closure_singleton]
    refine ⟨Measure.dirac x, 1, fun _ => 0, inferInstance, zero_lt_one, tendsto_const_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    refine ⟨le_rfl, ?_⟩
    rintro y (rfl : y = x)
    refine ⟨Measure.dirac y, Measure.dirac y, inferInstance, le_rfl, ?_, ?_⟩
    · rw [Measure.real, Measure.dirac_apply_of_mem (Metric.mem_ball_self (sq_pos_of_pos hr)),
        ENNReal.toReal_one]
    intro ψ B _ _ _
    simp
  let b := c * D * (1 / (1 + C) ^ (n + 2)) / (2 * L)
  let M := J * ((n + 1 : ℝ) * μ.real univ)
  let h := fun r => Real.sqrt (4 * (α r * (-2 * Real.log (r ^ 2))) * M * μ.real univ)
  have ht : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa [h] using (((hl.const_mul 4).mul_const M).mul_const (μ.real univ)).sqrt
  refine ⟨μ, b, h, hμ, by unfold b; positivity, ht, ?_⟩
  filter_upwards [hg, hw, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hw' hr0 hr1
  change 0 < r at hr0
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro o ho
  obtain ⟨hlog, htest⟩ := hr.2 o ho
  obtain ⟨ν, hν, _, hmass, he⟩ := native_projective_concentration μ (S i) o ho n c D L C
    (r ^ 2) hc hD hL hC (sq_pos_of_pos hr0) (pow_le_one₀ hr0.le hr1.le) hlog (W r)
    (α r) J hw' hr.1 hJ htest
  exact ⟨ν, μ, hν, le_rfl, hmass, he⟩

private theorem projective_averages {G R : Type*} [MeasurableSpace G] [MetricSpace R]
    [MeasurableSpace R] [BorelSpace R] (j : G → R) (ρ : Measure G) (d : G → ℝ)
    (F N : Set R) (n : ℕ) (w : Fin n → R → ℝ) (T : Fin n → ℝ → R → ℝ)
    (hF : IsCompact F) (hN : MeasurableSet N) (hn : ∀ p ∈ F, N ∈ 𝓝 p)
    (hw : ∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1)
    (hp : ∀ i, nativePatchEstimates j (ρ.restrict (j ⁻¹' N)) d F (w i) (T i))
    (hg : nativeProjectivePieces (fun r (x : F) => ∑ i, w i x * T i r x)) :
    nativeFiberAverages j ρ d F := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let W := fun r x => ∑ i, w i x * T i r x
  obtain ⟨C, e, U, hC, he, hsum⟩ := native_patch_sum j ρ d F N n w T hw hp
  obtain ⟨ν, b, h, hν, hb, ht, hh⟩ := pieces_transfer (fun r (x : F) => W r x)
    (hsum.mono fun _ hr => continuousOn_iff_continuous_domRestrict.mp hr.2.1) hg
  refine ⟨N, W, ν, b, C, e, h, hN, hn, hν, hb, hC, he, ht, ?_⟩
  filter_upwards [hsum, hh] with r hr hh'
  obtain ⟨hm, hc, hlip, hpart, hi, hbnd, hj⟩ := hr
  refine ⟨hm, hc, hlip, ?_, n, w, U, hpart, hi, hbnd, hj⟩
  intro a
  obtain ⟨μ, σ, hμ, hσ, hmass, hbound⟩ := hh'.2 a (mem_univ _)
  refine ⟨μ, σ, hμ, hσ, hmass, ?_⟩
  intro ψ D hψ hD _ hd
  exact sub_le_iff_le_add'.mp (abs_le.mp (hbound ψ D hψ hD hd)).2

private theorem atlas_averages {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
    [IsManifold 𝓘(ℝ, V) ∞ W] [RegularSpace W] [PreconnectedSpace W]
    {R : Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (j : W → R) (ν : Measure W) (Z : Set R)
    (hZ : IsCompact Z) (hj : Measurable j) (ha : nativeProjectiveAtlas h j ν Z) :
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    ∀ [CompactSpace (Completion W)] (z : Completion W),
      nativeFiberAverages j ν (fun x => dist z (x : Completion W)) Z := by
  intro pm
  obtain ⟨m, ρ, N, n, w, χ, F, S, hρ, hN, hn, hw, hp, hg⟩ := ha
  obtain ⟨law, C, L, hlaw, ht⟩ := native_metric_patch ρ
  intro hcomp z
  let u := fun i => (S i).indicator (fun x => dist z (F i x : Completion W))
  let T := fun i (r : ℝ) x => ∫ b, u i (χ i x + r • b) ∂law
  refine projective_averages j ν _ Z N n w T hZ hN hn hw ?_ (hg law C L hlaw z)
  intro i
  obtain ⟨y, s, A, f, v, hs, hv, hf, h0, hS, hb, hc, hF, K, P, a, J, δ, hw', hχ,
    hδ, hJ, hweight, hK, hk, hact, hP, hlevel, hnear, he, hdom⟩ := hp i
  have ho : IsOpen (S i) := by
    rw [hS]
    exact (hf.continuousOn.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball isClosed_singleton.isOpen_compl
  have hcont : ContinuousOn (F i) (S i) :=
    fun x hx => (hF x hx).1.continuousAt.continuousWithinAt
  obtain ⟨hu, ⟨M, hM, hm⟩, hu'⟩ := native_chart_distance (S i) (F i) ho hcont z
  refine ht y s A f v hs hv hf h0 hb hc h (F i) ?_ z (u i) hu ?_ j
    (ν.restrict (j ⁻¹' N)) Z (w i) (χ i) K P a J δ M hj hw' hχ hδ hJ hM hm
    hweight hK hk hact hP hlevel hnear ?_ hdom
  · exact fun x hx => hF x (hS.symm ▸ hx)
  · exact fun x hx => hu' x (hS.symm ▸ hx)
  · filter_upwards [he] with x hx hne
    exact ⟨hS.subset (hx hne).1, (hx hne).2⟩

/-- The earlier sharp geometry supplies compactness on this
completion before any marking or chart comparison. -/
theorem native_projective_marked_heat {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProjectiveMarkedHeatContract S := by
  intro hS α a T B q C W h φ v ψ μ hα ha hB hφ hR hlog hq hC hw hs ho hh hm hψ hp
    lc pm X ι G R Y _ _ _ _ _ _ j₀ f L η _ p q' H i ρ hj hpq hH hi hmap hf hl hd
    hgraph hconn hatlas
  have hcomp : CompactSpace X :=
    (native_sharp_geometry S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
      hs ho hh hm hψ).choose
  have hmeas : Measurable i :=
    hj.measurable.comp W.isOpenEmbedding'.measurableEmbedding.measurable
  refine native_graph_marked_heat S hS α a T B q C W h φ v ψ hα ha hB hφ hR hlog hq hC hw
    hs ho hh hm hψ j₀ f L η p q' H hj hpq hH hi hmap hf hl hd hgraph hconn ?_
  intro mark _ _ z
  exact atlas_averages h i ρ _ (isClosed_eq hf continuous_const).isCompact hmeas
    (hatlas (mark z)) z

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projective_marked_heat))

end DifferentialGeometry.PDE.RicciFlow
end
