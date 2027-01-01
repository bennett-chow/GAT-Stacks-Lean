/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartDistance
import OriginalPatchSumSources

/-! # The marked heat limit from a geometric atlas -/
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

section Patches
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
variable [IsManifold 𝓘(ℝ, V) ∞ W] [RegularSpace W] [PreconnectedSpace W]
variable {R : Type*} [MetricSpace R] [MeasurableSpace R]

/-- Geometric inputs for one chart. The weight, inverse, analytic
locus and local potential refer to the same coordinates. -/
def nativeGeometricPatch {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (ρ : Measure E)
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (j : W → R) (ν : Measure W) (Z : Set R)
    (w : R → ℝ) (χ : R → E) (F : E → W) (S : Set E) : Prop :=
  ∃ (y : E) (s A : ℝ) (f : E → ℂ) (v : E → ℝ), 0 < s ∧ Measurable v ∧
    AnalyticOnNhd ℂ f (Metric.closedBall y s) ∧ (∃ p ∈ Metric.ball y s, f p ≠ 0) ∧
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    S = {x | x ∈ B ∧ f x ≠ 0} ∧
    (∃ M : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) ∧
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ U) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) ∧
    let H := fun x d =>
      let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
      h.inner (F x) Y Y
    (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
      ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
               H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) ∧
    ∃ (K P : Set E) (a J δ : ℝ),
      Measurable w ∧ Measurable χ ∧ 0 < δ ∧ 0 ≤ J ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      MeasurableSet K ∧ (∀ z ∈ K, dist z y + δ < s) ∧ (∀ x, w x ≠ 0 → χ x ∈ K) ∧
      IsCompact P ∧ (∀ p ∈ P, p ∈ K ∧ v p = a ∧ UpperSemicontinuousAt v p) ∧
      (∀ x, ∀ p ∈ Z, dist x p ≤ δ → |w x - w p| ≤ J * dist x p ∧
        (w x ≠ 0 → χ p ∈ P ∧ dist (χ x) (χ p) ≤ J * dist x p)) ∧
      (∀ᵐ x ∂ν, w (j x) ≠ 0 → χ (j x) ∈ S ∧ F (χ (j x)) = x) ∧
      (ν.withDensity (fun x => ENNReal.ofReal (w (j x)))).map (χ ∘ j) ≤
        ENNReal.ofReal J • ρ.restrict K

/-- Fix the charts before the completion pole. The mixed tests
use the actual sum of the translated distance averages. -/
def nativeMetricAtlas [BorelSpace R] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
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
      nativeFiberGreen (fun r (x : Z) => ∑ i, w i x *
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
from the geometric patch data and mixed Green tests. -/
def nativeAtlasMarkedHeatContract {D : RealTimeInterval}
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
      (∀ y, nativeMetricAtlas h i ρ {b | f b = y}) →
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

private theorem atlas_averages {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
    [IsManifold 𝓘(ℝ, V) ∞ W] [RegularSpace W] [PreconnectedSpace W]
    {R : Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (j : W → R) (ν : Measure W) (Z : Set R)
    (hj : Measurable j) (ha : nativeMetricAtlas h j ν Z) :
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    ∀ [CompactSpace (Completion W)] (z : Completion W),
      nativeFiberAverages j ν (fun x => dist z (x : Completion W)) Z := by
  intro pm
  obtain ⟨m, ρ, N, n, w, χ, F, S, hρ, hN, hn, hw, hp, hg⟩ := ha
  obtain ⟨law, C, L, hlaw, ht⟩ := native_metric_patch ρ
  intro hcomp z
  let u := fun i => (S i).indicator (fun x => dist z (F i x : Completion W))
  let T := fun i (r : ℝ) x => ∫ b, u i (χ i x + r • b) ∂law
  refine native_patch_averages j ν _ Z N n w T hN hn hw ?_ (hg law C L hlaw z)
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
theorem native_atlas_marked_heat {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeAtlasMarkedHeatContract S := by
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
  exact atlas_averages h i ρ _ hmeas (hatlas (mark z)) z

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_atlas_marked_heat))

end DifferentialGeometry.PDE.RicciFlow
end
