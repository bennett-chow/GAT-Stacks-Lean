/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarked
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlength

/-! # The compact case with a linear marked estimate -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- The prescribed point map is implemented by homeomorphisms at late
clocks. The quantitative estimate concerns distances and GH distance. -/
def nativeDiscPointRate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (p : Y → X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T,
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
    let Z := Completion Y
    letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
    ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
    ∃ m : Z ≃ₜ X, (∀ x : Y, m x = p x) ∧
      (∀ a b, |dist a b - dist (m a) (m b)| ≤ C * (T - t)) ∧
      ghDist Z X ≤ C * (T - t) / 2

/-- No equation or curvature bounds are needed once the actual chart
limit is available. The heat gap uses the same terminal identification. -/
def nativeDiscMarkingPointmarkedcurveContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    0 < T → nativeDiscPointLimit g h T →
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let X := Completion Y
    let j := fun x : Y => (x : X)
    ∃ _ : CompactSpace X, ∃ _ : Nonempty X, nativeDiscPointRate g T j ∧
      ∀ {N : Type*} [TopologicalSpace N] (q : Y → N) (G : ℝ → N → N → ℝ),
        nativeDiscMarkedLimit j q T G →
        ∃ e : X ≃ₜ N, (∀ x, e (j x) = q x) ∧
          (∀ u : X → N, Continuous u → (∀ x, u (j x) = q x) → u = e) ∧
          nativeDiscPointJoint g T q e G

open private length_error from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlength
open private distortion_peak from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistortion

private lemma compact_mark {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] [T2Space Y] :
    ∃ f : Y ≃ₜ Completion Y, ∀ x : Y, f x = x := by
  have hc := Completion.continuous_coe Y
  have hs : Function.Surjective ((↑) : Y → Completion Y) := by
    intro x
    have hx : x ∈ closure (range ((↑) : Y → Completion Y)) := Completion.denseRange_coe x
    rw [(isCompact_range hc).isClosed.closure_eq] at hx
    exact hx
  let f := Equiv.ofBijective ((↑) : Y → Completion Y) ⟨Completion.coe_injective Y, hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := f) hc, fun _ => rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  [T2Space Y] [ConnectedSpace Y] {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

private lemma compact_lift [CompactSpace Y] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (T : ℝ) (p : Y → X) (j : Y ≃ₜ X) (hj : ∀ x, j x = p x)
    (C : ℝ) (hc : 0 ≤ C)
    (hr : ∀ᶠ t in 𝓝[<] T, ∀ x y : Y,
      |(riemannianEDistOf (g t) x y).toReal - dist (p x) (p y)| ≤ C * (T - t)) :
    nativeDiscPointRate g T p := by
  refine ⟨C, hc, ?_⟩
  filter_upwards [hr] with t ht
  let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
  let Z := Completion Y
  let : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
  obtain ⟨f, hf⟩ := compact_mark (Y := Y)
  let m := f.symm.trans j
  have he (x : Y) : m x = p x := by
    rw [← hf, Homeomorph.trans_apply, f.symm_apply_apply, hj]
  have : CompactSpace Z := f.compactSpace
  have hbound (a b : Z) : |dist a b - dist (m a) (m b)| ≤ C * (T - t) := by
    obtain ⟨x, rfl⟩ := f.surjective a
    obtain ⟨y, rfl⟩ := f.surjective b
    rw [hf, hf, he, he, dist_edist (x : Z), Completion.edist_eq]
    exact ht x y
  exact ⟨this, m, he, hbound, ghDist_le_of_surjective_distortion m.surjective hbound⟩

private lemma compact_distortion (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (T : ℝ) (p : Y → X) (hr : nativeDiscPointRate g T p) :
    nativeDiscPointDistortion g T p := by
  obtain ⟨C, _, hC⟩ := hr
  have hl : Tendsto (fun t => C * (T - t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((show ContinuousAt (fun t => C * (T - t)) T by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T)))
  intro ε hε
  filter_upwards [hC, hl.eventually (gt_mem_nhds hε)] with t ht hlt
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
  let : Nonempty (Completion Y) := Nonempty.map (fun y : Y => (y : Completion Y)) inferInstance
  obtain ⟨hc, m, hm, hb, _⟩ := ht
  refine ⟨hc, m, m.continuous, hm, m.surjective, ?_, ?_⟩
  · intro u hu hp
    exact Completion.denseRange_coe.equalizer hu m.continuous
      (funext fun x => (hp x).trans (hm x).symm)
  exact distortion_peak m m.continuous m.surjective ε fun a b => (hb a b).trans_lt hlt

/-- Pass the compact chart rate to distances before identifying the heat
marking. The extension sends every point to its original terminal copy. -/
theorem native_disc_marking_pointmarkedcurve : nativeDiscMarkingPointmarkedcurveContract := by
  intro E _ _ _ M _ _ _ _ _ _ g h T ht hlim
  obtain ⟨σ, hσ⟩ := exists_between ht
  obtain ⟨⟨B, hb, hB⟩, _⟩ := native_disc_tensor_limit g h σ T hσ.2
    (fun x V hc hv => (hlim.2 x).2 V hc hv σ hσ) univ isCompact_univ
  let : PseudoMetricSpace M := h.toPseudoMetricSpace
  let Z := Completion M
  let p := fun x : M => (x : Z)
  obtain ⟨f, hf⟩ := compact_mark (Y := M)
  have hz : CompactSpace Z := f.compactSpace
  have hn : Nonempty Z := Nonempty.map p inferInstance
  let L := Metric.diam (univ : Set M)
  have hl : 0 ≤ L := Metric.diam_nonneg
  have hrate : nativeDiscPointRate g T p := by
    refine compact_lift g T p f hf (L * B) (mul_nonneg hl hb) ?_
    have ht' : Tendsto (fun t => B * (T - t)) (𝓝[<] T) (𝓝 0) := by
      simpa using ((show ContinuousAt (fun t => B * (T - t)) T by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio T)))
    filter_upwards [Ioo_mem_nhdsLT hσ.2, ht'.eventually (gt_mem_nhds zero_lt_one)]
      with t hst hsmall
    intro x y
    have hp := mul_nonneg hb (sub_nonneg.mpr hst.2.le)
    have hd : (riemannianEDistOf h x y).toReal ≤ L :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
    rw [dist_edist (p x), Completion.edist_eq]
    refine (length_error h (g t) _ hp hsmall (hB t ⟨hst.1.le, hst.2⟩) x y).trans ?_
    rw [mul_assoc L, mul_comm L]
    exact mul_le_mul_of_nonneg_left hd hp
  refine ⟨hz, hn, hrate, ?_⟩
  intro N _ q G hG
  refine native_disc_marking_pointmarked p q g T q G hG ?_
  intro e he
  have hes : e.symm ∘ q = p := funext fun x =>
    (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  rw [hes]
  exact compact_distortion g T p hrate

end DifferentialGeometry.PDE.RicciFlow
end
