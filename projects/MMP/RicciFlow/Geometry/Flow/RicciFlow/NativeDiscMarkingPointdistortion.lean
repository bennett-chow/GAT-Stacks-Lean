/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzerodim
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndGH
import RicciFlow.Topology.MetricSpace.GromovHausdorff
import RicciFlow.Topology.MetricSpace.Bounded

/-! # Uniform distortion with the prescribed proper markings -/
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

/-- The actual marking extends uniquely to each late proper completion.
The same attained supremum controls both GH distance and every fiber. -/
def nativeDiscPointDistortion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (p : Y → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
    let Z := Completion Y
    letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
    ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
    ∃ m : Z → X, Continuous m ∧ (∀ x : Y, m x = p x) ∧ Function.Surjective m ∧
      (∀ u : Z → X, Continuous u → (∀ x : Y, u x = p x) → u = m) ∧
      let err := fun a b => |dist a b - dist (m a) (m b)|
      let E := sSup {r : ℝ | ∃ a b, err a b = r}
      (∃ a b, E = err a b) ∧ E < ε ∧ (∀ a b, err a b ≤ E) ∧
        ghDist Z X ≤ E / 2 ∧ ∀ x, Metric.diam (m ⁻¹' {x}) ≤ E

/-- Use one common regular net at a time with the same inverse marking.
Only convergence of regular pairs and late horizontal control are used. -/
def nativeDiscMarkingPointdistortionContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    {X A : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace A]
    (G : Set X) (j : G → Y) (T L : ℝ) (e : X ≃ₜ A) (P : Y → A),
    Dense G → nativeCommonHeatNets flow G j T →
    (∀ z, P (j z) = e z.val) →
    (∀ᶠ t in 𝓝[<] T, ∀ x y, edist (P x) (P y) ≤
      ENNReal.ofReal L * riemannianEDistOf (flow.family.metric t) x y) →
    (∀ x y : G, Tendsto (fun t => riemannianEDistOf (flow.family.metric t) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist x.val y.val))) →
    nativeDiscPointDistortion flow.family.metric T (e.symm ∘ P)

private lemma distortion_peak {Z X : Type*} [MetricSpace Z] [MetricSpace X]
    [CompactSpace Z] [CompactSpace X] [Nonempty Z] [Nonempty X]
    (m : Z → X) (hc : Continuous m) (hs : Function.Surjective m)
    (ε : ℝ) (h : ∀ a b, |dist a b - dist (m a) (m b)| < ε) :
    let err := fun a b => |dist a b - dist (m a) (m b)|
    let E := sSup {r : ℝ | ∃ a b, err a b = r}
    (∃ a b, E = err a b) ∧ E < ε ∧ (∀ a b, err a b ≤ E) ∧
      ghDist Z X ≤ E / 2 ∧ ∀ x, Metric.diam (m ⁻¹' {x}) ≤ E := by
  intro err E
  have he : Continuous (fun z : Z × Z => err z.1 z.2) :=
    ((continuous_fst.dist continuous_snd).sub
      ((hc.comp continuous_fst).dist (hc.comp continuous_snd))).abs
  obtain ⟨⟨a, b⟩, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty he.continuousOn
  have hh : IsGreatest {r : ℝ | ∃ x y, err x y = r} (err a b) := by
    refine ⟨⟨a, b, rfl⟩, ?_⟩
    rintro _ ⟨x, y, rfl⟩
    exact hm (mem_univ (x, y))
  have heq : E = err a b := hh.csSup_eq
  have hu (x y) : err x y ≤ E := (hh.2 ⟨x, y, rfl⟩).trans_eq heq.symm
  refine ⟨⟨a, b, heq⟩, heq.trans_lt (h a b), hu, ghDist_le_of_surjective_distortion hs hu, ?_⟩
  exact Metric.diam_fiber_le_of_dist_le_add ((abs_nonneg _).trans_eq heq.symm)
    fun x y => sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hu x y))

private lemma distortion_net {Z X A : Type*} [MetricSpace Z] [MetricSpace X] [MetricSpace A]
    {G : Set X} (S : Finset G) (j : G → Z) (e : X ≃ₜ A) (P : Z → A)
    (ε η r : ℝ) (hr : r < η) (hη : 5 * η < ε)
    (hn : ∀ x, ∃ z ∈ S, dist x (j z) < r)
    (hp : ∀ z, P (j z) = e z.val)
    (hu : ∀ x y, dist x y < r → dist (e.symm (P x)) (e.symm (P y)) < η)
    (hd : ∀ z ∈ S, ∀ w ∈ S, |dist (j z) (j w) - dist z.val w.val| < η) :
    ∀ x y, |dist x y - dist (e.symm (P x)) (e.symm (P y))| < ε := by
  intro x y
  obtain ⟨z, hz, hx⟩ := hn x
  obtain ⟨w, hw, hy⟩ := hn y
  have hx' := hu x (j z) hx
  have hy' := hu y (j w) hy
  rw [hp, e.symm_apply_apply] at hx' hy'
  have h := abs_lt.mp (hd z hz w hw)
  have h₁ := dist_triangle4_left (j z) (j w) x y
  have h₂ := dist_triangle4_right (j z) (j w) x y
  rw [dist_comm (j z) x, dist_comm (j w) y] at h₁ h₂
  have h₃ := dist_triangle4_left z.val w.val (e.symm (P x)) (e.symm (P y))
  have h₄ := dist_triangle4_right z.val w.val (e.symm (P x)) (e.symm (P y))
  rw [dist_comm z.val (e.symm (P x)), dist_comm w.val (e.symm (P y))] at h₃ h₄
  exact abs_lt.mpr ⟨by linarith only [h.1, h₂, h₃, hr, hx, hy, hx', hy', hη],
    by linarith only [h.2, h₁, h₄, hr, hx, hy, hx', hy', hη]⟩

/-- Extend the horizontal map first. Compactness makes the inverse
marking uniformly continuous, with one common radius for the entire tail. -/
theorem native_disc_marking_pointdistortion :
    nativeDiscMarkingPointdistortionContract := by
  intro F _ _ _ Y _ _ _ _ _ D flow X A _ _ _ _ G j T L e P hG hn hp hb hlim ε hε
  let η := ε / 6
  have hη : 0 < η := div_pos hε (by norm_num)
  have : CompactSpace A := e.compactSpace
  have he := CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp he η hη
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, (L.toNNReal : ℝ) * r < δ := by
    have ht := (tendsto_const_nhds (x := (L.toNNReal : ℝ))).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact ht.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨r, hr', hr, hrη⟩ := (hsmall.and (Ioo_mem_nhdsGT hη)).exists
  obtain ⟨S, _, hcov⟩ := hn r hr
  let d := fun t (x y : G) =>
    (riemannianEDistOf (flow.family.metric t) (j x) (j y)).toReal
  have hd : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ S, ∀ y ∈ S, |d t x y - dist x.val y.val| < η := by
    refine (eventually_all_finset S).mpr fun x _ => (eventually_all_finset S).mpr fun y _ => ?_
    have h : Tendsto (fun t => d t x y) (𝓝[<] T) (𝓝 (dist x.val y.val)) := by
      rw [dist_edist]
      exact (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hlim x y)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h η hη
  filter_upwards [hcov, hb, hd] with t hcov' ht hpairs
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (flow.family.metric t).toPseudoMetricSpace
  let : Nonempty (Completion Y) := Nonempty.map (fun y : Y => (y : Completion Y)) inferInstance
  obtain ⟨hc, hnet⟩ := hcov'
  have hl : LipschitzWith L.toNNReal P := ht
  obtain ⟨H, hH, htr, _, _⟩ := hl.exists_unique_completion_extension_of_compact
  let m := e.symm ∘ H
  have hcont : Continuous m := e.symm.continuous.comp hH.continuous
  have hmatch (z : G) : H (j z) = e z.val := (htr _).trans (hp z)
  have hs : Function.Surjective m := by
    have hsub : G ⊆ range m := by
      intro x hx
      let z : G := ⟨x, hx⟩
      exact ⟨(j z : Completion Y), (congrArg e.symm (hmatch z)).trans (e.symm_apply_apply _)⟩
    intro x
    exact closure_minimal hsub (isCompact_range hcont).isClosed (hG x)
  refine ⟨hc, m, hcont, fun x => congrArg e.symm (htr x), hs, ?_, ?_⟩
  · intro u huc hu'
    exact Completion.denseRange_coe.equalizer huc hcont
      (funext fun x => (hu' x).trans (congrArg e.symm (htr x)).symm)
  refine distortion_peak m hcont hs ε ?_
  refine distortion_net S (fun z => (j z : Completion Y)) e H ε η r hrη
    (by unfold η; linarith only [hε]) hnet hmatch ?_ ?_
  · intro x y hxy
    exact hu (lt_of_le_of_lt (hH.dist_le_mul x y)
      ((mul_le_mul_of_nonneg_left hxy.le (by positivity)).trans_lt hr'))
  intro x hx y hy
  rw [dist_edist (j x : Completion Y), Completion.edist_eq]
  exact hpairs x hx y hy

end DifferentialGeometry.PDE.RicciFlow
end
