/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application of the singleton and marked comparison proofs.
-/
import OriginalDiscMarkingPointzerodimSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarked
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource

open Set Filter MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction
open private distortion_peak from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistortion

namespace MMPCheck

universe u

private lemma one_completion (Y : Type*) [PseudoMetricSpace Y] [Subsingleton Y] :
    Subsingleton (Completion Y) :=
  ⟨fun a b => Completion.induction_on₂ (p := fun u v => u = v) a b
    (isClosed_eq continuous_fst continuous_snd) fun u v => by rw [Subsingleton.elim u v]⟩

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] [Subsingleton Y]

/-- The source is its original point on every slice. -/
theorem zero_source {N : Type*} [TopologicalSpace N] [Subsingleton N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (q : Y → N) :
    nativeDiscPointSource g T id q := by
  intro s _
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
  let Z := Completion Y
  let x := Classical.choice (inferInstance : Nonempty Y)
  let a : Z := (x : Completion Y)
  let : Subsingleton Z := one_completion Y
  let e : Z ≃ₜ Y :=
    { toFun := fun _ => x
      invFun := fun _ => a
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨e, fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    ⟨show Continuous (fun _ : Z => q x) from continuous_const, ?_⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩
  intro y
  exact ⟨⟨a, Subsingleton.elim _ _⟩, Set.Subsingleton.isPreconnected
    Set.subsingleton_of_subsingleton⟩

/-- The graph has zero error on all pairs including completion points. -/
theorem zero_distortion {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [Subsingleton X] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (p : Y → X) :
    nativeDiscPointDistortion g T p := by
  intro ε hε
  apply Eventually.of_forall
  intro t
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
  let Z := Completion Y
  let hZ : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
  let : Subsingleton Z := one_completion Y
  let x := Classical.choice (inferInstance : Nonempty X)
  let m : Z → X := fun _ => x
  have hs : Function.Surjective m :=
    fun _ => ⟨Classical.choice hZ, Subsingleton.elim _ _⟩
  refine ⟨inferInstance, m, continuous_const, fun _ => Subsingleton.elim _ _, hs,
    fun _ _ _ => Subsingleton.elim _ _, distortion_peak m continuous_const hs ε ?_⟩
  intro a b
  rw [Subsingleton.elim a b, dist_self, dist_self, sub_zero, abs_zero]
  exact hε
end

/-- Strengthen the incoming singleton conclusion by the source and joint estimates
for the same metrics, terminal marking and physical rows. -/
def ZeroConclusion {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    (q : Y → N) : Prop :=
  (∃ e : Y ≃ₜ N, ∀ x, e x = q x) ∧
  ∃ _ : ConnectedSpace Y, ∃ _ : T2Space Y, ∃ _ : CompactSpace Y,
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] {I : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    let P := fun (_ _ : ℝ) (f : Y →ᵇ ℝ) => f
    nativeDiscPointHeat S T P ∧ nativeDiscPointSource S.family.metric T id q ∧
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
    ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
      (∀ s ∈ Ioo 0 T, ∀ y x, nativeRowMeasure (μ s) (k s y) = Measure.dirac x) ∧
      let G := fun s y z =>
        let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
        nativeDiscCompletedGap (nativeRowMeasure (μ s) (k s y)) (nativeRowMeasure (μ s) (k s z))
      (∀ s y z, G s y z = 0) ∧
      let : PseudoMetricSpace Y := h.toPseudoMetricSpace
      let Z := Completion Y
      letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
      nativeDiscMarkedLimit (fun y : Y => (y : Z)) q T G ∧
      ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
      ∃ e : Z ≃ₜ N, (∀ x : Y, e x = q x) ∧
        (∀ y z, dist (e.symm y) (e.symm z) = 0) ∧ nativeDiscPointJoint g T q e G

theorem zero_conclusion {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    [Subsingleton Y] [Subsingleton N] (q : Y → N)
    (hzero : nativeDiscPointZeroDim.{_, _, u} q) : ZeroConclusion.{u} q := by
  obtain ⟨heq, hc, ht, hk, hcase⟩ := hzero
  refine ⟨heq, hc, ht, hk, ?_⟩
  intro F _ _ _ _ _ I S h T P
  obtain ⟨hP, hr⟩ := hcase S h T
  refine ⟨hP, zero_source S.family.metric T q, ?_⟩
  intro g μ
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨k, hk', hp, hz, hm⟩ := hr
  refine ⟨k, hk', hp, ?_⟩
  intro G
  refine ⟨hz, ?_⟩
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let Z := Completion Y
  let : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
  let : Subsingleton Z := one_completion Y
  let : CompactSpace Z := inferInstance
  obtain ⟨e, he, _, hj⟩ := native_disc_marking_pointmarked (fun y : Y => (y : Z)) q
    g T q G hm (fun a _ => zero_distortion g T (a.symm ∘ q))
  exact ⟨hm, inferInstance, e, he, fun y z => by
    rw [Subsingleton.elim y z, dist_self], hj⟩

open CategoryTheory AlgebraicGeometry

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Pts" s:arg => {u : SpecC ⟶ _ // u ≫ s = 𝟙 _}

/-- This projection needs neither the positive-dimensional compact line tests
nor a separate connectedness argument for exceptional fibers. -/
theorem zero_application (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ SpecC), TopologicalSpace (Pts s))
    {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
    (s' : X' ⟶ SpecC) [IsProper s'] [IsProper (π ≫ s')]
    (hd : Order.krullDim X = 0) (hb : nativeDiscPointBirational π) :
    IsIso π ∧ Order.krullDim X' = 0 ∧
    let Y := Pts (π ≫ s')
    let N := Pts s'
    letI := τ (π ≫ s')
    letI := τ s'
    let q := fun x : Y => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
    Nonempty Y ∧ Subsingleton Y ∧ Nonempty N ∧ Subsingleton N ∧ ZeroConclusion.{u} q := by
  have h : nativeDiscIsoMarkingPointzerodimContract.{u, 0} :=
    native_disc_iso_marking_pointzerodim
  obtain ⟨hi, hd', hy, hy', hn, hn', hz⟩ := h.2 τ π s' hd hb
  refine ⟨hi, hd', ?_⟩
  intro Y N q
  let : TopologicalSpace Y := τ (π ≫ s')
  let : TopologicalSpace N := τ s'
  exact ⟨hy, hy', hn, hn', zero_conclusion q hz⟩

end MMPCheck
