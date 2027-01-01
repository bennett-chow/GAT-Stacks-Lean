/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltframe
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrows
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheat
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbirational

/-! # The zero-dimensional incoming problem -/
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

/-- On the actual singleton the scalar path is constant in time.
Use its physical L² representative and the given slice and terminal metrics. -/
def nativeDiscPointZeroDim {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    (q : Y → N) : Prop :=
  (∃ e : Y ≃ₜ N, ∀ x, e x = q x) ∧
  ∃ _ : ConnectedSpace Y, ∃ _ : T2Space Y, ∃ _ : CompactSpace Y,
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] {I : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    let P := fun (_ _ : ℝ) (f : Y →ᵇ ℝ) => f
    nativeDiscPointHeat S T P ∧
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
      nativeDiscMarkedLimit (fun y : Y => (y : Completion Y)) q T G

universe uZero

/-- The singleton argument works for every marking between nonempty singletons.
The application derives these properties for the actual birational map. -/
def nativeDiscMarkingPointzerodimContract : Prop :=
  ∀ {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N] [Nonempty Y]
    [Subsingleton Y] [Subsingleton N] (q : Y → N),
      nativeDiscPointZeroDim.{_, _, uZero} q

private lemma singleton_heat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [Subsingleton Y] [Nonempty Y] {I : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I) (T : ℝ) :
    nativeDiscPointHeat S T (fun _ _ f => f) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
  · intro s _ f
    refine ⟨?_, rfl⟩
    let x := Classical.choice (inferInstance : Nonempty Y)
    have he : (fun (_ : ℝ) (y : Y) => f y) = fun _ _ => f x :=
      funext fun _ => funext fun y => congrArg f (Subsingleton.elim y x)
    rw [he]
    refine ⟨continuousOn_const, ⟨fun _ => ContMDiffMap.const (f x),
      ⟨contMDiffOn_const, ?_⟩, fun _ _ _ => rfl⟩, fun _ _ => ⟨|f x|, fun _ _ _ => le_rfl⟩⟩
    intro t _ y
    rw [Δ_g_const]
    exact hasDerivAt_const t (f x)
  · intro s _ f t _ x
    exact (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x)
  intro s _ f u hu h₀ t ht x
  change f x = u t x
  rw [← h₀]
  rcases ht.1.eq_or_lt with rfl | hst
  · rfl
  have hc : ContinuousOn (fun r => u r x) (Icc s t) :=
    hu.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨hr.1, hr.2.trans_lt ht.2⟩, mem_univ _⟩)
  obtain ⟨v, hv, hvu⟩ := hu.2.1
  have hd (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt (fun z => u z x) 0 r := by
    have hr' : r ∈ Ioo s T := ⟨hr.1, hr.2.trans ht.2⟩
    have he : v r = ContMDiffMap.const (v r x) := by
      ext y
      exact congrArg (v r) (Subsingleton.elim y x)
    have hz : ΔG (S.family.metric r) (v r) x = 0 := by rw [he, Δ_g_const]
    have h := hv.2 r hr' x
    rw [hz] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr'.1 hr'.2] with z hz'
    exact hvu z hz' x
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope (fun z => u z x) (fun _ => 0) hst hc hd
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_ne_zero.mpr hst.ne'))).symm

private lemma singleton_rows {Y N : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace.MetrizableSpace Y] [TopologicalSpace N]
    [Subsingleton Y] [Nonempty Y] (m : ℝ → Measure Y) (e : Y ≃ₜ N) (T : ℝ)
    (hm : ∀ t, IsFiniteMeasure (m t)) (hp : ∀ t, (m t).IsOpenPosMeasure) :
    ∃ k, nativeDiscPointRows m e T (fun _ _ f => f) k ∧
      ∀ s ∈ Ioo 0 T, ∀ y x, nativeRowMeasure (m s) (k s y) = Measure.dirac x := by
  have hpeak : nativeDiscPointPeak m 0 T (fun _ _ f => f) := by
    intro s hs
    obtain ⟨b, hb⟩ := exists_between hs.2
    have hv : 0 < (m s).real univ := ENNReal.toReal_pos
      (isOpen_univ.measure_pos (m s) univ_nonempty).ne' (measure_ne_top _ _)
    refine ⟨b, hb, _, _, inv_pos.mpr hv, inv_pos.mpr hv, ?_⟩
    intro f _
    have he (x : Y) : ((m s).real univ)⁻¹ * (∫ y, f y ∂m s) = f x := by
      have hi : (∫ y, f y ∂m s) = ∫ _ : Y, f x ∂m s :=
        integral_congr_ae (ae_of_all _ fun y => congrArg f (Subsingleton.elim y x))
      rw [hi, integral_const, smul_eq_mul, inv_mul_cancel_left₀ hv.ne']
    exact ⟨fun _ _ x => by rw [pow_zero, one_mul, he], fun _ _ x => (he x).symm.le⟩
  have hcal : nativeDiscPointCaloric (Y := Y) (fun _ _ _ => 0) T (fun _ _ f => f) := by
    intro s _ f
    refine ⟨fun t _ x y => ?_, f, f.continuous, Metric.tendstoUniformly_iff.mpr ?_⟩
    · rw [Subsingleton.elim y x, sub_self, abs_zero, mul_zero]
    · exact fun ε hε => Eventually.of_forall fun x y => by simpa using hε
  obtain ⟨k, hk⟩ := native_disc_marking_pointrows m e T 0 _ _ (fun s _ => hm s) hpeak hcal
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ x => ⟨(BoundedContinuousFunction.evalCLM ℝ x).toLinearMap,
      fun _ => rfl, rfl, fun _ h => h x⟩)
  refine ⟨k, hk, ?_⟩
  intro s hs y x
  have : IsProbabilityMeasure (nativeRowMeasure (m s) (k s y)) :=
    (hk.2 s hs y).1 s ⟨le_rfl, hs.2⟩
  ext A _
  by_cases hx : x ∈ A
  · have h : A = univ := eq_univ_of_forall fun z => (Subsingleton.elim x z) ▸ hx
    rw [h, measure_univ, measure_univ]
  · have h : A = ∅ := eq_empty_of_forall_notMem fun z hz => hx ((Subsingleton.elim z x) ▸ hz)
    rw [h, measure_empty, measure_empty]

private lemma singleton_gap {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) : nativeDiscCompletedGap μ μ = 0 := by
  let C := Completion Y
  let : MeasurableSpace C := borel C
  let j := fun x : Y => (x : C)
  unfold nativeDiscCompletedGap
  dsimp only
  rw [show {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
      |(∫ x, f x ∂μ.map j) - ∫ x, f x ∂μ.map j| = r} = {0} from ?_, csSup_singleton]
  ext r
  constructor
  · rintro ⟨_, _, rfl⟩
    simp
  · rintro (rfl : r = 0)
    exact ⟨fun _ => 0, LipschitzWith.mk_one (by simp), by simp⟩

private lemma singleton_limit {Y N : Type*} [PseudoMetricSpace Y] [Nonempty Y] [Subsingleton Y]
    [TopologicalSpace N] [Subsingleton N] (q : Y → N) (T : ℝ) (G : ℝ → N → N → ℝ)
    (hg : ∀ s y z, G s y z = 0) :
    nativeDiscMarkedLimit (fun y : Y => (y : Completion Y)) q T G := by
  let x := Classical.choice (inferInstance : Nonempty Y)
  have : Subsingleton (Completion Y) := ⟨fun a b =>
    Completion.induction_on₂ (p := fun u v => u = v) a b
      (isClosed_eq continuous_fst continuous_snd) fun u v => by rw [Subsingleton.elim u v]⟩
  let e : Completion Y ≃ₜ N :=
    { toFun := fun _ => q x
      invFun := fun _ => (x : Completion Y)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨e, fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro D
  have hlim : TendstoUniformly (fun s (p : N × N) => G s p.1 p.2)
      (fun p => D p.1 p.2) (𝓝[<] T) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun s p => by simpa [hg, D, e] using hε
  refine ⟨hlim, ?_⟩
  intro δ_in
  exact ⟨funext fun y => funext fun z => (hlim.tendsto_at (y, z)).limUnder_eq.symm,
    fun Δ hΔ => funext fun y => funext fun z =>
      tendsto_nhds_unique (hlim.tendsto_at (y, z)) (hΔ y z)⟩

/-- The heat trajectory is uniquely constant by the mean value theorem.
Represent its law in the original volume before identifying the Dirac masses. -/
theorem native_disc_marking_pointzerodim : nativeDiscMarkingPointzerodimContract := by
  intro Y N _ _ _ _ _ q
  let x := Classical.choice (inferInstance : Nonempty Y)
  let e : Y ≃ₜ N :=
    { toFun := q
      invFun := fun _ => x
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := by
        rw [show q = fun _ => q x from Subsingleton.elim _ _]
        exact continuous_const
      continuous_invFun := continuous_const }
  have hconn : ConnectedSpace Y :=
    { isPreconnected_univ := Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
      toNonempty := inferInstance }
  have ht : T2Space Y := ⟨fun u v h => (h (Subsingleton.elim u v)).elim⟩
  refine ⟨⟨e, fun _ => rfl⟩, hconn, ht, inferInstance, ?_⟩
  intro F _ _ _ _ _ I S h T P
  refine ⟨singleton_heat S T, ?_⟩
  intro g μ
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace 𝓘(ℝ, F) Y
  obtain ⟨k, hk, hp⟩ := singleton_rows μ e T
    (fun s => riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s))
    (fun s => riemannianVolumeMeasure_isOpenPosMeasure (g s))
  refine ⟨k, hk, hp, ?_⟩
  intro G
  have hz : ∀ s y z, G s y z = 0 := by
    intro s y z
    rw [Subsingleton.elim z y]
    let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
    exact singleton_gap (nativeRowMeasure (μ s) (k s y))
  refine ⟨hz, ?_⟩
  intro _
  exact singleton_limit q T G hz

end DifferentialGeometry.PDE.RicciFlow
end
