/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFiberdata

/-! # A unique coherent terminal row on all positive source clocks -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

/-- Normalize a nonnegative physical density at every pole. Its values
on continuous tests are the given terminal traces on the dense open. -/
def nativeDiscRowTrace {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    {X W : Type*} [TopologicalSpace X] (μ : Measure U) (ι : W → X) (j : W → U)
    (T : ℝ) (P : ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ) (k : X → Lp ℝ 2 μ) : Prop :=
  (∀ z, (∀ᵐ x ∂μ, 0 ≤ k z x) ∧ (∫ x, k z x ∂μ) = 1) ∧
  ∀ f : U →ᵇ ℝ, let H := fun z => ∫ x, f x ∂nativeRowMeasure μ (k z)
    Continuous H ∧ ∀ x, Tendsto (fun t => P t f (j x)) (𝓝[<] T) (𝓝 (H (ι x)))

/-- Identify the same physical density class across all overlapping
windows and obtain coherence at every ordered pair of proper clocks. -/
def nativeDiscMarkingRowglueContract : Prop :=
  ∀ {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [HasOuterApproxClosed U] {X W : Type*} [TopologicalSpace X] (m : ℝ → Measure U)
    (ι : W → X) (j : W → U) (T : ℝ) (P : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ),
    DenseRange ι →
    (∀ v ∈ Ioo 0 T, ∀ w ∈ Ioo v T, ∀ f, ∀ t ∈ Ico w T, P w t (P v w f) = P v t f) →
    (∀ s ∈ Ioo 0 T, ∃ k, nativeDiscRowTrace (m s) ι j T (P s) k) →
    ∃ k : ∀ s, X → Lp ℝ 2 (m s),
      (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (m s) ι j T (P s) (k s) ∧
        ∀ u, nativeDiscRowTrace (m s) ι j T (P s) u → u = k s) ∧
      ∀ a ∈ Ioo 0 T, ∀ z, nativeFixedPoleHeat a T
        (fun s => nativeRowMeasure (m s) (k s z)) P

private lemma trace_probability {U : Type*} [MeasurableSpace U] (μ : Measure U) (k : Lp ℝ 2 μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ k x) (hm : (∫ x, k x ∂μ) = 1) :
    IsProbabilityMeasure (nativeRowMeasure μ k) := by
  have hi : Integrable k μ := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  constructor
  rw [nativeRowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp, hm, ENNReal.ofReal_one]

private lemma trace_unique {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    [BorelSpace U] [HasOuterApproxClosed U] {X W : Type*} [TopologicalSpace X]
    (μ : Measure U) (ι : W → X) (j : W → U) (T : ℝ) (P : ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ)
    (hd : DenseRange ι) (k l : X → Lp ℝ 2 μ)
    (hk : nativeDiscRowTrace μ ι j T P k) (hl : nativeDiscRowTrace μ ι j T P l) :
    k = l := by
  funext z
  have hm := trace_probability μ (k z) (hk.1 z).1 (hk.1 z).2
  have hn := trace_probability μ (l z) (hl.1 z).1 (hl.1 z).2
  have he : nativeRowMeasure μ (k z) = nativeRowMeasure μ (l z) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact congrFun (hd.equalizer (hk.2 f).1 (hl.2 f).1 (funext fun x =>
      tendsto_nhds_unique ((hk.2 f).2 x) ((hl.2 f).2 x))) z
  have heq := (withDensity_eq_iff
    (Lp.aestronglyMeasurable (k z)).aemeasurable.ennreal_ofReal
    (Lp.aestronglyMeasurable (l z)).aemeasurable.ennreal_ofReal (by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      exact measure_ne_top (nativeRowMeasure μ (k z)) univ)).mp he
  apply Lp.ext
  filter_upwards [heq, (hk.1 z).1, (hl.1 z).1] with x hx hkx hlx
  exact (ENNReal.ofReal_eq_ofReal_iff hkx hlx).mp hx

/-- Use the given heat paths at all positive times. The value at an
uncovered clock is irrelevant to the claims. -/
theorem native_disc_marking_rowglue : nativeDiscMarkingRowglueContract := by
  classical
  intro U _ _ _ _ X W _ m ι j T P hd hsem h
  let k := fun s => if hs : s ∈ Ioo 0 T then (h s hs).choose else 0
  have hk (s) (hs : s ∈ Ioo 0 T) : nativeDiscRowTrace (m s) ι j T (P s) (k s) := by
    rw [show k s = (h s hs).choose from dite_eq_left hs]
    exact (h s hs).choose_spec
  refine ⟨k, fun s hs => ⟨hk s hs, fun u hu =>
    trace_unique (m s) ι j T (P s) hd u (k s) hu (hk s hs)⟩, ?_⟩
  intro a ha z
  have hp : Ico a T ⊆ Ioo 0 T := fun _ hs => ⟨ha.1.trans_le hs.1, hs.2⟩
  refine ⟨fun s hs => trace_probability _ _ ((hk s (hp hs)).1 z).1
    ((hk s (hp hs)).1 z).2, ?_⟩
  intro v hv w hw f
  have hj := (hk v (hp hv)).2 f
  have hi := (hk w ⟨(hp hv).1.trans hw.1, hw.2⟩).2 (P v w f)
  refine congrFun (hd.equalizer hi.1 hj.1 ?_) z
  funext x
  refine tendsto_nhds_unique_of_eventuallyEq (hi.2 x) (hj.2 x) ?_
  filter_upwards [Ico_mem_nhdsLT hw.2] with t ht
  exact congrArg (fun g : U →ᵇ ℝ => g (j x)) (hsem v (hp hv) w hw f t ht)

end DifferentialGeometry.PDE.RicciFlow
end
