/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointallrows
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDifference
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Full variation on physical terminal densities -/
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

/-- Full physical L¹ norm, with no factor of one half. The source
measure and both terminal poles may vary with the index. -/
def nativeDiscPointRowVariation {V N : Type*} [MeasurableSpace V]
    (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s)) (T : ℝ) (D : N → N → ℝ) : Prop :=
  (∀ s ∈ Ioo 0 T, ∀ y z, (∫ x, |k s y x - k s z x| ∂μ s) ≤
    D y z / Real.sqrt (2 * (T - s))) ∧
  ∀ (s : ℕ → ℝ) (y z : ℕ → N),
    (∀ᶠ i in atTop, s i ∈ Ioo 0 T) →
    Tendsto (fun i => D (y i) (z i) / Real.sqrt (T - s i)) atTop (𝓝 0) →
    Tendsto (fun i => ∫ x, |k (s i) (y i) x - k (s i) (z i) x| ∂μ (s i)) atTop (𝓝 0)

/-- The moving pole bound uses the proper gradient estimate and
actual marked distortion before taking the limit at a fixed source. -/
def nativeDiscMarkingPointrowvariationContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V] [MeasurableSpace V] [BorelSpace V]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {N : Type*} [TopologicalSpace N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (p : V → N)
    (e : X ≃ₜ N) (G : ℝ → N → N → ℝ),
    nativeDiscPointJoint g T p e G → DenseRange p →
    ∀ (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s))
      (P : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ),
    (∀ s ∈ Ioo 0 T, IsFiniteMeasure (μ s) ∧ nativeDiscPointUniformTrace (μ s) p T (P s) (k s) ∧
      ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |P s t f y - P s t f x| ≤
        Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * (riemannianEDistOf (g t) x y).toReal) →
    nativeDiscPointRowVariation μ k T (fun y z => dist (e.symm y) (e.symm z))

open scoped RealInnerProductSpace
open private test_inner testMap from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow

private lemma density_difference {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (k l : Lp ℝ 2 μ) (hk : ∀ᵐ x ∂μ, 0 ≤ k x) (hl : ∀ᵐ x ∂μ, 0 ≤ l x)
    (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ f : V →ᵇ ℝ, |(∫ x, f x ∂nativeRowMeasure μ k) -
      ∫ x, f x ∂nativeRowMeasure μ l| ≤ A * ‖f‖) :
    (∫ x, |k x - l x| ∂μ) ≤ A := by
  have he (w : Lp ℝ 2 μ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (f : V →ᵇ ℝ) :
      (∫ x, f x ∂nativeRowMeasure μ w) = ∫ x, w x * f x ∂μ := by
    rw [nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  refine (native_row_difference μ k l A ‖k - l‖ ha (norm_nonneg _) ?_).1
  intro f
  refine ⟨by rw [← he k hk, ← he l hl]; exact h f, ?_⟩
  rw [← test_inner, ← test_inner, ← inner_sub_left, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- The trace is fixed before the limit in the proper clock. Extend the
test inequality to all poles before converting it to physical variation. -/
theorem native_disc_marking_pointrowvariation :
    nativeDiscMarkingPointrowvariationContract := by
  intro F _ _ _ V _ _ _ _ _ _ _ _ X _ _ _ N _ g T p e G hj hp μ k P h
  let D := fun y z => dist (e.symm y) (e.symm z)
  have hd (x y : V) : Tendsto (fun t => (riemannianEDistOf (g t) x y).toReal)
      (𝓝[<] T) (𝓝 (D (p x) (p y))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hj.2 ε hε] with t hdist
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
    obtain ⟨_, m, _, hm, _, _, _, hlt, hle, _⟩ := hdist
    have he := (hle (x : Completion V) (y : Completion V)).trans_lt hlt
    change |dist (x : Completion V) (y : Completion V) - D (m x) (m y)| < ε at he
    rw [Completion.dist_eq, hm, hm, dist_edist, (g t).toPseudoMetricSpace_edist] at he
    rwa [Real.dist_eq]
  have hb (s : ℝ) (hs : s ∈ Ioo 0 T) (y z : N) :
      (∫ x, |k s y x - k s z x| ∂μ s) ≤ D y z / Real.sqrt (2 * (T - s)) := by
    obtain ⟨hfin, htr, hsp⟩ := h s hs
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
    refine density_difference (μ s) (k s y) (k s z) (htr.1.1 y).1 (htr.1.1 z).1 _
      (div_nonneg dist_nonneg (Real.sqrt_nonneg _)) ?_
    intro f
    let H := fun a => ∫ x, f x ∂nativeRowMeasure (μ s) (k s a)
    have hc : Continuous H := (htr.1.2 f).1
    refine hp.induction_on₂ (p := fun u v =>
      |H u - H v| ≤ D u v / Real.sqrt (2 * (T - s)) * ‖f‖) ?_ ?_ y z
    · exact isClosed_le ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
        ((((e.symm.continuous.comp continuous_fst).dist
          (e.symm.continuous.comp continuous_snd)).div_const _).mul continuous_const)
    intro a b
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlag : Tendsto (fun t => 2 * (t - s)) (𝓝[<] T) (𝓝 (2 * (T - s))) :=
      tendsto_const_nhds.mul (ht.sub_const s)
    have hden : 0 < 2 * (T - s) := mul_pos two_pos (sub_pos.mpr hs.2)
    have hlim : Tendsto (fun t => Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) *
        (riemannianEDistOf (g t) a b).toReal) (𝓝[<] T)
        (𝓝 (Real.sqrt (‖f‖ ^ 2 / (2 * (T - s))) * D (p a) (p b))) :=
      (tendsto_const_nhds.div hlag hden.ne').sqrt.mul (hd a b)
    have he : |H (p a) - H (p b)| ≤ Real.sqrt (‖f‖ ^ 2 / (2 * (T - s))) * D (p a) (p b) := by
      refine le_of_tendsto_of_tendsto
        (((htr.2 f).tendsto_at a).sub ((htr.2 f).tendsto_at b)).abs hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht'
      rw [abs_sub_comm]
      exact hsp f t ht' a b
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at he
    exact he.trans_eq (by ring)
  refine ⟨hb, ?_⟩
  intro s y z hs hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hs] with i hi
  have hpos := sub_pos.mpr hi.2
  exact (hb _ hi (y i) (z i)).trans (div_le_div_of_nonneg_left dist_nonneg
    (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by linarith)))

end DifferentialGeometry.PDE.RicciFlow
end
