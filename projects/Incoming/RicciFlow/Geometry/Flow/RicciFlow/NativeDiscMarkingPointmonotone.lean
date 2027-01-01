/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrows

/-! # Monotone completed-row distances and the incoming supremum -/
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

/-- The same proper distances increase to their supremum. Each variable
has the sharp unit modulus with respect to that terminal distance. -/
def nativeDiscPointOrdered {N : Type*} (T : ℝ) (G : ℝ → N → N → ℝ) (D : N → N → ℝ) : Prop :=
  ∀ y z, MonotoneOn (fun s => G s y z) (Ioo 0 T) ∧
    IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z) ∧
    ∀ s ∈ Ioo 0 T, 0 ≤ G s y z ∧ G s y z ≤ D y z ∧
      ∀ p q, |G s y z - G s p q| ≤ D y p + D z q

/-- Propagate a maximizing test at the earlier time on the physical space.
Use the actual later completion for the resulting test. -/
def nativeDiscMarkingPointmonotoneContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [PreconnectedSpace V] [MeasurableSpace V] [BorelSpace V]
    {N : Type*} [TopologicalSpace N] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (T : ℝ) (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s))
    (P : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ), 0 < T →
    (∀ a ∈ Ioo 0 T, ∀ z, nativeFixedPoleHeat a T (fun s => nativeRowMeasure (μ s) (k s z)) P) →
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      CompactSpace (UniformSpace.Completion V) ∧ nativeDiscPointDualGap (μ s) (k s)) →
    (∀ r ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ,
      (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (g r) x y) →
      ∀ s ∈ Ioo r T, ∀ x y, edist (P r s f x) (P r s f y) ≤ riemannianEDistOf (g s) x y) →
    let G := fun s y z =>
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (nativeRowMeasure (μ s) (k s y)) (nativeRowMeasure (μ s) (k s z))
    ∀ D : N → N → ℝ, (∀ y z, Tendsto (fun s => G s y z) (𝓝[<] T) (𝓝 (D y z))) →
      nativeDiscPointOrdered T G D

private lemma physical_max {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    [CompactSpace (Completion V)] {N : Type*} [TopologicalSpace N]
    (μ : Measure V) (k : N → Lp ℝ 2 μ) (h : nativeDiscPointDualGap μ k) (y z : N) :
    let ν := fun p => nativeRowMeasure μ (k p)
    IsGreatest {r : ℝ | ∃ f : V →ᵇ ℝ, (∀ x w, edist (f x) (f w) ≤ edist x w) ∧
      |(∫ x, f x ∂ν y) - ∫ x, f x ∂ν z| = r} (nativeDiscCompletedGap (ν y) (ν z)) := by
  let : MeasurableSpace (Completion V) := borel _
  let : BorelSpace (Completion V) := ⟨rfl⟩
  let j := fun x : V => (x : Completion V)
  have hj : Isometry j := Completion.coe_isometry
  have he (ρ : Measure V) (f : Completion V → ℝ) (hf : LipschitzWith 1 f) :
      (∫ x, f x ∂ρ.map j) = ∫ x, f (j x) ∂ρ :=
    integral_map hj.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable
  have hg := (h.2.2 y z).1
  constructor
  · obtain ⟨f, hf, hr⟩ := hg.1
    let F := BoundedContinuousFunction.mkOfCompact (⟨f, hf.continuous⟩ : C(Completion V, ℝ))
    refine ⟨F.compContinuous ⟨j, hj.continuous⟩, fun x w => ?_, ?_⟩
    · change edist (f (j x)) (f (j w)) ≤ edist x w
      simpa only [ENNReal.coe_one, one_mul, hj.edist_eq] using hf (j x) (j w)
    · rw [he _ f hf, he _ f hf] at hr
      exact hr
  · rintro _ ⟨f, hf, rfl⟩
    have hl : LipschitzWith 1 f := fun x w => by
      simpa only [ENNReal.coe_one, one_mul] using hf x w
    refine hg.2 ⟨Completion.extension f, hl.completion_extension, ?_⟩
    rw [he _ _ hl.completion_extension, he _ _ hl.completion_extension]
    simp only [j, Completion.extension_coe hl.uniformContinuous]

private lemma ordered_gaps {N : Type*} {T : ℝ} (ht : 0 < T)
    (G : ℝ → N → N → ℝ) (D : N → N → ℝ)
    (hm : ∀ y z, MonotoneOn (fun s => G s y z) (Ioo 0 T))
    (hd : ∀ y z, Tendsto (fun s => G s y z) (𝓝[<] T) (𝓝 (D y z)))
    (h : ∀ s ∈ Ioo 0 T, ∀ y z, 0 ≤ G s y z ∧ G s y z = G s z y ∧
      ∀ p, G s y z ≤ G s y p + G s p z) :
    nativeDiscPointOrdered T G D := by
  have hb (y z) (s) (hs : s ∈ Ioo 0 T) : G s y z ≤ D y z := by
    apply ge_of_tendsto (hd y z)
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht'
    exact hm y z hs ⟨hs.1.trans ht'.1, ht'.2⟩ ht'.1.le
  intro y z
  refine ⟨hm y z, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hb y z s hs
  · intro b hB
    apply le_of_tendsto (hd y z)
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact hB (mem_image_of_mem _ hs)
  intro s hs
  refine ⟨(h s hs y z).1, hb y z s hs, ?_⟩
  intro p q
  have ha := (h s hs y z).2.2 p
  have hc := (h s hs p z).2.2 q
  have he := (h s hs p q).2.2 y
  have hf := (h s hs y q).2.2 z
  rw [← (h s hs z q).2.1] at hc
  rw [← (h s hs y p).2.1] at he
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [ha, hc, he, hf, hb y p s hs, hb z q s hs]

/-- Restrict a maximizing test, propagate it on the physical carrier,
and extend the result isometrically to the later completion. -/
theorem native_disc_marking_pointmonotone : nativeDiscMarkingPointmonotoneContract := by
  intro F _ _ _ V _ _ _ _ _ _ _ N _ g T μ k P ht hrow hdual hprop G D hd
  let ν := fun s p => nativeRowMeasure (μ s) (k s p)
  have hmax (s) (hs : s ∈ Ioo 0 T) (y z : N) :
      IsGreatest {r : ℝ | ∃ f : V →ᵇ ℝ,
        (∀ x w, edist (f x) (f w) ≤ riemannianEDistOf (g s) x w) ∧
        |(∫ x, f x ∂ν s y) - ∫ x, f x ∂ν s z| = r} (G s y z) := by
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
    let : CompactSpace (Completion V) := (hdual s hs).1
    simp_rw [← (g s).toPseudoMetricSpace_edist]
    exact physical_max (μ s) (k s) (hdual s hs).2 y z
  refine ordered_gaps ht G D ?_ hd ?_
  · intro y z r hr s hs hrs
    rcases hrs.eq_or_lt with rfl | hl
    · exact le_rfl
    obtain ⟨f, hf, h⟩ := (hmax r hr y z).1
    have hp (p) : (∫ x, P r s f x ∂ν s p) = ∫ x, f x ∂ν r p :=
      (hrow r hr p).2 r ⟨le_rfl, hr.2⟩ s ⟨hl, hs.2⟩ f
    refine (hmax s hs y z).2 ⟨P r s f, hprop r hr f hf s ⟨hl, hs.2⟩, ?_⟩
    rw [hp, hp, h]
  · intro s hs y z
    obtain ⟨f, _, h⟩ := (hmax s hs y z).1
    exact ⟨h ▸ abs_nonneg _, ((hdual s hs).2.2.2 y z).2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
