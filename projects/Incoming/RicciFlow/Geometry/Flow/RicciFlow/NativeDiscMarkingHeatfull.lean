/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUntil
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeattest

/-! # Bounded scalar heat on the full regular locus -/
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

/-- Existence up to each proper endpoint separately, with no coherence
assumption on the choices and no ambient uniqueness premise. -/
def nativeDiscShortHeat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] {D : RealTimeInterval}
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ c ∈ Ioo s T,
    ∃ u, nativeContinuousHeat A s c u ∧ u s = f ∧ ∀ t ∈ Ico s c, ∀ x, |u t x| ≤ ‖f‖

/-- Glue solutions by restriction to the smaller manifold. The logarithm
and comparison principle need only hold on the smaller carrier. -/
def nativeDiscMarkingHeatfullContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (i : U → V), IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → DenseRange i →
    (∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (S.family.metric t).inner x v w = (A.family.metric t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    IsSolutionOn S → (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) →
    nativeDiscShortHeat A T →
    ∃ Q, nativeDiscHeatEvolution A T Q ∧
      ∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ u, nativeContinuousHeat A s T u → u s = f →
        ∀ t ∈ Ico s T, ∀ y, Q s t f y = u t y

open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
open private heat_overlap heat_identify from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUntil
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

private lemma full_path {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (i : U → V) (hi : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i) (hdense : DenseRange i)
    (hg : ∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (S.family.metric t).inner x v w = (A.family.metric t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w))
    (hS : IsSolutionOn S) (hsl : ∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    (hshort : nativeDiscShortHeat A T) (s) (hs : s ∈ Ioo 0 T) (f : V →ᵇ ℝ) :
    ∃ u, nativeContinuousHeat A s T u ∧ u s = f ∧
      ∀ v, nativeContinuousHeat A s T v → v s = f → EqOn u v (Ico s T) := by
  classical
  let B := ‖f‖
  have hex := hshort s hs f
  choose! W hW h0 hB using hex
  choose! u hu he using fun c hc => (hW c hc).2.1
  choose! k hk hk' using fun t (ht : t < T) => exists_between ht
  have hkt (t) (ht : t ∈ Ico s T) : k t ∈ Ioo s T :=
    ⟨ht.1.trans_lt (hk t ht.2), hk' t ht.2⟩
  let Z := fun t => W (k t) t
  let z := fun t => u (k t) t
  have hEq (c) (hc : c ∈ Ioo s T) : EqOn Z (W c) (Ico s c) := by
    intro t ht
    have htT := ht.2.trans hc.2
    have hd := hkt t ⟨ht.1, htT⟩
    have h₁ := heat_restrict S A i hi
      (fun r hr => hg r ⟨hs.1.trans hr.1, hr.2.trans hd.2⟩) (hW _ hd)
    have h₂ := heat_restrict S A i hi
      (fun r hr => hg r ⟨hs.1.trans hr.1, hr.2.trans hc.2⟩) (hW c hc)
    have he := heat_overlap S hS (hsl s hs) hd.2 h₁ h₂
      (funext fun x => congrFun ((h0 _ hd).trans (h0 c hc).symm) (i x))
      (show t ∈ Ico s (min (k t) c) from ⟨ht.1, lt_min (hk _ htT) ht.2⟩)
    exact hdense.equalizer (slice_cont (hW _ hd).1 ⟨ht.1, hk t htT⟩)
      (slice_cont (hW c hc).1 ht) he
  have hz (t) (ht : t ∈ Ioo s T) (x) : Z t x = z t x :=
    he _ (hkt t ⟨ht.1.le, ht.2⟩) t ⟨ht.1, hk t ht.2⟩ x
  have hzEq (c) (hc : c ∈ Ioo s T) : EqOn z (u c) (Ioo s c) := by
    intro t ht
    ext x
    exact (hz t ⟨ht.1, ht.2.trans hc.2⟩ x).symm.trans
      ((congrFun (hEq c hc ⟨ht.1.le, ht.2⟩) x).trans (he c hc t ht x))
  have hU0 : Z s = f := h0 _ (hkt s ⟨le_rfl, hs.2⟩)
  have hUB (t) (ht : t ∈ Ico s T) : ∀ x, |Z t x| ≤ B :=
    hB _ (hkt _ ht) t ⟨ht.1, hk _ ht.2⟩
  have hU : nativeContinuousHeat A s T Z := by
    refine ⟨?_, ⟨z, ⟨?_, ?_⟩, hz⟩, fun b hb =>
      ⟨B, fun t ht => hUB t ⟨ht.1.le, ht.2.trans_lt hb.2⟩⟩⟩
    · apply continuousOn_of_locally_continuousOn
      intro p hp
      have hc := hkt p.1 hp.1
      refine ⟨Iio (k p.1) ×ˢ (univ : Set V), isOpen_Iio.prod isOpen_univ,
        ⟨hk _ hp.1.2, mem_univ _⟩, ?_⟩
      apply ContinuousOn.congr ((hW _ hc).1.mono ?_)
      · intro v hv
        exact congrFun (hEq _ hc ⟨hv.1.1.1, hv.2.1⟩) v.2
      · exact fun _ hv => ⟨⟨hv.1.1.1, hv.2.1⟩, hv.1.2⟩
    · apply contMDiffOn_of_locally_contMDiffOn
      intro p hp
      have hc := hkt p.1 ⟨hp.1.1.le, hp.1.2⟩
      refine ⟨Ioo s (k p.1) ×ˢ (univ : Set V), isOpen_Ioo.prod isOpen_univ,
        ⟨⟨hp.1.1, hk _ hp.1.2⟩, mem_univ _⟩, ?_⟩
      apply ContMDiffOn.congr ((hu _ hc).1.mono inter_subset_right)
      intro v hv
      exact congrArg (fun g : C^∞⟮𝓘(ℝ, F), V; ℝ⟯ => g v.2) (hzEq _ hc hv.2.1)
    · intro t ht x
      have hc := hkt t ⟨ht.1.le, ht.2⟩
      have ht' : t ∈ Ioo s (k t) := ⟨ht.1, hk _ ht.2⟩
      rw [hzEq _ hc ht']
      apply ((hu _ hc).2 t ht' x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact congrArg (fun g : C^∞⟮𝓘(ℝ, F), V; ℝ⟯ => g x) (hzEq _ hc hr)
  refine ⟨Z, hU, hU0, ?_⟩
  intro v hv hv₀ t ht
  have hgr := fun r (hr : r ∈ Ioo s T) => hg r ⟨hs.1.trans hr.1, hr.2⟩
  have he := heat_identify S hS (hsl s hs) (heat_restrict S A i hi hgr hU)
    (heat_restrict S A i hi hgr hv) (funext fun x => congrFun (hU0.trans hv₀.symm) (i x))
  exact hdense.equalizer (slice_cont hU.1 ht) (slice_cont hv.1 ht) (he ht)

/-- Glue at each positive initial time before bundling the physical
solutions. All identifications hold on the full half-open time interval. -/
theorem native_disc_marking_heatfull : nativeDiscMarkingHeatfullContract := by
  intro F _ _ _ U _ _ _ _ _ V _ _ _ _ _ D S A T i hi hd hg hS hsl hshort
  obtain ⟨Q, hQ, _⟩ := native_disc_heat_family A T
    (full_path S A T i hi hd hg hS hsl hshort)
  exact ⟨Q, fun s hs f => ⟨(hQ s hs f).1, (hQ s hs f).2.1⟩, fun s hs f => (hQ s hs f).2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
