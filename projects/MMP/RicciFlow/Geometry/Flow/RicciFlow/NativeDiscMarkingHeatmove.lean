/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

/-! # Restriction of scalar heat and all-clock coherence on the restored locus -/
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

/-- Bounded proper-time solutions with the actual continuous initial values.
This predicate contains no relation with heat on any other carrier. -/
def nativeDiscHeatEvolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (Q : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ f, nativeContinuousHeat S s T (fun t y => Q s t f y) ∧ Q s s f = f

/-- Only uniqueness on the smaller carrier is needed. Derive equality
for every time and test, uniqueness upstairs and coherent physical laws. -/
def nativeDiscMarkingHeatmoveContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (i : U → V) (hi : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i),
    DenseRange i →
    (∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (S.family.metric t).inner x v w = (A.family.metric t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    ∀ P : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ,
      (∀ s ∈ Ioo 0 T, ∀ f : U →ᵇ ℝ, ∀ u, nativeContinuousHeat S s T u → u s = f →
        ∀ t ∈ Ico s T, ∀ x, P s t f x = u t x) →
    ∀ Q, nativeDiscHeatEvolution A T Q →
      (∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ t ∈ Ico s T, ∀ x,
        Q s t f (i x) = P s t (f.compContinuous ⟨i, hi.contMDiff.continuous⟩) x) ∧
      (∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ u, nativeContinuousHeat A s T u → u s = f →
        ∀ t ∈ Ico s T, ∀ y, Q s t f y = u t y) ∧
      ∀ a ∈ Ioo 0 T, ∀ (μ : ℝ → Measure U) (ν : ℝ → Measure V),
        nativeFixedPoleHeat a T μ P → (∀ s ∈ Ico a T, (μ s).map i = ν s) →
        nativeFixedPoleHeat a T ν Q

section Restriction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "JJ" => 𝓘(ℝ, F)
variable {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
  [T2Space U] [SigmaCompactSpace U]
variable {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
  [T2Space V] [SigmaCompactSpace V]

private lemma laplace_move (g : SmoothRiemannianMetric JJ U) (h : SmoothRiemannianMetric JJ V)
    (i : U → V) (hi : IsLocalDiffeomorph JJ JJ ∞ i)
    (hg : ∀ (x : U) (v w : TangentSpace JJ x),
      g.inner x v w = h.inner (i x) (mfderiv JJ JJ i x v) (mfderiv JJ JJ i x w))
    (f : C^∞⟮JJ, V; ℝ⟯) (x : U) :
    ΔG g ⟨f ∘ i, f.contMDiff.comp hi.contMDiff⟩ x = ΔG h f (i x) := by
  have he := laplacian_comp_of_local_isometry_on g h (Phi := i)
    isOpen_univ (fun z => hi z) (fun y _ => hg y)
    isOpen_univ f.contMDiff.contMDiffOn (mem_univ x) (mem_univ _)
  exact (laplacian_levi_eq g (f.contMDiff.comp hi.contMDiff) x).symm.trans
    (he.trans (laplacian_levi_eq h f.contMDiff (i x)))

private lemma heat_restrict {D : RealTimeInterval} (S : SolutionOn (I := JJ) (M := U) D)
    (A : SolutionOn (I := JJ) (M := V) D) {s T : ℝ}
    (i : U → V) (hi : IsLocalDiffeomorph JJ JJ ∞ i)
    (hg : ∀ t ∈ Ioo s T, ∀ (x : U) (v w : TangentSpace JJ x),
      (S.family.metric t).inner x v w = (A.family.metric t).inner (i x)
        (mfderiv JJ JJ i x v) (mfderiv JJ JJ i x w))
    {w : ℝ → V → ℝ} (hw : nativeContinuousHeat A s T w) :
    nativeContinuousHeat S s T (fun r x => w r (i x)) := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod JJ) (𝓘(ℝ, ℝ).prod JJ) ∞
      (fun p : ℝ × U => (p.1, i p.2)) :=
    contMDiff_fst.prodMk (hi.contMDiff.comp contMDiff_snd)
  obtain ⟨u, hu, hue⟩ := hw.2.1
  let v (r : ℝ) : C^∞⟮JJ, U; ℝ⟯ := ⟨u r ∘ i, (u r).contMDiff.comp hi.contMDiff⟩
  refine ⟨hw.1.comp hm.continuous.continuousOn (fun _ a => ⟨a.1, mem_univ _⟩),
    ⟨v, ⟨hu.1.comp hm.contMDiffOn (fun _ a => ⟨a.1, mem_univ _⟩), ?_⟩,
      fun r hr x => hue r hr (i x)⟩, ?_⟩
  · intro r hr x
    have hl : ΔG (S.family.metric r) (v r) x = ΔG (A.family.metric r) (u r) (i x) :=
      laplace_move _ _ i hi (hg r hr) (u r) x
    rw [hl]
    exact hu.2 r hr (i x)
  · intro b hb
    obtain ⟨C, hC⟩ := hw.2.2 b hb
    exact ⟨C, fun t ht x => hC t ht (i x)⟩
end Restriction

/-- Pull back the actual equation, including the trace at the source.
Density gives uniqueness on the larger carrier for every proper clock. -/
theorem native_disc_marking_heatmove : nativeDiscMarkingHeatmoveContract := by
  intro F _ _ _ U _ _ _ _ _ _ _ V _ _ _ _ _ _ _ D S A T i hi hd hg P hp Q hq
  let j : C(U, V) := ⟨i, hi.contMDiff.continuous⟩
  have hcomp (s) (hs : s ∈ Ioo 0 T) (f : V →ᵇ ℝ) (u : ℝ → V → ℝ)
      (hu : nativeContinuousHeat A s T u) (he : u s = f) (t) (ht : t ∈ Ico s T) (x) :
      u t (i x) = P s t (f.compContinuous j) x := by
    have h := heat_restrict S A i hi (fun r hr => hg r ⟨hs.1.trans hr.1, hr.2⟩) hu
    exact (hp s hs _ _ h (funext fun y => congrFun he (i y)) t ht x).symm
  have he (s) (hs : s ∈ Ioo 0 T) (f : V →ᵇ ℝ) (t) (ht : t ∈ Ico s T) (x) :
      Q s t f (i x) = P s t (f.compContinuous j) x :=
    hcomp s hs f _ (hq s hs f).1 (by rw [(hq s hs f).2]) t ht x
  refine ⟨he, ?_, ?_⟩
  · intro s hs f u hu h₀ t ht y
    have hc : Continuous (u t) := continuousOn_univ.mp
      (hu.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ =>
        ⟨ht, mem_univ _⟩))
    exact congrFun (hd.equalizer (Q s t f).continuous hc (funext fun x =>
      (he s hs f t ht x).trans (hcomp s hs f u hu h₀ t ht x).symm)) y
  intro a ha μ ν hμ hν
  have hm := hi.contMDiff.continuous.measurable
  constructor
  · intro s hs
    rw [← hν s hs]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (hμ.1 s hs)
  intro s hs t ht f
  rw [← hν t ⟨hs.1.trans ht.1.le, ht.2⟩, ← hν s hs,
    integral_map hm.aemeasurable (Q s t f).continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) (hμ.2 s hs t ht (f.compContinuous j))
  exact ae_of_all _ (he s ⟨ha.1.trans_le hs.1, hs.2⟩ f t ⟨ht.1.le, ht.2⟩)

end DifferentialGeometry.PDE.RicciFlow
end
