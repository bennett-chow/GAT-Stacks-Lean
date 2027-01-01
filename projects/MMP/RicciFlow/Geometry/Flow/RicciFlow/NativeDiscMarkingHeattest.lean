/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUniformCauchy
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

/-! # Uniform compact heat tests on the restored regular locus -/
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

/-- A proper-slab test, fixed before the observation time or the
bounded measurable difference, with physical volumes throughout. -/
def nativeDiscHeatControl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V] [SigmaCompactSpace V] {D : RealTimeInterval}
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ) : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let g := A.family.metric
  let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) V (g t)
  Ioo 0 T ⊆ D.regular ∧ (∀ t ∈ Ioo 0 T, IsFiniteMeasure (μ t)) ∧
  ∀ s c : ℝ, 0 < s → s < c → c < T → ∃ K : ℝ, 0 ≤ K ∧
    (∀ r ∈ Ioo s c, ∀ y, -K ≤ metricScalarAt (g r) y) ∧
    ∀ B ε : ℝ, 0 < ε → ∃ (χ : C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (L : ℝ), 0 ≤ L ∧
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ r ∈ Ioo s c, (∫ x, |ΔG (g r) χ x| ∂μ r) ≤ L) ∧
      ∀ t ∈ Ico s c, ∀ d : V → ℝ, Measurable d → (∀ x, |d x| ≤ 2 * B) →
        Real.exp (-K * (t - s)) * (∫ x, χ x * d x ^ 2 ∂μ t) ≤ (t - s) * ((2 * B) ^ 2 * L) →
        (∫ x, d x ^ 2 ∂μ t) < ε

/-- The logarithm is required only on the smaller locus. Transfer
its compact scalar tests using the actual tensor pullback. -/
def nativeDiscMarkingHeattestContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Nontrivial F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [Nonempty U] [PreconnectedSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (i : U → V), IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → Function.Injective i →
    nativeDiscPrincipalRange F (range i) →
    (∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (S.family.metric t).inner x v w = (A.family.metric t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    IsSolutionOn S → Ioo 0 T ⊆ D.regular →
    (∀ t ∈ Ioo 0 T, IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, F) U (S.family.metric t))) →
    (∀ s c : ℝ, 0 < s → s < c → c < T → slabLogLaplacian S s (c - s) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    nativeDiscHeatControl A T

open private lift_test from RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit
open private laplace_move from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric

section Tests
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
variable {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
local notation "JJ" => 𝓘(ℝ, F)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V] in
private lemma carry_test [T2Space V] (i : U → V) (hi : IsLocalDiffeomorph JJ JJ ∞ i)
    (hj : Function.Injective i) (χ : C^∞⟮JJ, U; ℝ⟯) (hc : HasCompactSupport χ)
    (hb : ∀ x, χ x ∈ Icc 0 1) :
    ∃ η : C^∞⟮JJ, V; ℝ⟯, HasCompactSupport η ∧ (∀ y, η y ∈ Icc 0 1) ∧
      ∀ x, η (i x) = χ x := by
  let e := diffeomorphOntoImage i hi hj
  let f : C^∞⟮JJ, hi.image; ℝ⟯ := ⟨χ ∘ e.symm, χ.contMDiff.comp e.symm.contMDiff⟩
  have hf : HasCompactSupport f := hc.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨η, hη, _, hp, he⟩ := lift_test hi.image f hf (fun y => hb (e.symm y))
  refine ⟨η, hη, hp, fun x => ?_⟩
  have ha := he (e x)
  change η (i x) = χ (e.symm (e x)) at ha
  rwa [e.symm_apply_apply] at ha

variable [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V]

omit [SigmaCompactSpace V] in
private lemma carry_scalar [Nontrivial F] (g : SmoothRiemannianMetric JJ U)
    (h : SmoothRiemannianMetric JJ V) (i : U → V) (hi : IsLocalDiffeomorph JJ JJ ∞ i)
    (hj : Function.Injective i) (hd : DenseRange i)
    (hg : ∀ (x : U) (v w : TangentSpace JJ x),
      g.inner x v w = h.inner (i x) (mfderiv JJ JJ i x v) (mfderiv JJ JJ i x w))
    (K : ℝ) (hk : ∀ x, -K ≤ metricScalarAt g x) : ∀ y, -K ≤ metricScalarAt h y := by
  let : NeZero (Module.finrank ℝ F) := ⟨Module.finrank_pos.ne'⟩
  have he : scaleMetric 1 zero_lt_one h = h := by
    apply SmoothRiemannianMetric.ext_inner
    rw [scaleMetric_one]
    exact fun _ _ _ => rfl
  have hpull : g = pullbackMetricOfInjectiveLocalDiffeomorph h i hi hj := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner]
    exact hg x v w
  intro y
  refine hd.induction_on y (isClosed_le continuous_const (metricScalar_smooth h).continuous) ?_
  intro x
  have hs := metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale h i hi hj
    1 zero_lt_one x
  rw [he, ← hpull, div_one] at hs
  exact (hk x).trans_eq hs

private lemma carry_laplace (g : SmoothRiemannianMetric JJ U)
    (h : SmoothRiemannianMetric JJ V) (i : U → V) (hi : IsLocalDiffeomorph JJ JJ ∞ i)
    (hg : ∀ (x : U) (v w : TangentSpace JJ x),
      g.inner x v w = h.inner (i x) (mfderiv JJ JJ i x v) (mfderiv JJ JJ i x w))
    (χ : C^∞⟮JJ, U; ℝ⟯) (η : C^∞⟮JJ, V; ℝ⟯) (he : ∀ x, η (i x) = χ x) :
    ∀ x, ΔG h η (i x) = ΔG g χ x := by
  have he' : (⟨η ∘ i, η.contMDiff.comp hi.contMDiff⟩ : C^∞⟮JJ, U; ℝ⟯) = χ := by
    ext x
    exact he x
  intro x
  exact (laplace_move g h i hi hg η x).symm.trans (congrArg (fun u => ΔG g u x) he')
end Tests

/-- Test on the ambient space, but estimate every integral by restriction.
Compact support is preserved by extension through the open image. -/
theorem native_disc_marking_heattest : nativeDiscMarkingHeattestContract := by
  intro F _ _ _ _ U _ _ _ _ _ _ _ V _ _ _ _ _ _ D S A T i hi hj hp hg hS hr hfin hslab
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) U (S.family.metric t)
  let ν := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) V (A.family.metric t)
  have he (t) (ht : t ∈ Ioo 0 T) :
      DenseRange i ∧ MeasurableEmbedding i ∧ MeasurePreserving i (μ t) (ν t) := by
    obtain ⟨_, hd, hm, hv, _⟩ :=
      native_disc_marking_restore (S.family.metric t) (A.family.metric t) i hi hj hp (hg t ht)
    exact ⟨hd, hm, hv⟩
  have hi' (t) (ht : t ∈ Ioo 0 T) (f : V → ℝ) :
      (∫ y, f y ∂ν t) = ∫ x, f (i x) ∂μ t := by
    rw [← (he t ht).2.2.map_eq, (he t ht).2.1.integral_map]
  refine ⟨hr, ?_, ?_⟩
  · intro t ht
    change IsFiniteMeasure (ν t)
    rw [← (he t ht).2.2.map_eq]
    have : IsFiniteMeasure (μ t) := hfin t ht
    infer_instance
  intro s c hs h hc
  obtain ⟨hl, K, hk, hK⟩ := hslab s c hs h hc
  have hs' : s ∈ Ioo 0 T := ⟨hs, h.trans hc⟩
  have hsub : Ico s c ⊆ Ioo 0 T := fun _ ht => ⟨hs.trans_le ht.1, ht.2.trans hc⟩
  refine ⟨K, hk, fun t ht => carry_scalar _ _ i hi hj (he s hs').1
    (hg t (hsub (Ioo_subset_Ico_self ht))) K (hK t ht), ?_⟩
  intro B ε hε
  obtain ⟨χ, L, hL, hχ, hχb, hcost, htest⟩ :=
    native_uniform_heat_test S hS s c K B h (hsub.trans hr) hk hK hl (hfin s hs') ε hε
  obtain ⟨η, hη, hηb, heq⟩ := carry_test i hi hj χ hχ hχb
  refine ⟨η, L, hL, hη, hηb, ?_, ?_⟩
  · intro t ht
    have ht' := hsub (Ioo_subset_Ico_self ht)
    rw [hi' t ht']
    simp only [carry_laplace _ _ i hi (hg t ht') χ η heq]
    exact hcost t ht
  intro t ht d hd hb he'
  rw [hi' t (hsub ht)] at he' ⊢
  simp only [heq] at he'
  exact htest t ht (d ∘ i) (hd.comp (he s hs').2.1.measurable) (fun x => hb (i x)) he'

end DifferentialGeometry.PDE.RicciFlow
end
