/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLiftpoint
import DifferentialGeometry.Topology.Manifold.OpenEmbedding

/-! # The common regular open inside the actual source -/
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

/-- Pointwise convergence of the actual metric on an open, in fixed
tangent slots at every point. -/
def nativeDiscPointMetricLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (Z : TopologicalSpace.Opens V)
    (k : SmoothRiemannianMetric 𝓘(ℝ, F) Z) : Prop :=
  ∀ (y : Z) (v w : TangentSpace 𝓘(ℝ, F) y),
    Tendsto (fun t => ((h t).restrictOpen Z).inner y v w) (𝓝[<] T) (𝓝 (k.inner y v w))

/-- Construct the terminal regular open and its smooth metric on the
larger carrier from the proper pullbacks and the small terminal limit. -/
def nativeDiscMarkingPointmetricContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (W : TopologicalSpace.Opens U) (k : SmoothRiemannianMetric 𝓘(ℝ, F) W)
    (T : ℝ) (i : U → V), 0 < T → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → Function.Injective i →
    (∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (g t).inner x v w = (h t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    nativeDiscPointMetricLimit g T W k →
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i ∧
    ∃ (Z : TopologicalSpace.Opens V) (e : W ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Z)
      (k' : SmoothRiemannianMetric 𝓘(ℝ, F) Z),
      (∀ x, (e x).val = i x.val) ∧ nativeDiscPointMetricLimit h T Z k' ∧
      (∀ l, nativeDiscPointMetricLimit h T Z l → l = k') ∧
      ∀ (x : W) (v w : TangentSpace 𝓘(ℝ, F) x),
        k.inner x v w = k'.inner (e x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x w)

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric

/-- Positivity at one proper time gives the immersion. Restrict it
once and use the same inverse chart for every remaining time. -/
theorem native_disc_marking_pointmetric : nativeDiscMarkingPointmetricContract := by
  intro F _ _ _ U _ _ _ _ V _ _ _ _ g h W k T i hT hi hj he hk
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hT
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := by
    refine isLocalDiffeomorph_of_injective_mfderiv i hi ?_ rfl
    intro x v w hvw
    by_contra hne
    have hp : 0 < (g t).inner x (v - w) (v - w) :=
      (g t).pos x (v - w) (sub_ne_zero.mpr hne)
    rw [he t ⟨ht₁, ht₂⟩, map_sub, hvw, sub_self, _root_.map_zero] at hp
    exact lt_irrefl _ hp
  let j := fun x : W => i x.val
  have hl : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j :=
    isLocalDiffeomorph_restrict_open W (hloc.isLocalDiffeomorphOn W)
  have hin : Function.Injective j := hj.comp Subtype.val_injective
  let Z := hl.image
  let e := diffeomorphOntoImage j hl hin
  let k' := Diffeomorph.pullbackMetricCross k e.symm
  have heq (s) (hs : s ∈ Ioo 0 T) :
      Diffeomorph.pullbackMetricCross ((g s).restrictOpen W) e.symm = (h s).restrictOpen Z := by
    apply (Diffeomorph.pullbackMetricCross_symm_eq_iff (Φ := e)).mp
    change pullbackMetricOfInjectiveLocalDiffeomorph (h s) j hl hin = (g s).restrictOpen W
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, SmoothRiemannianMetric.restrictOpen_inner]
    have hm : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) j x = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x.val := by
      change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (i ∘ (Subtype.val : W → U)) x = _
      rw [mfderiv_comp x (hi.mdifferentiableAt (by decide))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)),
        mfderiv_subtype_val]
      rfl
    rw [hm]
    exact (he s hs x.val v w).symm
  have hlim : nativeDiscPointMetricLimit h T Z k' := by
    intro y v w
    unfold k'
    rw [Diffeomorph.pullbackMetricCross_inner]
    apply (hk (e.symm y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e.symm y v)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e.symm y w)).congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with r hr
    rw [← heq r hr, Diffeomorph.pullbackMetricCross_inner]
  refine ⟨hloc, Z, e, k', fun _ => rfl, hlim, ?_, ?_⟩
  · intro l hl'
    apply SmoothRiemannianMetric.ext_inner
    exact fun y v w => tendsto_nhds_unique (hl' y v w) (hlim y v w)
  intro x v w
  have he' : Diffeomorph.pullbackMetricCross k' e = k :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr rfl
  exact (congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, F) W => m.inner x v w) he'.symm).trans
    (Diffeomorph.pullbackMetricCross_inner k' e x v w)

end DifferentialGeometry.PDE.RicciFlow
end
