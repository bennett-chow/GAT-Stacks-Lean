/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Metric.VectorField.SmoothGlobalExtension
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatfull

/-! # Ricci flow across the restored regular locus -/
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

/-- Joint smoothness of the actual ambient metric on positive proper times.
This is a regularity condition and contains no evolution equation. -/
def nativeDiscJointMetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun p : ℝ × V => (⟨p.2, (h p.1).inner p.2⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
      (fun y => TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)))
    (Ioo 0 T ×ˢ univ)

/-- The physical Ricci flow equation descends along a time-independent
dense local diffeomorphism preserving the metric at each interior time. -/
def nativeDiscMarkingHeatflowContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V), IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → DenseRange i →
    (∀ t ∈ Ioo 0 T, ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      (g t).inner x v w = (h t).inner (i x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D := { base := { metric := g } }
    let A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D := { base := { metric := h } }
    IsSolutionOn S → nativeDiscJointMetric h T → IsSolutionOn A

/-- Transport at image points uses fixed tangent vectors and the naturality
of Ricci. Equality of the derivatives then extends by spatial density. -/
theorem native_disc_marking_heatflow : nativeDiscMarkingHeatflowContract := by
  intro F _ _ _ U _ _ _ _ _ V _ _ _ _ _ T t₀ ht₀ g h i hi hd hp D S A hS hj
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hs := metricFamilySmoothOn_of_contMDiffOn D h hj
  apply isSolutionOn_of_joint_metric D isOpen_Ioo.uniqueDiffOn h hj
  intro t ht y v w
  have ht' : t ∈ Ioo 0 T := ht
  have heq : localPullMetric (h t) i hi = g t := by
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    rw [localPullMetric_inner]
    exact (hp t ht' x a b).symm
  have hder (x : U) (a b : TangentSpace 𝓘(ℝ, F) (i x)) :
      HasDerivAt (fun r => (h r).inner (i x) a b)
        (-2 * ricciTensor (h t) (i x) a b) t := by
    let L := hi.mfderivToContinuousLinearEquiv (by simp) x
    have hL : (L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (i x)) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x := hi.mfderivToContinuousLinearEquiv_coe (by simp) x
    have hl (z : TangentSpace 𝓘(ℝ, F) (i x)) :
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x (L.symm z) = z := by
      rw [← hL]
      exact L.apply_symm_apply z
    have hr := ricciTensor_localPull (h t) i hi x (L.symm a) (L.symm b)
    rw [heq, hl, hl] at hr
    rw [← hr]
    have hu : HasDerivAt (fun r => (g r).inner x (L.symm a) (L.symm b))
        (-2 * ricciTensor (g t) x (L.symm a) (L.symm b)) t := by
      simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, S,
        metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
          metricDerivAt S hS ⟨t, ht⟩ x (L.symm a) (L.symm b)
    apply hu.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
    rw [hp r hr, hl, hl]
  obtain ⟨X, hX, hx⟩ := exists_contMDiff_vectorField_eq (I := 𝓘(ℝ, F)) y v
  obtain ⟨Y, hY, hy⟩ := exists_contMDiff_vectorField_eq (I := 𝓘(ℝ, F)) y w
  let R := fun z => deriv (fun r => (h r).inner z) t (X z) (Y z)
  let B := fun z => -2 * ricciTensor (h t) z (X z) (Y z)
  have hR : Continuous R := by
    have hm : MapsTo (fun z : V => (t, z)) univ (D.regular ×ˢ (univ : Set V)) :=
      fun z _ => ⟨ht, mem_univ z⟩
    have hc := continuousOn_univ.mp (hs.contMDiffOn_inner_time_deriv.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hm)
    have hpair : Continuous (fun z : V =>
        (⟨z, R z⟩ : TotalSpace ℝ (Bundle.Trivial V ℝ))) :=
      hc.clm_bundle_apply₂ (F₁ := F) (F₂ := F) hX.continuous hY.continuous
    apply continuous_iff_continuousAt.mpr
    intro z
    have h := hpair.continuousAt (x := z)
    rw [FiberBundle.continuousAt_totalSpace] at h
    exact h.2
  have hB : Continuous B :=
    continuous_const.mul (ricciTensor_pairing_contMDiff (h t) hX hY).continuous
  have hRB : R = B := hd.equalizer hR hB (funext fun x =>
    (hs.hasDerivAt_inner ht (i x) (X (i x)) (Y (i x))).unique (hder x _ _))
  have h := congrFun hRB y
  dsimp only [R, B] at h
  rw [hx, hy] at h
  rw [← h]
  exact (hs.hasDerivAt_inner ht y v w).hasDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow
end
