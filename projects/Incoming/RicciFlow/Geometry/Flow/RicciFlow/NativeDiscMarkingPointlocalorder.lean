/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointenlarge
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

/-! # Horizontal and volume bounds across smooth resolution centers -/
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

/-- A compact quadratic comparison in the original smooth metric at one fixed
proper clock. Positivity of the horizontal form is local to the compact. -/
def nativeDiscPointLocalOrder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (B : Form F V 2) (T τ : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ K : Set V, IsCompact K → (∀ x ∈ K, PosAt B x) →
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) y,
      l * (h τ).inner y v v ≤ (h t).inner y v v ∧
        (h t).inner y v v ≤ L * (h τ).inner y v v

/-- The dense comparison and speed ceiling determine the full horizontal
bound and a compact physical volume ceiling through the terminal time. -/
def nativeDiscMarkingPointlocalorderContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (B : Form F V 2)
    (ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (T τ N : ℝ) (D : V → ℝ),
    τ ∈ Ioo 0 T → 0 < N → (∀ y, 0 < D y) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
    (∀ t ∈ Ioo 0 T, ∀ y, ν t y = 2 * Real.log (N * chartDensity (h t) y y / D y)) →
    ∀ {U : Type*} (i : U → V), DenseRange i →
    (∀ s ∈ Ioo 0 T, ∃ c A : ℝ, 0 < c ∧ ∀ t ∈ Ico s T, ∀ x,
      ν t (i x) ≤ A ∧ ∀ v : TangentSpace 𝓘(ℝ, F) (i x),
        c * B (i x) ![v, J (i x) v] ≤ (h t).inner (i x) v v) →
    ∀ s ∈ Ioo 0 T, ∃ c : ℝ, 0 < c ∧
      (∀ t ∈ Ico s T, ∀ y, ∀ v : TangentSpace 𝓘(ℝ, F) y,
        c * B y ![v, J y v] ≤ (h t).inner y v v) ∧
      ∀ K : Set V, IsCompact K →
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico s T, ∀ y ∈ K,
          riemannianVolumeDensity (h τ) (h t) y ≤ C

open private clock_form_square from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets

private lemma dense_horizontal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    {U : Type*} (i : U → V) (hd : DenseRange i) (B A : Form F V 2) (c : ℝ)
    (h : ∀ x, ∀ v : TangentSpace 𝓘(ℝ, F) (i x),
      c * B (i x) ![v, J (i x) v] ≤ A (i x) ![v, J (i x) v])
    (y : V) (v : TangentSpace 𝓘(ℝ, F) y) : c * B y ![v, J y v] ≤ A y ![v, J y v] := by
  have hmem := (chartAt F y).open_source.mem_nhds (mem_chart_source F y)
  have hb := (clock_form_square B y v).continuousOn.continuousAt hmem
  have ha := (clock_form_square A y v).continuousOn.continuousAt hmem
  have hle := le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds (x := c) |>.mul hb) ha
    ((mem_closure_iff_frequently.mp (hd y)).mono (by
      rintro _ ⟨x, rfl⟩
      exact h x _))
  have he := TangentBundle.symmL_trivializationAt (𝕜 := ℝ)
    (I := 𝓘(ℝ, F)) (mem_chart_source F y)
  rw [mfderivWithin_range_extChartAt_symm] at he
  simp only [he] at hle
  exact hle

/-- Take limits at each fixed proper time in a single smooth frame.
The normalization of the scalar density cancels at the reference clock.
The fixed speed has a compact bound without any terminal regularity. -/
theorem native_disc_marking_pointlocalorder :
    nativeDiscMarkingPointlocalorderContract := by
  intro F _ _ _ V _ _ _ _ _ h B ν T τ N D hτ hN hD hk he U i hd hb s hs
  obtain ⟨c, A, hc, ha⟩ := hb s hs
  have htime (t) (ht : t ∈ Ico s T) : t ∈ Ioo 0 T := ⟨hs.1.trans_le ht.1, ht.2⟩
  refine ⟨c, hc, ?_, ?_⟩
  · intro t ht y v
    have hh := (hk t (htime t ht)).1
    have h₀ (x) (u : TangentSpace 𝓘(ℝ, F) x) :
        canonicalFundamentalForm (h t) x ![u, J x u] = (h t).inner x u u := by
      rw [canonicalFundamentalForm_apply _ hh, hh]
    rw [← h₀]
    refine dense_horizontal i hd B _ c ?_ y v
    intro x u
    rw [h₀]
    exact (ha t ht x).2 u
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (ν τ).contMDiff.continuous.continuousOn
  refine ⟨Real.exp ((A + R) / 2), Real.exp_pos _, ?_⟩
  intro t ht y hy
  have hv : ν t y ≤ A := le_of_tendsto_of_frequently ((ν t).contMDiff.continuous.tendsto y)
    ((mem_closure_iff_frequently.mp (hd y)).mono (by
      rintro _ ⟨x, rfl⟩
      exact (ha t ht x).1))
  have hr : -(ν τ y) ≤ R :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans (hR y hy))
  have hx := mem_chart_source F y
  have hp (u) := chartDensity_pos (h u) y hx
  have hv' (u) (hu : u ∈ Ioo 0 T) := he u hu y
  have hlog (u) (hu : u ∈ Ioo 0 T) :
      ν u y = 2 * (Real.log N + Real.log (chartDensity (h u) y y) - Real.log (D y)) := by
    rw [hv' u hu, Real.log_div (mul_pos hN (hp u)).ne' (hD y).ne',
      Real.log_mul hN.ne' (hp u).ne']
  apply (Real.log_le_iff_le_exp (riemannianVolumeDensity_pos _ _ _)).mp
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ y hx,
    Real.log_div (hp t).ne' (hp τ).ne']
  linarith only [hlog t (htime t ht), hlog τ hτ, hv, hr]

end DifferentialGeometry.PDE.RicciFlow
end
