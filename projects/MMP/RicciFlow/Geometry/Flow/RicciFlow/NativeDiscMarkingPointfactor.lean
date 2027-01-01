/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit

/-! # The physical density on a complex curve -/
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

/-- The conformal factor is the density for physical volume. -/
def nativeDiscPointFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (b g : SmoothRiemannianMetric 𝓘(ℝ, F) Y) : Prop :=
  ∀ (x : Y) (v : TangentSpace 𝓘(ℝ, F) x),
    g.inner x v v = riemannianVolumeDensity b g x * b.inner x v v

/-- Compare both sides of the metric using the same smooth
gauge in the speed equation at every positive proper clock. -/
def nativeDiscMarkingPointfactorContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y),
    Module.finrank ℂ F = 1 → CanonicalKahlerPotential.IsKahler b →
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (R : Y → ℝ) (w : ℝ → Y → ℝ),
      Continuous R → (∀ x, 0 < R x) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        ∀ x, w t x = 2 * Real.log (riemannianVolumeDensity b (g t) x / R x)) →
      (∀ t ∈ Ioo 0 T, nativeDiscPointFactor b (g t)) ∧
      ∀ s ∈ Ioo 0 T, ∀ C : ℝ, (∀ t ∈ Ico s T, ∀ x, |w t x| ≤ C) →
        ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ x : Y,
          ∀ v : TangentSpace 𝓘(ℝ, F) x, l * b.inner x v v ≤ (g t).inner x v v ∧
            (g t).inner x v v ≤ L * b.inner x v v

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
variable [T2Space Y] [SigmaCompactSpace Y]

omit [FiniteDimensional ℂ F] [T2Space Y] [SigmaCompactSpace Y] in
private lemma curve_cross (g : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (hg : CanonicalKahlerPotential.IsKahler g) (x : Y) (v : TangentSpace 𝓘(ℝ, F) x) :
    g.inner x v (canonicalRealTangentJ x v) = 0 := by
  have h := hg.1 x v (canonicalRealTangentJ x v)
  rw [canonicalRealTangentJ_sq, map_neg, g.symm x _ v] at h
  linarith

private lemma curve_factor (b g : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (hd : Module.finrank ℂ F = 1) (hb : CanonicalKahlerPotential.IsKahler b)
    (hg : CanonicalKahlerPotential.IsKahler g) : nativeDiscPointFactor b g := by
  intro x v
  by_cases hv : v = 0
  · simp [hv]
  let u := canonicalRealTangentJ x v
  let e : Fin 2 → TangentSpace 𝓘(ℝ, F) x := ![v, u]
  have h₀ := b.pos x v hv
  have h₁ := g.pos x v hv
  have hi : LinearIndependent ℝ e := by
    rw [linearIndependent_fin2]
    constructor
    · change u ≠ 0
      intro hu
      have h : b.inner x u u = b.inner x v v := hb.1 x v v
      simp only [hu, _root_.map_zero] at h
      exact h₀.ne h
    intro a ha
    change a • u = v at ha
    have h := congrArg (b.inner x v) ha
    rw [map_smul, show b.inner x v u = 0 from curve_cross b hb x v, smul_zero] at h
    exact h₀.ne h
  have hr : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) x) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ F
    rw [← Module.finrank_mul_finrank ℝ ℂ F, hd, Complex.finrank_real_complex,
      Fintype.card_fin, mul_one]
  let B := basisOfLinearIndependentOfCardEqFinrank' e hi hr
  have he : ⇑B = e := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hdet (m : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (hm : CanonicalKahlerPotential.IsKahler m) :
      (MixedTrace.metricGram m x B).det = m.inner x v v ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [MixedTrace.metricGram, he, e, u, hm.1, curve_cross m hm, sq]
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio b g x B, hdet b hb, hdet g hg,
    ← div_pow, Real.sqrt_sq (div_pos h₁ h₀).le, div_mul_cancel₀ _ h₀.ne']
end

/-- Bound the logarithm of the density on a positive tail.
The loss from the fixed gauge is independent of the terminal clock. -/
theorem native_disc_marking_pointfactor : nativeDiscMarkingPointfactorContract := by
  intro F _ _ _ Y _ _ _ _ _ b hd hb g T R w hc hp hg
  have hfac (t) (ht : t ∈ Ioo 0 T) := curve_factor b (g t) hd hb (hg t ht).1
  refine ⟨hfac, ?_⟩
  intro s hs C hC
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hc.log (fun x => (hp x).ne')).continuousOn
  refine ⟨Real.exp (-C / 2 - A), Real.exp (C / 2 + A), Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro t ht x v
  have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans_le ht.1, ht.2⟩
  have hr := riemannianVolumeDensity_pos b (g t) x
  have hw := (hg t ht').2 x
  rw [Real.log_div hr.ne' (hp x).ne'] at hw
  have ha := hA x (mem_univ _)
  rw [Real.norm_eq_abs] at ha
  have hl := abs_le.mp ha
  have hu := abs_le.mp (hC t ht x)
  have hv : 0 ≤ b.inner x v v := by
    by_cases h : v = 0
    · simp [h]
    exact (b.pos x v h).le
  rw [hfac t ht' x v]
  exact ⟨mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le hr).mp (by linarith)) hv,
    mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hr).mp (by linarith)) hv⟩

end DifferentialGeometry.PDE.RicciFlow
end
