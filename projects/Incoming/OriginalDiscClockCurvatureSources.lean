/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockCurvature
import OriginalDiscClockSpeedSources

/-! # Affine potential and curvature inputs for the given flow -/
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

/-- Recover the affine potential predicate and the curvature
bound used by the heat and trace theorems on the same flow. -/
def nativeDiscCurvatureRestartContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ {I : RealTimeInterval} (S : SolutionOn (I := II) (M := M) I)
    (f v : ℝ → C^∞⟮II, M; ℝ⟯) (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ),
    IsSolutionOn S → Ioo 0 T ⊆ I.regular →
    nativeDiscAffineClockPath h f S.family.metric R A χ T →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    (∀ t ∈ Ioo 0 T, DifferentialForm.exteriorDerivative
      (canonicalFundamentalForm (S.family.metric t)) = 0) →
    (∀ t ∈ Ioo 0 T, ∀ x, v t x = 2 * Real.log
      (riemannianVolumeDensity h (S.family.metric t) x / R x)) →
    (∀ Y ∈ ({f, v} : Set (ℝ → C^∞⟮II, M; ℝ⟯)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Y p.1 p.2) (Ioo 0 T ×ˢ univ)) →
    let d : ℝ := Module.finrank ℝ E
    (∀ t ∈ Ioo 0 T, ∀ x, -(d / (2 * t)) ≤ S.scalar t x) ∧
    ∀ s ∈ Ioo 0 T, nativeAffinePotentialPath S s T f v ∧
      ∀ t ∈ Ico s T, ∀ x, -(d / (2 * s)) ≤ S.scalar t x

/-- Differentiate the physical density before restricting
time. The same given velocity supplies every cap and every
derivative of the potential on all positive restarts. -/
theorem native_disc_curvature_restart (h : SmoothRiemannianMetric II M) :
    nativeDiscCurvatureRestartContract h := by
  intro I S f v R A χ T hS hr hp hend hc he hs d
  have hlog (t) (ht : t ∈ Ioo 0 T) (x) : v t x =
      2 * Real.log (riemannianVolumeDensity h (S.family.metric t) x) +
        -(2 * Real.log (R x)) := by
    rw [he t ht x, Real.log_div (riemannianVolumeDensity_pos _ _ _).ne' (hp.2.1 x).ne']
    ring
  have hd (x : M) (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun r => v r x) (-2 * S.scalar t x) t := by
    have hρ := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS h (hr ht) x
    have hn := (riemannianVolumeDensity_pos h (S.base.metric t) x).ne'
    have h₁ := (hρ.log hn).const_mul 2
    rw [mul_div_cancel_right₀ _ hn, mul_neg, ← neg_mul] at h₁
    apply (h₁.add_const (-(2 * Real.log (R x)))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hlog u hu x
  have hcurv (x : M) := native_disc_clock_curvature T d
    (fun t => 2 * Real.log (riemannianVolumeDensity h (S.family.metric t) x / R x))
    (fun t => S.scalar t x) (Nat.cast_nonneg _)
    (native_disc_affine_concavity h f S.family.metric R A χ T hp x).2.1
    (fun t ht => (hd x t ht).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using (he u hu x).symm))
  refine ⟨fun t ht x => (hcurv x t ht).1, ?_⟩
  intro s hs'
  have sub (t : ℝ) (ht : t ∈ Ico s T) : t ∈ Ioo 0 T := ⟨hs'.1.trans_le ht.1, ht.2⟩
  have sub' : Ioo s T ⊆ Ioo 0 T := fun _ ht => ⟨hs'.1.trans ht.1, ht.2⟩
  obtain ⟨B, hB, hbound, hspeed⟩ :=
    native_disc_affine_speed h f S.family.metric R A χ T hp hend s hs'
  refine ⟨?_, fun t ht x => (hcurv x t (sub t ht)).2 s ⟨hs'.1, ht.1⟩⟩
  refine ⟨sub'.trans hr, fun t ht => ⟨(hp.2.2.2.1 t (sub' ht)).1, hc t (sub' ht)⟩,
    ?_, ?_, ⟨h, fun x => -(2 * Real.log (R x)), fun t ht => hlog t (sub' ht)⟩,
    ⟨A, χ, fun t ht => (hp.2.2.2.1 t (sub' ht)).2⟩,
    ⟨B, hB.le, fun t ht x => (hbound t ht x).1⟩, ?_⟩
  · intro Y hY
    exact ⟨(hs Y hY).continuousOn.mono (fun z hz => ⟨sub _ hz.1, hz.2⟩),
      (hs Y hY).mono (fun z hz => ⟨sub' hz.1, hz.2⟩)⟩
  · intro t ht x
    rw [he t (sub' ht) x]
    exact hp.2.2.1 t (sub' ht) x
  · intro b hb
    have hg := sub_pos.mpr hb.2
    refine ⟨B + B / (T - b), by positivity, ?_⟩
    intro t ht x
    rw [he t ⟨hs'.1.trans_le ht.1, ht.2.trans_lt hb.2⟩ x]
    exact hspeed b ⟨hb.1.le, hb.2⟩ t ht x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_curvature_restart))

end DifferentialGeometry.PDE.RicciFlow
end
