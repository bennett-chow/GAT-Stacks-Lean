/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TwoPointComparison
/-!
# One-point past-contact comparison and viscosity subsolutions

Tests at the terminal endpoint use a neighborhood restricted to past times.
The initial time is excluded. Ordinary derivatives of smooth test germs are used,
and continuity of the represented subsolution is a separate producer obligation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual time derivative minus the metric Laplacian. -/
def heatOperator (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x

/-- Past contact comparison, including a closed terminal time. The initial
time is excluded by a<t, as required for one-sided time derivative ordering. -/
theorem heatOperator_le_of_past_min
    (g : ℝ → SmoothRiemannianMetric I M) {b ψ : ℝ → M → ℝ}
    {a t : ℝ} {x : M} (hat : a < t) (hx : I.IsInteriorPoint x)
    (hbt : DifferentiableAt ℝ (fun s => b s x) t)
    (hψt : DifferentiableAt ℝ (fun s => ψ s x) t)
    (hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) x)
    (hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ t) x)
    (hmin : IsLocalMinOn (fun p : ℝ × M => b p.1 p.2 - ψ p.1 p.2)
      {p | p.1 ∈ Icc a t} (t, x)) :
    heatOperator g b t x ≤ heatOperator g ψ t x := by
  have htmin : IsLocalMinOn (fun s => b s x - ψ s x) (Icc a t) t :=
    hmin.comp_continuousOn (g := fun s => (s,x)) (fun s hs => hs)
      (by fun_prop) ⟨hat.le,le_rfl⟩
  have htmin' : IsLocalMinOn (fun s => b s x - ψ s x) (Iic t) t := by
    simpa only [IsLocalMinOn,nhdsWithin_Icc_eq_nhdsLE hat] using htmin
  have hxmini := hmin.comp_continuousOn (g := fun y => (t,y))
    (s := univ) (fun _ _ => ⟨hat.le,le_rfl⟩) (by fun_prop) (mem_univ x)
  have hxmin : IsLocalMin (fun y => b t y - ψ t y) x := by
    simpa only [IsLocalMinOn,IsLocalMin,nhdsWithin_univ,Function.comp_def] using hxmini
  have htime := htmin'.deriv_nonpos_Iic (hbt.sub hψt)
  rw [deriv_fun_sub hbt hψt] at htime
  have hmc : IsMetricCompatible (I := I) (LeviCivita (g t)) (g t) := by
    simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible (g t)
  have hlap := laplacian_le_of_isLocalMin_sub (LeviCivita (g t)) (g t)
    hmc hx hbx hψx hxmin
  unfold heatOperator
  linarith

/-- A smooth lower support with nonpositive heat operator controls every
smooth upper test touching the continuous function from past times. -/
theorem heatOperator_upper_test_of_lower_support
    (g : ℝ → SmoothRiemannianMetric I M) {u b ψ : ℝ → M → ℝ}
    {a t c : ℝ} {x : M} (hat : a < t) (hx : I.IsInteriorPoint x)
    (hbt : DifferentiableAt ℝ (fun s => b s x) t)
    (hψt : DifferentiableAt ℝ (fun s => ψ s x) t)
    (hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) x)
    (hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ t) x)
    (hbu : b t x = u t x) (hψu : ψ t x = u t x)
    (hlower : ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x),
      b p.1 p.2 ≤ u p.1 p.2)
    (hupper : ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x),
      u p.1 p.2 ≤ ψ p.1 p.2)
    (hbound : heatOperator g b t x ≤ c) :
    heatOperator g ψ t x ≤ c := by
  apply le_trans _ hbound
  apply heatOperator_le_of_past_min g hat hx hψt hbt hψx hbx
  change ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x),
    ψ t x - b t x ≤ ψ p.1 p.2 - b p.1 p.2
  filter_upwards [hlower,hupper] with p hp hq
  rw [hbu,hψu,sub_self]
  exact sub_nonneg.mpr (hp.trans hq)

/-- Viscosity subsolution on (a,b], tested by upper contacts from the past.
Continuity of the represented function is supplied separately by producers.
The tests have an ordinary time derivative and a twice differentiable spatial
germ; jointly C1,2 tests are included. No equation is asserted at the initial time. -/
def IsViscosityHeatSubsolutionOn (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Ioc a b, ∀ x, ∀ ψ : ℝ → M → ℝ,
    DifferentiableAt ℝ (fun s => ψ s x) t →
    ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ t) x →
    ψ t x = u t x →
    (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x),
      u p.1 p.2 ≤ ψ p.1 p.2) →
    heatOperator g ψ t x ≤ 0

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
theorem isViscosityHeatSubsolutionOn_of_lower_supports
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {a b : ℝ}
    (hsupport : ∀ t ∈ Ioc a b, ∀ x, ∃ v : ℝ → M → ℝ,
      v t x = u t x ∧ DifferentiableAt ℝ (fun s => v s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) 2 (v t) x ∧
      (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x), v p.1 p.2 ≤ u p.1 p.2) ∧
      heatOperator g v t x ≤ 0) : IsViscosityHeatSubsolutionOn g u a b := by
  intro t ht x ψ hψt hψs hψu hupper
  obtain ⟨v,hv,hvt,hvs,hlower,hbound⟩ := hsupport t ht x
  exact heatOperator_upper_test_of_lower_support g ht.1 (BoundarylessManifold.isInteriorPoint (I :=
    I) (x := x))
    hvt hψt hvs hψs hv hψu hlower hupper hbound


end DifferentialGeometry.Analysis.Parabolic
