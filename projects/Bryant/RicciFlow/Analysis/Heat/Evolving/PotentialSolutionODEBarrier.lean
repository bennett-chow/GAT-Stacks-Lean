/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionInitialEstimate
import RicciFlow.Analysis.ODE.InitialBarrier
import RicciFlow.Geometry.Operator.ScalarGeneratorAdd

/-! # Exact inhomogeneous barriers for compact potential evolutions -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A static C2 test gives an exact scalar ODE upper barrier for the
canonical potential equation. No time regularity of the original metric,
potential or initial datum is added to the classical solution hypotheses. -/
theorem IsPotentialHeatSolution.le_static_ode_barrier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ ψ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -C ≤ Q t x)
    (hgen : ∀ t ∈ Ioo a b, ∀ x, laplacianSubPotential (g t) (Q t) ψ x ≤ D)
    (hinit : ∀ x, φ x ≤ ψ x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ ψ x + RicciFlow.Analysis.ODE.initialBarrier C D a t := by
  let β := RicciFlow.Analysis.ODE.initialBarrier C D a
  have hβd := RicciFlow.Analysis.ODE.initialBarrier_hasDerivAt C D a
  have hβc : Continuous β :=
    (show Differentiable ℝ β from fun t => (hβd t).differentiableAt).continuous
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let v : ℝ → M → ℝ := fun t x => ψ x + β t - u t x
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    ((hψ.continuous.comp continuous_snd).add (hβc.comp continuous_fst)).continuousOn.sub
      hu.continuous
  have hvspace (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    (hψ.add contMDiff_const).sub (hu.spatialC2 t ht)
  have hvtime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => v r x) (C * β t + D - laplacianSubPotential (g t) (Q t) (u t) x) t := by
    have hd := (hβd t).const_add (ψ x)
    convert hd.sub (hu.equation t ht x) using 1
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x := by
    have he := congrFun (laplacianSubPotential_sub (g t) (Q t)
      (hψ.add (contMDiff_const (c := β t))) (hu.spatialC2 t ht)) x
    have ha := congrFun (laplacianSubPotential_add (g t) (Q t)
      hψ (contMDiff_const (c := β t))) x
    have hc := congrFun (laplacianSubPotential_const (g t) (Q t) (β t)) x
    have hvo : 0 ≤ β t := RicciFlow.Analysis.ODE.initialBarrier_nonneg hC hD ht.1.le
    have hlow := mul_le_mul_of_nonneg_right (hQ t ht x) hvo
    have hb := hgen t ht x
    rw [(hvtime t ht x).deriv]
    change 0 ≤ (C * β t + D - laplacianSubPotential (g t) (Q t) (u t) x) -
      laplacian (LeviCivita (g t)) (g t) (v t) x + Q t x * v t x
    change laplacianSubPotential (g t) (Q t) (v t) x = _ at he
    simp only [Pi.sub_apply, Pi.add_apply] at he ha hc
    rw [ha, hc] at he
    dsimp only [laplacianSubPotential] at he
    dsimp only [laplacianSubPotential] at hb ⊢
    nlinarith
  have hn := compact_potential_supersolution_nonneg G a b C Q v hv hvspace
    (fun t ht x => (hvtime t ht x).differentiableAt) hQ hineq (fun x => by
      dsimp only [v]
      rw [show β a = 0 from RicciFlow.Analysis.ODE.initialBarrier_initial C D a,
        add_zero, hu.initial]
      exact sub_nonneg.mpr (hinit x))
  intro t ht x
  have hh := hn t ht x
  dsimp only [v] at hh
  linarith

/-- The exact scalar ODE bounds the error of a static C2 test on the entire
closed interval, with no short-time restriction. -/
theorem IsPotentialHeatSolution.abs_sub_test_le_ode_barrier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -C ≤ Q t x)
    (hgen : ∀ t ∈ Ioo a b, ∀ x, |laplacianSubPotential (g t) (Q t) φ x| ≤ D) :
    ∀ t ∈ Icc a b, ∀ x, |u t x - φ x| ≤ RicciFlow.Analysis.ODE.initialBarrier C D a t := by
  have hi := hu.le_static_ode_barrier hφ C D hC hD hQ
    (fun t ht x => (le_abs_self _).trans (hgen t ht x)) (fun _ => le_rfl)
  have hn := hu.neg.le_static_ode_barrier hφ.neg C D hC hD hQ ?_ (fun _ => le_rfl)
  · intro t ht x
    have hh := hi t ht x
    have hl := hn t ht x
    simp only [Pi.neg_apply] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t ht x
    have hl := laplacianSubPotential_sub (g t) (Q t) (contMDiff_const (c := (0 : ℝ))) hφ
    change laplacianSubPotential (g t) (Q t) (0 - φ) = _ at hl
    rw [zero_sub, laplacianSubPotential_const] at hl
    have hh := congrFun hl x
    simp only [Pi.sub_apply, mul_zero, zero_sub] at hh
    change laplacianSubPotential (g t) (Q t) (-φ) x ≤ D
    rw [hh]
    exact (neg_le_abs _).trans (hgen t ht x)

end RicciFlow.Analysis.Heat.Evolving
