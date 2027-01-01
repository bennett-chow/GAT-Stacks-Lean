/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationFactors
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Differentiated

/-! # Curvature in a radial soliton direction

The antisymmetrized first covariant derivative of Ricci gives precisely the
curvature contracted with the outward potential gradient. Thus the scaled
curvature estimates on a spherical end give the extra half power for all
radial curvature entries used by Brendle and Zhao–Zhu.
-/

noncomputable section
open Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The soliton Codazzi identity with all signs in the repository curvature convention. -/
theorem SteadySolitonEquations.curvature_gradient (hs : SteadySolitonEquations g f) (x : M)
    (v w z : TangentSpace I₄ x) :
    metricRm04StandardAt g x v w z (gradFun g f x) =
      metricNabla0S g (metricRicci g) x (vec3 (I := I₄) w v z) -
      metricNabla0S g (metricRicci g) x (vec3 (I := I₄) v w z) := by
  have h : metricNabla0S g (metricDualOneForm g (gradG g f)) = metricRicci g := by
    apply DFunLike.ext _ _ fun y => tensor0SSpace_ext (I := I₄) 2 y ?_
    intro vs
    let a := vs 0
    let b := vs 1
    have h₁ : vs = Fin.cons a (fun _ : Fin 1 => b) := by funext i; fin_cases i <;> rfl
    have h₂ : vs = vec2 (I := I₄) a b := by funext i; fin_cases i <;> rfl
    exact (congrArg _ h₁).trans ((hs.metricNabla_potentialDual y a b).trans
      ((metricRicciAt_apply_eq_ricciTensor g y a b).symm.trans (congrArg _ h₂.symm)))
  have H := metricNabla2_metricDual_comm g (gradG g f) x v w z
  dsimp only at H
  rw [h] at H
  change _ - _ = -metricRm04StandardAt g x v w z (gradFun g f x) at H
  linarith only [H]

namespace NormalEndChart
variable (C : NormalEndChart g f)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop

/-- Contracting any order of the scaled derivative bounds yields the corresponding
intrinsic Ricci estimate on the same end. -/
theorem ScaledCurvatureEstimates.ricci_covariant_decay (hc : C.ScaledCurvatureEstimates) (k : ℕ) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) (2 + k)
      (iterCov g 2 (metricRicci g) k (C.chart x)) ≤ K / ‖x‖ ^ (2 + k) := by
  obtain ⟨K, hK, hb⟩ := hc k
  let A := (Module.finrank ℝ E₄ : ℝ) ^ ((2 + k) + 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*K, mul_nonneg hA hK, ?_⟩
  filter_upwards [hb] with x hx
  have h₁ := iterRic_normSq_le g (metricRm04 g) k (C.chart x)
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) :=
    levi_civita_ricci_section_eq_riemann_trace g
  rw [← hRic] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left hx hA).trans_eq (mul_div_assoc _ _ _).symm)

/-- Squared norm in each radial curvature entry is at most a constant times the
inverse cube of the potential, uniformly in the three unit slots. -/
theorem ScaledCurvatureEstimates.curvature_gradient_decay (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v w z : TangentSpace I₄ (C.chart x),
      g.inner (C.chart x) v v = 1 → g.inner (C.chart x) w w = 1 →
      g.inner (C.chart x) z z = 1 →
      (metricRm04StandardAt g (C.chart x) v w z (gradFun g f (C.chart x))) ^ 2 ≤ K / ‖x‖ ^ 3 := by
  obtain ⟨K, hK, hb⟩ := hc.ricci_covariant_decay C 1
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [hb] with x hx
  intro v w z hv hw hz
  let y := C.chart x
  let D := metricNabla0S g (metricRicci g) y
  let N := normSq0S g y 3 D
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g y
  have hD (a b c : TangentSpace I₄ y) (ha : g.inner y a a = 1) (hb : g.inner y b b = 1)
      (hc : g.inner y c c = 1) : |D (vec3 (I := I₄) a b c)| ≤ √N := by
    simpa [vec3, Fin.prod_univ_succ, ha, hb, hc, N] using
      abs_apply_le_sqrt_normSq0S g y 3 e he D (vec3 (I := I₄) a b c)
  have hN : 0 ≤ N := normSq0S_nonneg g y 3 D
  change N ≤ K / ‖x‖ ^ 3 at hx
  let n := √N
  have hn : n ^ 2 = N := Real.sq_sqrt hN
  have H := abs_sub (D (vec3 (I := I₄) w v z)) (D (vec3 (I := I₄) v w z))
  have h' := H.trans (add_le_add (hD w v z hw hv hz) (hD v w z hv hw hz))
  rw [hs.curvature_gradient]
  change (D (vec3 (I := I₄) w v z) - D (vec3 (I := I₄) v w z))^2 ≤ _
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs] at hsq
  change _ ≤ (n+n)^2 at hsq
  rw [mul_div_assoc]
  nlinarith only [hsq, hn, hx]

end NormalEndChart
end BryantBlueprint
