/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoefficientRegularity
import RicciFlow.Analysis.ODE.ManifoldRadialTransport

/-!
# Literal local coefficient recursion on a common coordinate domain

The actual geometric heat operator is applied before pulling back. The recursive
functions are total, but smoothness is asserted only on the original open target.
The same domain and radial ball work at every order. No coefficient solution or
transport equation is assumed. Intrinsic radial equations require a separate
identification of the coordinate map with the actual normal exponential map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Literal recursion using the actual geometric coefficient and heat operator.
The inverse map transports each actual radial integral back to geometric points. -/
def localCoefficient (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞) :
    ℕ → (ℝ × (M × M)) → ℝ
  | 0, q => RadialTransport.integratingFactor
      (fun v => geometricTransportCoefficient g (Ψ ((Ψ.invFun q).1, v))) (Ψ.invFun q).2
  | k + 1, q => RadialTransport.solution k
      (fun v => geometricTransportCoefficient g (Ψ ((Ψ.invFun q).1, v)))
      (fun v => -coefficientHeatOperator g Q (localCoefficient g Q Ψ k)
        (Ψ ((Ψ.invFun q).1, v))) (Ψ.invFun q).2

omit [I.Boundaryless] [T2Space M] in
/-- The leading literal coefficient is strictly positive, before selecting a domain. -/
theorem localCoefficient_zero_pos
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞)
    (q : ℝ × (M × M)) : 0 < localCoefficient g Q Ψ 0 q :=
  RadialTransport.integratingFactor_pos _ _

/-- Every literal recursive coefficient is jointly smooth on the same original target. -/
theorem contMDiffOn_localCoefficient
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞)
    {A : Set (ℝ × M)} (hA : IsOpen A) {r : ℝ} (hr : 0 < r)
    (hsrc : Ψ.source = A ×ˢ Metric.ball 0 r) (hTJ : ∀ q ∈ Ψ.target, q.1 ∈ J)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
      Ψ.target) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (localCoefficient g Q Ψ k) Ψ.target := by
  have hstar : StarConvex ℝ (0 : E) (Metric.ball 0 r) :=
    (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ Ψ (A ×ˢ Metric.ball 0 r) := by
    rw [← hsrc]
    exact Ψ.contMDiffOn_toFun
  have hmap : MapsTo Ψ (A ×ˢ Metric.ball 0 r) Ψ.target := by
    rw [← hsrc]
    exact fun _ h => Ψ.map_source h
  have hback : MapsTo Ψ.invFun Ψ.target (A ×ˢ Metric.ball 0 r) := by
    rw [← hsrc]
    exact fun _ h => Ψ.map_target h
  let B : (ℝ × M) → E → ℝ := fun p v => geometricTransportCoefficient g (Ψ (p, v))
  have hB : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry B) (A ×ˢ Metric.ball 0 r) :=
    (contMDiffOn_geometricTransportCoefficient g hJ hg Ψ.open_target hTJ hS).comp hY hmap
  induction k with
  | zero =>
    have ha := RadialTransport.contMDiffOn_integratingFactor_joint
      (IP := 𝓘(ℝ, ℝ).prod I) (B := B) hA Metric.isOpen_ball hstar hB
    exact ha.comp Ψ.contMDiffOn_invFun hback
  | succ k ih =>
    let F : (ℝ × M) → E → ℝ := fun p v =>
      -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (Ψ (p, v))
    have hF : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry F) (A ×ˢ Metric.ball 0 r) :=
      ((contMDiffOn_coefficientHeatOperator g hJ hg Q hQ
        Ψ.open_target hTJ ih).neg).comp hY hmap
    have ha := RadialTransport.contMDiffOn_solution_joint k
      (IP := 𝓘(ℝ, ℝ).prod I) (B := B) (F := F) hA Metric.isOpen_ball hstar hB hF
    exact ha.comp Ψ.contMDiffOn_invFun hback

omit [I.Boundaryless] [T2Space M] in
/-- An actual center inverse gives the leading diagonal normalization. -/
theorem localCoefficient_zero_center
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞)
    (p : ℝ × M) (hzero : Ψ.invFun (p.1, p.2, p.2) = (p, 0)) :
    localCoefficient g Q Ψ 0 (p.1, p.2, p.2) = 1 := by
  simp only [localCoefficient, hzero, RadialTransport.integratingFactor_zero]

omit [I.Boundaryless] [T2Space M] in
/-- Each next diagonal value follows from the actual previous geometric heat forcing. -/
theorem localCoefficient_succ_center
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞)
    (p : ℝ × M) (hp : (p.1, p.2, p.2) ∈ Ψ.target)
    (hzero : Ψ.invFun (p.1, p.2, p.2) = (p, 0)) (k : ℕ) :
    localCoefficient g Q Ψ (k + 1) (p.1, p.2, p.2) =
      -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (p.1, p.2, p.2) /
        (k + 1 : ℝ) := by
  have hY : Ψ (p, (0 : E)) = (p.1, p.2, p.2) := by
    have h : Ψ (Ψ.invFun (p.1, p.2, p.2)) = (p.1, p.2, p.2) := Ψ.right_inv hp
    rwa [hzero] at h
  simp only [localCoefficient, hzero, RadialTransport.solution_zero, hY]

end HeatParametrix
