/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.DistanceSupportTimeBound

/-! # Two-sided moving distance support from actual complete Ricci flow -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open Manifold (riemannianEDist)
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual completeness and an absolute Ricci bound produce the Calabi support
with separate upper Laplacian and absolute time-derivative bounds. -/
theorem exists_distance_upper_support_with_time_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K)
    (hRic : ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric t) y v v| ≤ K * (S.base.metric t).inner y v v)
    (O x : M) (hx : 0 < (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ρ t) x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
          (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt K ∧
      |deriv (fun s => ρ s x) t| ≤
        K * (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨(S.base.metric t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(S.base.metric t).inner, (S.base.metric t).contMDiff.continuous,
      by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  let r := (riemannianEDist I O x).toReal
  have hr : 0 < r := hx
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    have hz : r = 0 := by simp only [r, htop, ENNReal.toReal_top]
    linarith
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top (I := I) (S.base.metric t) hEnorm O x hfin
  obtain ⟨tail⟩ := exists_calabiTail (S.base.metric t) hEnorm v hvexp hvnorm hr rfl
  exact distance_upper_support_with_time_bound_of_tail S hS ht hEnorm hn hK hRic tail

end RicciFlow.Geometry.Flow
