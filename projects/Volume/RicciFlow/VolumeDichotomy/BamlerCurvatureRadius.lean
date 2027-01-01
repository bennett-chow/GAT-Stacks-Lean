/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.VolumeDichotomy.BamlerUnitRegularity

/-! # From Bamler's curvature radius to the closed split/static estimate -/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

/-- Bamler III, Proposition 17.1 (arXiv:2009.03243v2), on the fixed closed source
manifold. The entropy threshold is chosen before the flow, pole and scale.
The two alternatives use the signed splitting dimensions from Definition 5.7. -/
def BamlerCurvatureRadiusStatement (E N : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] : Prop :=
  ∀ [CompactSpace N] [ConnectedSpace N], ∀ A : ℝ,
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ {J : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J), IsSolutionOn S →
      J.carrier.OrdConnected → interior J.carrier ⊆ J.regular →
      ∀ (K : KernelFunction N) (a T r : ℝ) (p : N), 0 < r →
        Icc (splittingStart T η r) T ⊆ J.carrier →
        a ≤ splittingStart T η r → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T η r p ((Module.finrank ℝ E : ℤ) - 1) ∨
          (IsStronglySplit S.base.metric K T η r p ((Module.finrank ℝ E : ℤ) - 3) ∧
            IsAlmostStatic S K T η r p)) →
        ENNReal.ofReal (η * r) ≤ curvatureRadius S p T

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- Every positive radius strictly below Bamler's curvature radius bounds the actual
curvature on the pole-time ball, at both time endpoints that belong to the flow. -/
theorem riemannNorm_le_of_lt_curvatureRadius {J : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J) {p : N} {T ρ s : ℝ}
    (hρ : 0 < ρ) (hlt : ENNReal.ofReal ρ < curvatureRadius S p T)
    (hs : s ∈ J.carrier) (hwin : s ∈ Icc (T - ρ ^ 2) (T + ρ ^ 2))
    {y : N} (hy : y ∈ riemannianBallOf (S.base.metric T) p ρ) :
    riemannNorm (S.base.metric s) y ≤ (ρ⁻¹) ^ 2 := by
  have htime : |s - T| ≤ ρ ^ 2 := abs_le.mpr ⟨by linarith [hwin.1], by linarith [hwin.2]⟩
  rw [riemannNorm, ← metricRm04_apply]
  exact (isCurvatureRadius_of_lt S hρ hlt).2 s hs htime y hy

/-- At dimension four and unit scale the second branch of Proposition 17.1
supplies the two-sided statement used by the volume dichotomy. -/
theorem BamlerCurvatureRadiusStatement.toUnitSplitStatic
    (h17 : BamlerCurvatureRadiusStatement E N) : BamlerUnitSplitStaticStatement E N := by
  intro _ _ hdim A _
  obtain ⟨η₀, hη₀, hbound⟩ := h17 A
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη J S hS hJ hreg K a T p ha hK hN hsplit hstatic ρ hρ s hs hwin y hy
  have hone : (Module.finrank ℝ E : ℤ) - 3 = 1 := by rw [hdim]; decide
  have hrad := hbound η hη S hS hJ hreg K a T 1 p zero_lt_one hstatic.time_domain ha hK
    (by simpa only [one_pow] using hN) (Or.inr ⟨by simpa only [hone] using hsplit, hstatic⟩)
  rw [mul_one] at hrad
  exact riemannNorm_le_of_lt_curvatureRadius S hρ.1
    (((ENNReal.ofReal_lt_ofReal_iff hη.1).mpr hρ.2).trans_le hrad) hs hwin hy

end RicciFlow.VolumeDichotomy
