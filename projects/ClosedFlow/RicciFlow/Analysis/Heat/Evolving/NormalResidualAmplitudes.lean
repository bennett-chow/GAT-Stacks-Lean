/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoefficientCommutatorRegularity
import RicciFlow.Analysis.Heat.Evolving.NormalCutoffSupport

/-!
# Smooth annular amplitudes for the actual cutoff residual

The amplitudes are globally defined using the actual cutoff and differential
operators. Their smoothness crosses the normal-domain boundary by zero germs.
Both vanish on joint neighborhoods away from the closed transition annulus.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Away from the closed normal annulus, both actual error amplitudes have
zero joint germs. The input function requires no regularity for this statement. -/
theorem normalCutoff_commutators_eventually_zero
    (g : ℝ → SmoothRiemannianMetric I M) {D : Set (ℝ × (M × M))}
    (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ContinuousOn (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (f : ℝ × (M × M) → ℝ) {q : ℝ × (M × M)} (hqV : (q.1, q.2.1) ∈ V)
    (hq : ¬ (q ∈ D ∧ ρ ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ∧
      (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ≤ 2 * ρ)) :
    coefficientHeatCommutator g (normalCutoff g D ρ) f =ᶠ[𝓝 q] 0 ∧
      coefficientPhaseCommutator g (normalCutoff g D ρ) f =ᶠ[𝓝 q] 0 := by
  by_cases hqD : q ∈ D
  · have hSq := hS.continuousAt (hD.mem_nhds hqD)
    by_cases hin : ρ ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal
    · have hout : 2 * ρ < (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal :=
        lt_of_not_ge (fun h => hq ⟨hqD, hin, h⟩)
      exact coefficientCommutators_eventually_zero_of_eventually_const g f
        (normalCutoff_eventually_zero_of_two_mul_lt_distance g D hρ hSq hout)
    · exact coefficientCommutators_eventually_zero_of_eventually_const g f
        (normalCutoff_eventually_one_of_distance_lt g hD hρ hqD hSq (lt_of_not_ge hin))
  · exact coefficientCommutators_eventually_zero_of_eventually_const g f (hzero q hqV hqD)

variable [I.Boundaryless] [T2Space M]

/-- Both actual cutoff error amplitudes are jointly smooth on all spatial
pairs over the base domain, including exterior points of the normal tube. -/
theorem contMDiffOn_normalCutoff_commutators
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    (V : Set (ℝ × M)) (ρ : ℝ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (coefficientHeatCommutator g (normalCutoff g D ρ) f) {q | (q.1, q.2.1) ∈ V} ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (coefficientPhaseCommutator g (normalCutoff g D ρ) f) {q | (q.1, q.2.1) ∈ V} := by
  have hχ := contMDiffOn_normalCutoff_interior g hD ρ hS
  have hC := contMDiffOn_coefficientHeatCommutator g hJ hg hD hDJ hχ hf
  have hP := contMDiffOn_coefficientPhaseCommutator g hJ hg hD hDJ hχ hf hS
  constructor
  · intro q hqV
    by_cases hqD : q ∈ D
    · exact (hC.contMDiffAt (hD.mem_nhds hqD)).contMDiffWithinAt
    · exact (contMDiffAt_const.congr_of_eventuallyEq
        (coefficientCommutators_eventually_zero_of_eventually_const g f
          (hzero q hqV hqD)).1).contMDiffWithinAt
  · intro q hqV
    by_cases hqD : q ∈ D
    · exact (hP.contMDiffAt (hD.mem_nhds hqD)).contMDiffWithinAt
    · exact (contMDiffAt_const.congr_of_eventuallyEq
        (coefficientCommutators_eventually_zero_of_eventually_const g f
          (hzero q hqV hqD)).2).contMDiffWithinAt

/-- The principal residual amplitude is jointly smooth on all spatial pairs
above the base domain. No extension of the raw coefficient forcing is needed. -/
theorem contMDiffOn_normalCutoff_heatAmplitude
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    (V : Set (ℝ × M)) (ρ : ℝ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q => normalCutoff g D ρ q * coefficientHeatOperator g Q f q)
      {q | (q.1, q.2.1) ∈ V} := by
  have hin := (contMDiffOn_normalCutoff_interior g hD ρ hS).mul
    (contMDiffOn_coefficientHeatOperator g hJ hg Q hQ hD hDJ hf)
  intro q hqV
  by_cases hqD : q ∈ D
  · exact (hin.contMDiffAt (hD.mem_nhds hqD)).contMDiffWithinAt
  · have hz : (fun z => normalCutoff g D ρ z * coefficientHeatOperator g Q f z)
        =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hzero q hqV hqD] with z hz
      change normalCutoff g D ρ z = 0 at hz
      rw [hz, zero_mul]
    exact (contMDiffAt_const.congr_of_eventuallyEq hz).contMDiffWithinAt

end HeatParametrix
