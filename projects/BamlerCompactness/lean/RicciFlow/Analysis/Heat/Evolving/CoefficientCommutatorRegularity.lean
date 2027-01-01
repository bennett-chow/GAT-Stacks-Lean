/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCommutator
import RicciFlow.Analysis.Heat.Evolving.CoefficientRegularity

/-!
# Joint smoothness of the actual cutoff commutator amplitudes

The product formula expresses the heat commutator through the actual heat
operator. Its polarization identity then gives phase-gradient regularity.
Both arguments retain the original open domain and actual differential operators.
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
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual heat commutator preserves joint smoothness on its open domain. -/
theorem contMDiffOn_coefficientHeatCommutator
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    {a f : ℝ × (M × M) → ℝ}
    (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ a D)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (coefficientHeatCommutator g a f) D := by
  have hL1 := contMDiffOn_coefficientHeatOperator g hJ hg
    (fun _ _ => 0) contMDiffOn_const hD hDJ (ha.mul hf)
  have hL2 := contMDiffOn_coefficientHeatOperator g hJ hg
    (fun _ _ => 0) contMDiffOn_const hD hDJ hf
  apply (hL1.sub (ha.mul hL2)).congr
  intro q hq
  have heq := coefficientHeatOperator_mul g (fun _ _ => 0)
    ((ha.contMDiffAt (hD.mem_nhds hq)).of_le (by simp))
    ((hf.contMDiffAt (hD.mem_nhds hq)).of_le (by simp))
  exact eq_sub_of_add_eq' heq.symm

/-- The phase-gradient amplitude is jointly smooth wherever the actual
squared-distance phase and both scalar amplitudes are jointly smooth. -/
theorem contMDiffOn_coefficientPhaseCommutator
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    {a f : ℝ × (M × M) → ℝ}
    (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ a D)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (coefficientPhaseCommutator g a f) D := by
  have hC1 := contMDiffOn_coefficientHeatCommutator g hJ hg hD hDJ ha
    (contMDiffOn_const (c := (1 : ℝ)))
  have hCS := contMDiffOn_coefficientHeatCommutator g hJ hg hD hDJ ha hS
  apply (((contMDiffOn_const (c := (1 / 4 : ℝ))).mul
    ((hS.mul hC1).sub hCS)).mul hf).congr
  intro q hq
  exact coefficientPhaseCommutator_eq g a f q

end HeatParametrix
