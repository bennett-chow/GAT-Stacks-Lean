/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LocalFlowLineProof
import RicciFlow.Analysis.Manifold.TimeDependentFlow
import RicciFlow.Geometry.Operator.Gradient.FamilyRegularity

/-! # Local gradient flow lines of a time-dependent metric (proof of `ChartGradientFlowStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the ODE step implicit in TeX l.5723
(trajectories of `τ∂_𝔱 - τ∇f`, Theorem 15.69).

* `metricFamily_contMDiffOn_Ioo`: a family jointly smooth across `[a, b] × M`
  (`MetricFamilyLocallySmoothOn`) is jointly smooth as a section on the open slab `(a, b) × M`,
  since there the local smooth extension agrees with the family on a neighbourhood.
* `negGradient_contMDiffAt`: the field `(s, x) ↦ -∇_{g_s} F(s, ·)(x)` is then jointly smooth
  near every point of `(a, b) × M` (`contMDiffOn_gradient_family`).
* `chartGradientFlow`: local existence from `exists_timeDependent_integralCurve` (suspension
  plus Mathlib's integral curves).
* `thm1569LocalFlowLine`: Theorem 15.69's local flow line child, composing with
  `thm1569LocalFlowLine_of_chartGradientFlow`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The metric family is jointly smooth on the open slab.** On `(a, b) × M` the local smooth
extension of `MetricFamilyLocallySmoothOn` agrees with the family on a neighbourhood. -/
theorem metricFamily_contMDiffOn_Ioo {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 d) M} {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ)))
      (Ioo a b ×ˢ univ) := by
  intro q hq
  obtain ⟨U, hU, l, hl, heq⟩ := hg q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hO : Ioo a b ×ˢ (univ : Set M) ∈ 𝓝 q := (isOpen_Ioo.prod isOpen_univ).mem_nhds hq
  refine ((hl q (mem_of_mem_nhds hU)).contMDiffAt hU).congr_of_eventuallyEq ?_
    |>.contMDiffWithinAt
  filter_upwards [hU, hO] with z hzU hzO
  rw [heq z hzU ⟨Ioo_subset_Icc_self hzO.1, mem_univ _⟩]

/-- **The negative gradient field is jointly smooth** near every point of the open slab. -/
theorem negGradient_contMDiffAt {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 d) M} {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
      (Ioo a b ×ˢ univ)) {σ : ℝ} (hσ : σ ∈ Ioo a b) (p : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, -gradientFun (g z.1) (F z.1) z.2⟩ : TangentBundle (𝓡 d) M))
      (σ, p) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun s => -F s) (Ioo a b ×ˢ univ) := hF.neg
  have h := RicciFlow.Geometry.Metric.Family.contMDiffOn_gradient_family g
    (metricFamily_contMDiffOn_Ioo hg) hu
  have hO : Ioo a b ×ˢ (univ : Set M) ∈ 𝓝 (σ, p) := hopen.mem_nhds ⟨hσ, mem_univ _⟩
  refine (((h (σ, p) ⟨hσ, mem_univ _⟩).contMDiffAt hO).of_le (by norm_num))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hO] with z hz
  have hFz : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (F z.1) z.2 :=
    ((hF.contMDiffAt (hopen.mem_nhds hz)).comp z.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  simp only [gradientFun_neg (g z.1) hFz]

/-- **Proof of `ChartGradientFlowStatement`** (local Picard–Lindelöf for `-∇_{g_s} F(s, ·)`). -/
theorem chartGradientFlow : ChartGradientFlowStatement.{u} := by
  intro d M _ _ _ g a b hg F hF σ hσ p
  exact exists_timeDependent_integralCurve (V := fun s x => -gradientFun (g s) (F s) x)
    (negGradient_contMDiffAt hg hF hσ p)

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Local flow lines of `∂_𝔱 - ∇f` (Theorem 15.69)**, with the ODE child proved. -/
theorem thm1569LocalFlowLine {n Δ : ℕ} : Thm1569LocalFlowLineStatement.{u} E n Δ :=
  thm1569LocalFlowLine_of_chartGradientFlow E chartGradientFlow

end RicciFlow.Bamler.Structure
