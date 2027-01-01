/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualBochner
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing

/-! # The actual gradient-energy derivative of the original adjoint dual

Weighted integration by parts converts the usual conjugate expectation
derivative to the physical backward-drift Bochner expression. The source
Ricci and potential Hessian contributions remain explicit.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal same-kernel dual has a genuine gradient-energy derivative
with the positive Hessian square and its actual Ricci/potential-Hessian
contributions. Spatial integrability is an output, with no gradient budget
or exact soliton hypothesis. -/
theorem closedTangent_doob_dual_gradient_energy_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (ht : t ∈ Ioo c d) (hdT : d < T) (hTb : T ≤ b)
    (htflow : t ∈ J.regular) (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let g := S.base.metric
    let v := closedTangentDoobDualTest g K T p d ψ
    let f := kernelPotential g K t T p
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let R (x : M) := 2*normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)+
      4*metricRicciAt (g t) x (vec2 (gradientFun (g t) (v t) x)
        (gradientFun (g t) (v t) x))+
      4*hessFun (g t) f x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x)
    Integrable R (ν t) ∧ HasDerivAt
      (fun r => ∫ x, normGradSqFun (g r) (v r) x ∂ν r) (∫ x, R x ∂ν t) t := by
  intro g v f ν R
  let q (r : ℝ) := normGradSqFun (g r) (v r)
  let D (x : M) := deriv (fun r => q r x) t
  let L (x : M) := sliceLaplacian g t (q t) x
  let P (x : M) := (g t).inner x (gradientFun (g t) f x) (gradientFun (g t) (q t) x)
  have hcd : c < d := ht.1.trans ht.2
  have hsub : Ioo c d ⊆ Ioo a T := fun r hr => ⟨hac.trans_lt hr.1,hr.2.trans hdT⟩
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo c d ×ˢ univ) :=
    (closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ).mono
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Ioo c d ⊆ Icc a b from fun r hr =>
      ⟨(hsub hr).1.le,(hsub hr).2.le.trans hTb⟩) Subset.rfl)
  have hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Ioo c d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hv
  have hqs : ContMDiff I 𝓘(ℝ) ∞ (q t) := hq.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    kernelPotential_contMDiff hK (hac.trans ht.1.le) (ht.2.trans hdT) hTb p
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := timeDeriv_smoothAt
      ((hq (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩))
      (m := (∞ : WithTop ℕ∞)) (by simp)
    exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have hL : Continuous L := (contMDiff_laplacian_leviCivita (g t) hqs).continuous
  have hP : Continuous P := WithBoundary.continuous_g_inner_gradFun_gradFun (g t) hf hqs
  let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
    (hac.trans ht.1.le) (ht.2.le.trans hdT.le) hTb p
  have hi {F : M → ℝ} (hF : Continuous F) : Integrable F (ν t) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDi := hi hD
  have hLi := hi hL
  have hPi := hi hP
  have hb (x : M) : D x+L x-2*P x = R x :=
    closedTangent_backward_drift_gradient_bochner S hS htflow ht v f hv hf
      (fun y => closedTangent_doob_dual_hasDerivAt hK hg
        ⟨hac.trans_lt ht.1,ht.2⟩ hdT hTb p hψ y) x
  have hRi : Integrable R (ν t) :=
    ((hDi.add hLi).sub (hPi.const_mul 2)).congr (Eventually.of_forall hb)
  have green := (closedTangent_source_defect_weighted_green hK (hac.trans ht.1.le)
    (ht.2.trans hdT) hTb p (fun _ => 1) (q t) contMDiff_const hqs).2.2
  simp only [gradientFun_const,map_zero,zero_apply,integral_zero,one_mul] at green
  have hPL : (∫ x, P x ∂ν t) = ∫ x, L x ∂ν t := by
    rw [integral_sub hPi hLi] at green
    linarith only [green]
  refine ⟨hRi,?_⟩
  apply (conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hsub ht hTb
    p hq).congr_deriv
  change (∫ x, D x-L x ∂ν t) = ∫ x, R x ∂ν t
  have hs₁ := integral_sub (hDi.add hLi) (hPi.const_mul 2)
  have hs₂ := integral_add hDi hLi
  simp only [Pi.add_apply] at hs₁ hs₂
  rw [← show (fun x => D x+L x-2*P x) = R from funext hb,
    integral_sub hDi hLi,hs₁,hs₂,integral_const_mul,hPL]
  ring

end RicciFlow.VolumeDichotomy
