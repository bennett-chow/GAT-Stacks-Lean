/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ConjugateExpectation
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # The signed adjoint-weighted Bochner inequality on a closed source

This is the differential input for the arbitrary propagated-test Hessian
moment in Bamler III v2, immediately after `eq_nab_square_split`. The metric
measure is the canonical source volume. No integrability is assumed.
-/
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open _root_.RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem source_time_derivative_continuous {s d t : ℝ}
    {z : ℝ → M → ℝ}
    (hz : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry z) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d) : Continuous (fun x => deriv (fun r => z r x) t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := timeDeriv_smoothAt
    ((hz (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩))
    (m := (∞ : WithTop ℕ∞)) (by simp)
  exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt

/-- An actual signed adjoint subsolution paired with a genuine heat-test
gradient has derivative at least twice its negative-weighted Hessian square.
The spatial moment is integrable and the pairing's derivative is genuine. -/
theorem closedTangent_signed_adjoint_weighted_bochner
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u z : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hz : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry z) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (sliceLaplacian S.base.metric t (u t) y) t)
    (hadjoint : ∀ x, heatAdjoint S.base.metric z t x ≤ 0) :
    let g := S.base.metric
    let F (r : ℝ) := ∫ x, normGradSqFun (g r) (u r) x*z r x
      ∂riemannianVolumeMeasure I M (g r)
    Integrable (fun x => -z t x*normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x))
      (riemannianVolumeMeasure I M (g t)) ∧
      HasDerivAt F (deriv F t) t ∧
      2*(∫ x, -z t x*normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ deriv F t := by
  intro g F
  let Q (r : ℝ) := normGradSqFun (g r) (u r)
  let B (x : M) := normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Ioo s d ⊆ Icc a b from fun r hr => ⟨has.trans hr.1.le,hr.2.le.trans hdb⟩) Subset.rfl)
  have hgram := chartGramMatrix_joint_contMDiffOn g (Ioo s d) hm
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry Q) (Ioo s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hu
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hzt : ContMDiff I 𝓘(ℝ) ∞ (z t) := hz.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hB : Continuous B := (normSq_hessTensorAt_contMDiff (g t) hut).continuous
  have hQt : Continuous (Q t) := (normGradSqFun_contMDiff (g t) hut).continuous
  have htrace : Continuous (fun x => traceTimeDerivMetric I g t x) := by
    exact (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (g := g) isOpen_Ioo hgram).comp_continuous (f := fun x : M => (t,x))
        (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hAdj : Continuous (fun x => heatAdjoint g z t x) := by
    exact (((source_time_derivative_continuous (I := I) (z := z) hz ht).neg.sub
      (contMDiff_laplacian_leviCivita (g t) hzt).continuous).sub
        ((continuous_const.mul htrace).mul hzt.continuous))
  have hLi : Integrable (fun x => -z t x*B x) μ :=
    (hzt.continuous.neg.mul hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let R (x : M) := -2*B x*z t x-Q t x*heatAdjoint g z t x
  have hRc : Continuous R :=
    ((continuous_const.mul hB).mul hzt.continuous).sub (hQt.mul hAdj)
  have hRi : Integrable R μ := hRc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have bochner (x : M) : deriv (fun r => Q r x) t-sliceLaplacian g t (Q t) x = -2*B x := by
    exact heat_gradient_pairing_evolution S hS hg has hdb hflow u u hu hu ht hheat hheat x
  have hd := heat_adjoint_pairing_hasDerivAt isOpen_Ioo ht g hgram hQ hz
  have hF : HasDerivAt F (∫ x, R x ∂μ) t := by
    apply hd.congr_deriv
    apply integral_congr_ae
    filter_upwards with x
    change (deriv (fun r => Q r x) t-sliceLaplacian g t (Q t) x)*z t x-
      Q t x*heatAdjoint g z t x = R x
    rw [bochner]
  refine ⟨hLi,hF.congr_deriv hF.deriv.symm,?_⟩
  rw [hF.deriv,← integral_const_mul]
  apply integral_mono (hLi.const_mul 2) hRi
  intro x
  have hn := mul_nonpos_of_nonneg_of_nonpos (normGradSqFun_nonneg (g t) (u t) x) (hadjoint x)
  dsimp only [R]
  nlinarith only [hn]

end RicciFlow.VolumeDichotomy
