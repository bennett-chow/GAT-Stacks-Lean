/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatTimeDerivative
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketForcedGradientPairing
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace

/-! # The exact scalar commutator with both ordinary-source defects retained

This is the physical pointwise equation preceding Bamler III v2
`eq_diff_i_integral_soliton`. Ordinary almost-selfsimilar rows are not
assumed to satisfy the soliton equation or a vanishing scalar source.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem source_laplacian_scaled_sub (g : SmoothRiemannianMetric I M)
    (v p : M → ℝ) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (a : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => a*v y-p y) x =
      a*laplacian (LeviCivita g) g v x-laplacian (LeviCivita g) g p x := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y => a*v y) := contMDiff_const.mul hv
  have sub := laplacian_sub (LeviCivita g) g
    (hs.mdifferentiable (by simp)) (hp.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (hs x)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (hp x)).mdifferentiableAt (by simp))
  have mul := laplacian_const_smul (LeviCivita g) g a
    (hv.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (hv x)).mdifferentiableAt (by simp))
  exact sub.trans (congrArg (fun r : ℝ => r-laplacian (LeviCivita g) g p x) mul)

/-- The actual ordinary-source commutator has exactly the tensor defect and
scalar-gradient defect from the manuscript, with genuine time derivatives.
The potential's source is required only at the time being differentiated. -/
theorem closedTangent_forced_scalar_heat_commutator
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (T : ℝ) (h u : ℝ → M → ℝ) (e : M → ℝ)
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (Ioo s d ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (he : ContMDiff I 𝓘(ℝ) ∞ e) (ht : t ∈ Ioo s d)
    (hforced : ∀ y, HasDerivAt (fun r => h r y)
      (sliceLaplacian S.base.metric t (h t) y + e y) t)
    (hheat : ∀ r ∈ Ioo s d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (x : M) :
    let g := S.base.metric
    let B (r : ℝ) (y : M) := (T-r)*sliceLaplacian g r (u r) y-
      (g r).inner y (gradientFun (g r) (h r) y) (gradientFun (g r) (u r) y)
    HasDerivAt (fun r => B r x)
      (sliceLaplacian g t (B t) x+
        2*inner0S (g t) x 2 ((T - t) • metricRicciAt (g t) x+
          hessTensorAt (g t) (h t) x-(1 / 2 : ℝ) • metricTensor0S (g t) x)
          (hessTensorAt (g t) (u t) x)-
        (g t).inner x (gradientFun (g t) e x) (gradientFun (g t) (u t) x)) t := by
  intro g B
  let V (r : ℝ) := sliceLaplacian g r (u r)
  let P (r : ℝ) (y : M) := (g r).inner y (gradientFun (g r) (h r) y)
    (gradientFun (g r) (u r) y)
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Ioo s d ⊆ Icc a b from fun r hr => ⟨has.trans hr.1.le,hr.2.le.trans hdb⟩) Subset.rfl)
  have hloc : LocallySmoothOn g (Ioo s d) := by
    intro z hz
    exact ⟨Ioo s d ×ˢ univ,(isOpen_Ioo.prod isOpen_univ).mem_nhds hz,
      (fun q => (g q.1).inner q.2),hm,fun _ _ _ => rfl⟩
  have hv := contMDiffOn_laplacian_of_joint_metric_within_normed g hm hu
  have hp := contMDiffOn_gradient_pairing_family g hloc hh hu
  have hvS : ContMDiff I 𝓘(ℝ) ∞ (V t) := hv.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hpS : ContMDiff I 𝓘(ℝ) ∞ (P t) := hp.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have huS : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hpAt := (hp (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have hpLine := (hpAt.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  have hpTime : HasDerivAt (fun r => P r x) (deriv (fun r => P r x) t) t :=
    (hpLine.differentiableAt (by simp)).hasDerivAt
  have hvTime := closedTangent_heat_test_laplacian_hasDerivAt S hS hflow ht u hu hheat x
  have pair := closedTangent_forced_gradient_pairing_evolution S hS hg has hdb hflow
    h u e hh hu he ht hforced (hheat t ht) x
  change deriv (fun r => P r x) t-sliceLaplacian g t (P t) x =
    -2*inner0S (g t) x 2 (hessTensorAt (g t) (h t) x) (hessTensorAt (g t) (u t) x)+
      (g t).inner x (gradientFun (g t) e x) (gradientFun (g t) (u t) x) at pair
  have hd := (((hasDerivAt_id t).const_sub T).mul hvTime).sub hpTime
  apply hd.congr_deriv
  change -1*V t x+(T-t)*(sliceLaplacian g t (V t) x+
      2*inner0S (g t) x 2 (metricRicciAt (g t) x) (hessTensorAt (g t) (u t) x))-
      deriv (fun r => P r x) t =
    laplacian (LeviCivita (g t)) (g t) (fun y => (T-t)*V t y-P t y) x+
      2*inner0S (g t) x 2 ((T-t) • metricRicciAt (g t) x+
        hessTensorAt (g t) (h t) x-(1/2 : ℝ) • metricTensor0S (g t) x)
        (hessTensorAt (g t) (u t) x)-
      (g t).inner x (gradientFun (g t) e x) (gradientFun (g t) (u t) x)
  rw [source_laplacian_scaled_sub (g t) (V t) (P t) hvS hpS (T-t) x]
  simp only [inner0S_add_left,inner0S_sub_left,inner0S_smul_left]
  have trace := lap_eq_hess_on (g t) isOpen_univ huS.contMDiffOn (mem_univ x)
  change V t x = inner0S (g t) x 2 (metricTensor0S (g t) x)
    (hessTensorAt (g t) (u t) x) at trace
  rw [← trace]
  simp only [sliceLaplacian] at pair ⊢
  linear_combination -pair

end RicciFlow.VolumeDichotomy
