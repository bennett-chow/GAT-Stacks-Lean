/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing

/-! # The forced mixed heat-gradient identity on actual source rows

A time-linear correction removes the source at the chosen time, so the
native heat Bochner formula applies without assuming a caloric potential.
The scalar source and its spatial gradient remain explicit. This is the
pointwise identity preceding Bamler III v2 `eq_diff_i_integral_soliton`.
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem pairing_time_derivative {s d t : ℝ} {P : ℝ → M → ℝ}
    (hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d) (x : M) :
    HasDerivAt (fun r => P r x) (deriv (fun r => P r x) t) t := by
  have hp := (hP (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have hc := (hp.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  exact (hc.differentiableAt (by simp)).hasDerivAt

/-- For a genuine heat test and a potential with actual scalar source e,
the mixed Bochner identity retains precisely the gradient of e. No
compactness, kernel, soliton, or vanishing-source assumption is used. -/
theorem closedTangent_forced_gradient_pairing_evolution
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (h u : ℝ → M → ℝ) (e : M → ℝ)
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (Ioo s d ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (he : ContMDiff I 𝓘(ℝ) ∞ e) (ht : t ∈ Ioo s d)
    (hforced : ∀ y, HasDerivAt (fun r => h r y)
      (sliceLaplacian S.base.metric t (h t) y + e y) t)
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (sliceLaplacian S.base.metric t (u t) y) t)
    (x : M) :
    deriv (fun r => (S.base.metric r).inner x (gradientFun (S.base.metric r) (h r) x)
      (gradientFun (S.base.metric r) (u r) x)) t -
      sliceLaplacian S.base.metric t (fun y => (S.base.metric t).inner y
        (gradientFun (S.base.metric t) (h t) y) (gradientFun (S.base.metric t) (u t) y)) x =
      -2*inner0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (h t) x)
        (hessTensorAt (S.base.metric t) (u t) x)+
      (S.base.metric t).inner x (gradientFun (S.base.metric t) e x)
        (gradientFun (S.base.metric t) (u t) x) := by
  let g := S.base.metric
  let H (r : ℝ) (y : M) := h r y-(r-t)*e y
  let P (r : ℝ) (y : M) := (g r).inner y (gradientFun (g r) (h r) y)
    (gradientFun (g r) (u r) y)
  let Q (r : ℝ) (y : M) := (g r).inner y (gradientFun (g r) e y)
    (gradientFun (g r) (u r) y)
  let Pc (r : ℝ) (y : M) := (g r).inner y (gradientFun (g r) (H r) y)
    (gradientFun (g r) (u r) y)
  have hval : H t = h t := by funext y; simp only [H,sub_self,zero_mul,sub_zero]
  have heJoint : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun (_ : ℝ) y => e y)) (Ioo s d ×ˢ univ) :=
    (he.comp contMDiff_snd).contMDiffOn
  have hH : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry H) (Ioo s d ×ˢ univ) :=
    hh.sub ((contMDiffOn_fst.sub contMDiffOn_const).mul heJoint)
  have heatH (y : M) : HasDerivAt (fun r => H r y) (sliceLaplacian g t (H t) y) t := by
    have hc := (hforced y).sub (((hasDerivAt_id t).sub_const t).mul_const (e y))
    apply hc.congr_deriv
    change sliceLaplacian g t (h t) y+e y-1*e y = sliceLaplacian g t (H t) y
    rw [hval]
    ring
  have native := heat_gradient_pairing_evolution S hS hg has hdb hflow H u hH hu ht heatH hheat x
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Ioo s d ⊆ Icc a b from fun r hr => ⟨has.trans hr.1.le,hr.2.le.trans hdb⟩) Subset.rfl)
  have hloc : LocallySmoothOn g (Ioo s d) := by
    intro z hz
    exact ⟨Ioo s d ×ˢ univ,(isOpen_Ioo.prod isOpen_univ).mem_nhds hz,
      (fun q => (g q.1).inner q.2),hm,fun _ _ _ => rfl⟩
  have hp := contMDiffOn_gradient_pairing_family g hloc hh hu
  have hq := contMDiffOn_gradient_pairing_family g hloc heJoint hu
  have hpTime := pairing_time_derivative (I := I) (P := P) hp ht x
  have hqTime := pairing_time_derivative (I := I) (P := Q) hq ht x
  have identity (r : ℝ) (hr : r ∈ Ioo s d) : Pc r x = P r x-(r-t)*Q r x := by
    have hhr : ContMDiff I 𝓘(ℝ) ∞ (h r) := hh.comp_contMDiff
      (f := fun y : M => (r,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    have hes : MDifferentiableAt I 𝓘(ℝ) (fun y => (r-t)*e y) x :=
      mdifferentiableAt_const.mul (he.mdifferentiableAt (by simp))
    change (g r).inner x (gradientFun (g r) (fun y => h r y-(r-t)*e y) x)
      (gradientFun (g r) (u r) x) = _
    rw [gradientFun_sub (g r) (hhr.mdifferentiableAt (by simp)) hes]
    have scale : gradientFun (g r) (fun y => (r-t)*e y) x =
        (r-t) • gradientFun (g r) e x :=
      gradientFun_const_smul (g r) (r-t) (he.mdifferentiableAt (by simp))
    rw [scale]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
    rfl
  have hc := hpTime.sub (((hasDerivAt_id t).sub_const t).mul hqTime)
  have hcTime := hc.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) identity)
  have hderiv : deriv (fun r => Pc r x) t = deriv (fun r => P r x) t-Q t x := by
    simpa only [id_eq,sub_self,zero_mul,one_mul,add_zero] using hcTime.deriv
  change deriv (fun r => Pc r x) t - sliceLaplacian g t
    (fun y => (g t).inner y (gradientFun (g t) (H t) y) (gradientFun (g t) (u t) y)) x =
      -2*inner0S (g t) x 2 (hessTensorAt (g t) (H t) x)
        (hessTensorAt (g t) (u t) x) at native
  rw [hval,hderiv] at native
  change deriv (fun r => P r x) t-sliceLaplacian g t (P t) x =
    -2*inner0S (g t) x 2 (hessTensorAt (g t) (h t) x)
      (hessTensorAt (g t) (u t) x)+Q t x
  linarith only [native]

end RicciFlow.VolumeDichotomy
