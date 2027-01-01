/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.VolumeControlledKernel
import RicciFlow.Analysis.Heat.Evolving.KernelMassRegularity

/-! # Smoothness of bounded pointwise limits of compact-data heat evolutions

The local cylinder estimates and mixed-jet compactness used for the kernel
mass apply to arbitrary uniformly bounded compact data with a specified
pointwise limit of their evolutions on the original closed upper face. -/

noncomputable section
open Set Filter Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology BigOperators NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The limit is jointly smooth including the terminal face, and satisfies
the intrinsic forward heat equation throughout the interior. -/
theorem heat_regular_of_compactData_pointwise
    (hK : VolumeControlledKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (has : a ≤ s) (hTb : T ≤ b) (f : ℕ → M → ℝ) (hf : ∀ n, Continuous (f n))
    (hc : ∀ n, HasCompactSupport (f n)) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x, |f n x| ≤ B)
    (v : ℝ → M → ℝ)
    (hlim : ∀ t ∈ Ioc s T, ∀ x, Tendsto (fun n => compactDataEvolution g K s (f n) t x)
      atTop (𝓝 (v t x))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioc s T ×ˢ univ) ∧
      ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => v r x)
        (laplacian (LeviCivita (g t)) (g t) (v t) x) t := by
  let A := fun p t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
    g p i j (parabolicPoint t x))
  let ι := Fin (Module.finrank ℝ E)
  let frame := EuclideanSpace.basisFun ι ℝ
  let drift := fun p t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) • frame i
  have hloc (t : ℝ) (ht : t ∈ Ioc s T) (p : M) :
      ∃ d r : ℝ, d < t ∧ 0 < r ∧
        ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation I p v))
          (Icc d T ×ˢ ball (toEuclidean (extChartAt I p p)) r) ∧
        ∀ q ∈ Icc d T, ∀ x ∈ ball (toEuclidean (extChartAt I p p)) r,
          cylinderOperator d T frame (A p) (drift p)
            (parabolicEuclideanChartRepresentation I p v) q x = 0 := by
    obtain ⟨d,hsd,hdt⟩ := exists_between ht.1
    obtain ⟨c,hsc,hcd⟩ := exists_between hsd
    have hdT := hdt.trans_le ht.2
    have hcT := hcd.trans hdT
    let x₀ := toEuclidean (extChartAt I p p)
    let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
    have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
      (toEuclidean (E := E)).symm.continuous
    have hx : x₀ ∈ U := by
      change (toEuclidean (E := E)).symm (toEuclidean (extChartAt I p p)) ∈ (extChartAt I p).target
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target p
    obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hball : closedBall x₀ (R/2) ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
    have hR' := half_pos hR
    let r := R/2/2
    have hr := half_lt_self hR'
    let u := fun n => parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s (f n))
    have hgc := hg.mono (Icc_subset_Icc (has.trans hsc.le) hTb)
    have hu (n : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (u n)) (Icc c T ×ˢ U) :=
      contDiffOn_compactDataEvolution_chart hK.smooth has hsc hcT hTb (hf n) (hc n) p
    have heq (n : ℕ) : ∀ q ∈ Icc c T, ∀ x ∈ U,
        cylinderOperator c T frame (A p) (drift p) (u n) q x = 0 :=
      compactDataEvolution_chart_equation hK.smooth
        (fun q hq x y => hK.forward ((q,x),(s,y)) ⟨has,hq.1,hq.2.le⟩)
        hgc has hsc hcT hTb (hf n) (hc n) p
    have hbound (n : ℕ) (q : ℝ) (hq : q ∈ Icc c T) (x) : |u n q x| ≤ B :=
      compactDataEvolution_abs_le
        (fun z hz x y => hK.nonneg ((z,x),(s,y)) ⟨has,hz.1,hz.2⟩)
        (fun z hz x => hK.earlierMass s z has hz.1 hz.2 x) (hf n) (hc n) hB (hb n)
        ⟨hsc.le.trans hq.1,hq.2.trans hTb⟩ _
    have hj (k m : ℕ) : ∃ C : ℝ≥0, ∀ n, ∀ q ∈ Icc d T, ∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun z => u n z y) (Icc d T) q) x‖ ≤
          C := by
      obtain ⟨C,hC⟩ := RicciFlow.Geometry.Operator.exists_uniform_forward_chart_mixed_jet_bound
        g hcT hgc hcd hdT hr hB p x₀ hball k m
      exact ⟨C,fun n => hC (u n) (hu n)
        (fun q hq x hx => heq n q hq x (hball (ball_subset_closedBall hx)))
        (fun q hq x _ => hbound n q hq x)⟩
    refine ⟨d,r,hdt,half_pos hR',?_⟩
    apply smooth_equation_of_pointwise_limit_and_mixed_bounds hcd hdT (half_pos hR') hU x₀
      ((closedBall_subset_closedBall hr.le).trans hball) frame (A p) (drift p) u _ hu hj heq
    exact fun q hq x _ => hlim q ⟨hsd.trans_le hq.1,hq.2⟩ _
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioc s T ×ˢ univ) := by
    apply RicciFlow.Geometry.Manifold.contMDiffOn_of_local_closed_heat_charts
    intro t ht x
    obtain ⟨d,r,hdt,hr,hh,_⟩ := hloc t ht x
    exact ⟨d,r,hdt,hr,hh⟩
  refine ⟨hsm,?_⟩
  intro t ht x
  have hsp : ContMDiff I 𝓘(ℝ) ∞ (v t) := hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨⟨ht.1,ht.2.le⟩,mem_univ _⟩)
  have htime : ContDiffOn ℝ ∞ (fun r => v r x) (Ioc s T) :=
    (hsm.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hr => ⟨hr,mem_univ _⟩)).contDiffOn
  have hd := ((htime.contDiffAt (Ioc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨d,r,hdt,hr,_,heq⟩ := hloc t ⟨ht.1,ht.2.le⟩ x
  let z := toEuclidean (extChartAt I x x)
  have hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I x).target := by
    simpa only [z,ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target x
  have hp : euclideanChartPoint (I := I) x (parabolicPoint t z) = x := by
    simp only [euclideanChartPoint,parabolicPoint_space,z,ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hid := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    d T g x v (parabolicPoint t z) hsp hz
  simp only [parabolicPoint_time,parabolicPoint_space,hp] at hid
  have he := heq t ⟨hdt.le,ht.2.le⟩ z (mem_ball_self hr)
  change cylinderOperator d T _ _ _ _ t z = 0 at he
  rw [show cylinderOperator d T frame (A x) (drift x)
      (parabolicEuclideanChartRepresentation I x v) t z = _ from hid,hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (hdt.trans ht.2) t ⟨hdt.le,ht.2.le⟩)] at he
  exact hd.congr_deriv (sub_eq_zero.mp he)

end RicciFlow.Analysis.Heat.Evolving
