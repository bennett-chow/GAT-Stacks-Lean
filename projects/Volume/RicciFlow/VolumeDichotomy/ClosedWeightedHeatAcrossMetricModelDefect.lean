/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedInverseAgeHeatOperatorOnFixedCharts
import RicciFlow.VolumeDichotomy.ClosedCubicDefectInPrescribedMetricCoordinates
import RicciFlow.VolumeDichotomy.ClosedCubicTubesOnPhysicalSolitonSlices
import RicciFlow.VolumeDichotomy.ClosedHeatOnAllPointsOfMetricChart

/-! # The weighted heat equation on the whole four-dimensional metric model -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- A bounded, slice-continuous evolution on the metric model is jointly smooth and
satisfies the same weighted heat equation on the deleted set. The speed is any
smooth positive function of the clock, in particular inverse physical age. -/
theorem metric_model_weighted_heat_across_cubic_defect
    {X : Type*} [MetricSpace X] (o : X) (bad : Set X) (closed : IsClosed bad)
    (tubes : HasCubicCoordinateTubeBound o bad) (M : PointedRiemannianManifold (𝓡 4))
    (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    {J : Set ℝ} (openJ : IsOpen J) (w : ℝ → ℝ) (weight : ContDiffOn ℝ ∞ w J)
    (positive : ∀ t ∈ J, 0 < w t) (f c : C^∞⟮𝓡 4, M.M; ℝ⟯) (sign : ℝ) (u : ℝ → M.M → ℝ)
    (bound : ∃ B : ℝ, ∀ t ∈ J, ∀ x, |u t x| ≤ B) (cont : ∀ t ∈ J, Continuous (u t)) :
    let g := M.metric
    let rhs t x := w t * (laplacian (LeviCivita g) g (u t) x -
      sign * g.inner x (gradientFun g (u t) x) (gradientFun g f x) - c x * u t x)
    (∀ t ∈ J, ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
        HasDerivAt (fun s => u s x) (rhs t x) t) →
    ∀ t ∈ J, ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
      HasDerivAt (fun s => u s x) (rhs t x) t := by
  intro g rhs regular t ht p
  let e := extChartAt (𝓡 4) p
  let ch := chartAt V p
  obtain ⟨K,_,atK,domain,S,cpS,which,C,_,δ,small,tube⟩ :=
    cubic_defect_in_prescribed_metric_coordinates o bad closed tubes M j hj p (distances p)
  let O := ch '' interior K
  have op : IsOpen O := ch.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans domain)
  have src : K ⊆ e.source := by simpa only [e,extChartAt_source] using domain
  have target : O ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_source (src (interior_subset hy))
  have good (y : V) (hy : y ∈ O) (outside : y ∉ closure S) : j (e.symm y) ∉ bad := by
    rcases hy with ⟨x,hx,rfl⟩
    change j (e.symm (e x)) ∉ bad
    rw [e.left_inv (src (interior_subset hx))]
    exact fun h => outside (subset_closure ((which x (interior_subset hx)).mpr h))
  let Ω := J ×ˢ O
  let ψ (z : ℝ × V) := scalarOnE (I := 𝓡 4) p (u z.1) z.2
  let A (z : ℝ × V) : Matrix (Fin (Module.finrank ℝ V)) _ ℝ :=
    w z.1 • fun i k => chartInvGramOnE g p i k z.2
  let β (z : ℝ × V) (i : Fin (Module.finrank ℝ V)) :=
    w z.1 * (-chartLaplacianDrift g p i z.2 + sign * chartCoeffOnE p (gradG g f) i z.2)
  let c₀ (z : ℝ × V) := w z.1 * scalarOnE (I := 𝓡 4) p c z.2
  have coord (s : ℝ) (y : V) (hy : y ∈ O)
      (hs : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (s,e.symm y)) :
      ContDiffAt ℝ ∞ ψ (s,y) := by
    have inv := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (target hy))
    apply contMDiffAt_iff_contDiffAt.mp
    exact hs.comp (s,y) (contDiffAt_fst.contMDiffAt.prodMk
      (inv.comp (s,y) contDiffAt_snd.contMDiffAt))
  have joint (z : ℝ × V) (hz : z ∈ Ω \ Prod.snd ⁻¹' closure S) : ContDiffAt ℝ ∞ ψ z :=
    coord z.1 z.2 hz.1.2 (regular z.1 hz.1.1 _ (good _ hz.1.2 hz.2)).1
  have sliceOf (s : ℝ) (x : M.M)
      (sm : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (s,x)) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (u s) x :=
    sm.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have sub : Ω ⊆ J ×ˢ e.target := prod_mono_right target
  obtain ⟨ma,mb,ell⟩ := fixed_soliton_age_coefficients g f p openJ w weight positive sign
  have sc : ContDiffOn ℝ ∞ c₀ Ω := (weight.comp contDiffOn_fst fun _ h => h.1).mul
    ((scalarOnE_contDiffOn p c.contMDiff).comp contDiffOn_snd fun _ h => target h.2)
  obtain ⟨B,bd⟩ := bound
  let U := (j ⁻¹' bad)ᶜ
  have opU : IsOpen U := (closed.preimage hj.continuous).isOpen_compl
  obtain ⟨all,zero⟩ := smooth_heat_function_on_all_points_of_cubic_deletion
    (openJ.prod op) small tube (fun i k => (ma i k).mono sub) (fun i => (mb i).mono sub)
    sc (fun z hz => ell z (sub hz)) (u := ψ) ⟨B,fun z hz => bd z.1 hz.1 _⟩ (by
      intro s
      by_cases hs : s ∈ J
      · exact (cont s hs).comp_continuousOn ((continuousOn_extChartAt_symm p).mono
          (fun y hy => target hy.2))
      · have empty : Prod.mk s ⁻¹' Ω = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hs hy.1
        rw [empty]
        exact continuousOn_empty _) (fun z hz => (joint z hz).contDiffWithinAt) (by
      intro z hz
      have outside := good z.2 hz.1.2 hz.2
      exact fixed_soliton_age_residual_eq_zero g f w sign c u p z.1 z.2 (target hz.1.2)
        opU outside (fun x hx => ((sliceOf _ x (regular z.1 hz.1.1 x hx).1).of_le
          (by simp)).contMDiffWithinAt) (joint z hz) (regular z.1 hz.1.1 _ outside).2)
  have smoothAt (x : M.M) (hx : x ∈ interior K) :
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) := by
    have hsrc := src (interior_subset hx)
    have pos : (t,e x) ∈ Ω := ⟨ht,mem_image_of_mem ch hx⟩
    have chart : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × V) ∞
        (fun z : ℝ × M.M => (z.1,e z.2)) (t,x) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
        (domain (interior_subset hx))).comp (t,x) contMDiffAt_snd)
    apply ((all.contDiffAt ((openJ.prod op).mem_nhds pos)).contMDiffAt.comp (t,x) chart
      ).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hsrc)] with z hz
    exact congrArg (u z.1) (e.left_inv hz).symm
  have found := smoothAt p atK
  have has : DifferentiableAt ℝ (fun s => u s p) t := contMDiffAt_iff_contDiffAt.mp
    (found.comp t (contMDiffAt_id.prodMk contMDiffAt_const)) |>.differentiableAt (by simp)
  have pos : (t,e p) ∈ Ω := ⟨ht,mem_image_of_mem ch atK⟩
  have idp := e.left_inv (src (interior_subset atK))
  have equation := fixed_soliton_age_residual g f w sign c u p t (e p) (target pos.2)
    isOpen_interior (idp.symm ▸ atK) (fun y hy =>
      ((sliceOf t y (smoothAt y hy)).of_le (by simp)).contMDiffWithinAt)
    (all.contDiffAt ((openJ.prod op).mem_nhds pos))
  rw [idp] at equation
  exact ⟨found,has.hasDerivAt.congr_deriv (sub_eq_zero.mp ((zero _ pos).symm.trans equation).symm)⟩

end RicciFlow.VolumeDichotomy
