/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedInverseAgeHeatOperatorOnFixedCharts
import RicciFlow.VolumeDichotomy.ClosedCubicDefectInPrescribedMetricCoordinates
import RicciFlow.VolumeDichotomy.ClosedCubicTubesOnPhysicalSolitonSlices
import RicciFlow.VolumeDichotomy.ClosedBoundedHeatDensitySliceLimits
import RicciFlow.VolumeDichotomy.ClosedZeroVolumeOfCubicDeletionOnMetricModel

/-! # Canonical slice densities on the whole four-dimensional metric model -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- The original values of a bounded weighted heat solution at regular positions
determine a limit at every point of every slice, including the cubic defect. -/
theorem metric_model_bounded_heat_has_regular_slice_limits
    {X : Type*} [MetricSpace X] (o : X) (bad : Set X) (closed : IsClosed bad)
    (tubes : HasCubicCoordinateTubeBound o bad) (M : PointedRiemannianManifold (𝓡 4))
    (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    {J : Set ℝ} (openJ : IsOpen J) (w : ℝ → ℝ) (weight : ContDiffOn ℝ ∞ w J)
    (positive : ∀ t ∈ J, 0 < w t) (f c : C^∞⟮𝓡 4, M.M; ℝ⟯) (sign : ℝ) (u : ℝ → M.M → ℝ)
    (bound : ∃ B : ℝ, ∀ t ∈ J, ∀ x, |u t x| ≤ B) :
    let g := M.metric
    let rhs t x := w t * (laplacian (LeviCivita g) g (u t) x -
      sign * g.inner x (gradientFun g (u t) x) (gradientFun g f x) - c x * u t x)
    (∀ t ∈ J, ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
        HasDerivAt (fun s => u s x) (rhs t x) t) →
    ∀ t ∈ J, ∀ x, ∃ a : ℝ, Tendsto (u t) (𝓝[(j ⁻¹' bad)ᶜ] x) (𝓝 a) := by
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
  have pos : (t,e p) ∈ Ω := ⟨ht,mem_image_of_mem ch atK⟩
  obtain ⟨v,limit⟩ := regular_slice_limit_of_bounded_heat_off_cubic_set (openJ.prod op) small tube
    (fun i k => (ma i k).mono sub) (fun i => (mb i).mono sub) sc (fun z hz => ell z (sub hz))
    (u := ψ) ⟨B,fun z hz => bd z.1 hz.1 _⟩ (fun z hz => (joint z hz).contDiffWithinAt) (by
      intro z hz
      have outside := good z.2 hz.1.2 hz.2
      exact fixed_soliton_age_residual_eq_zero g f w sign c u p z.1 z.2 (target hz.1.2)
        opU outside (fun x hx => ((sliceOf _ x (regular z.1 hz.1.1 x hx).1).of_le
          (by simp)).contMDiffWithinAt) (joint z hz) (regular z.1 hz.1.1 _ outside).2) (t,e p) pos
  have hK : interior K ∈ 𝓝[U] p := mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds atK)
  have mapping : Tendsto e (𝓝[U] p) (𝓝[(closure S)ᶜ] (e p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuousAt_extChartAt (I := 𝓡 4) p).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hK,self_mem_nhdsWithin] with y hy outside
      rw [cpS.isClosed.closure_eq]
      exact fun hin => outside ((which y (interior_subset hy)).mp hin)
  refine ⟨v,(limit.comp mapping).congr' ?_⟩
  filter_upwards [hK] with y hy
  exact congrArg (u t) (e.left_inv (src (interior_subset hy)))

end RicciFlow.VolumeDichotomy
