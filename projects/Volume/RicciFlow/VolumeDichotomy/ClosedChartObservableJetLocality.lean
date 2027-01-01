/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceObservableJets
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial

/-! # From local normalized chart tests to derivatives in each fixed chart -/
noncomputable section
open Set Filter Function Metric TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Convergence in a metric-normalized chart on an open neighborhood of each point
gives smooth convergence on compact subsets of every fixed chart. The neighborhoods
and their metrics can depend on the point. -/
theorem closedChart_scalar_jets_of_normalized_open_germs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (F : ℕ → M → ℝ) (f : M → ℝ) (sF : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i))
    (sf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (localJets : ∀ y : M, ∃ (U : Opens M) (hy : y ∈ U)
      (m : SmoothRiemannianMetric 𝓘(ℝ, E) U),
      let p : U := ⟨y,hy⟩
      let A := metricChartEuclideanEquiv m p
      let d := extChartAt 𝓘(ℝ, E) p
      let back z := (d.symm (A.symm z)).val
      ∃ r : ℝ, 0 < r ∧ MapCInfConvergenceOnCompacts (ball (A (d p)) r)
        (fun i z => F i (back z)) (fun z => f (back z))) (a : M) :
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) a).target
      (fun i => scalarOnE (I := 𝓘(ℝ, E)) a (F i)) (scalarOnE (I := 𝓘(ℝ, E)) a f) := by
  classical
  apply MapCInfConvergenceOnCompacts.of_nhds
  intro z hz
  let c := extChartAt 𝓘(ℝ, E) a
  obtain ⟨U,hy,m,r,hr,jets⟩ := localJets (c.symm z)
  let p : U := ⟨c.symm z,hy⟩
  let : Nonempty U := ⟨p⟩
  let e := partialDiffeomorphOfInjectiveLocalDiffeomorph (Subtype.val : U → M)
    (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) U) Subtype.val_injective
  have ep : p ∈ e.source := by change p ∈ (univ : Set U); trivial
  have et : c.symm z ∈ e.target := e.toPartialEquiv.map_source ep
  have ec : e.symm (c.symm z) = p := e.toPartialEquiv.left_inv ep
  let A := metricChartEuclideanEquiv m p
  let d := extChartAt 𝓘(ℝ, E) p
  let y := A (d p)
  let W := ball y r ∩ A.symm ⁻¹' d.target
  have op : IsOpen W := isOpen_ball.inter ((isOpen_extChartAt_target p).preimage A.symm.continuous)
  have center : y ∈ W := ⟨mem_ball_self hr,by
    change A.symm (A (d p)) ∈ d.target
    rw [A.symm_apply_apply]
    exact d.map_source (mem_extChartAt_source p)⟩
  let lift := e.symm ∘ c.symm
  let coord := A ∘ d ∘ lift
  have hl : lift z = p := ec
  have cb : ContinuousAt (c.symm : E → M) z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) a).continuousOn z hz).continuousAt
      ((isOpen_extChartAt_target a).mem_nhds hz)
  have cl : ContinuousAt lift z :=
    ((e.contMDiffOn_invFun.continuousOn _ et).continuousAt (e.open_target.mem_nhds et)).comp cb
  have cd : ContinuousAt (d : U → E) (lift z) := by
    rw [hl]
    exact continuousAt_extChartAt p
  have cc : ContinuousAt coord z := A.continuousAt.comp (cd.comp cl)
  have gc : coord z ∈ W := by change A (d (lift z)) ∈ W; rw [hl]; exact center
  have ds : lift z ∈ (chartAt E p).source := by
    rw [hl]
    exact mem_chart_source E p
  have near := inter_mem ((isOpen_extChartAt_target a).mem_nhds hz)
    (inter_mem (cb.preimage_mem_nhds (e.open_target.mem_nhds et))
      (inter_mem (cl.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds ds))
        (cc.preimage_mem_nhds (op.mem_nhds gc))))
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp near
  let D := ball z δ
  have sl : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ lift D :=
    e.contMDiffOn_invFun.comp ((contMDiffOn_extChartAt_symm a).mono fun _ hv => (small hv).1)
      (fun _ hv => (small hv).2.1)
  have sc : ContDiffOn ℝ ∞ coord D :=
    (A.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.comp sl (fun _ hv => (small hv).2.2.1))).contDiffOn
  let back v := (d.symm (A.symm v)).val
  have sb : ContMDiffOn 𝓘(ℝ, _) 𝓘(ℝ, E) ∞ back W :=
    contMDiff_subtype_val.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).comp
      A.symm.contDiff.contMDiff.contMDiffOn (fun _ hv => hv.2))
  have jetW : MapCInfConvergenceOnCompacts W (fun i v => F i (back v)) (fun v => f (back v)) :=
    fun K hK hKW j => jets K hK (fun _ hv => (hKW hv).1) j
  have whole := jetW.precomp isOpen_ball op sc (fun _ hv => (small hv).2.2.2)
    (fun i => ((sF i).comp_contMDiffOn sb).contDiffOn) ((sf.comp_contMDiffOn sb).contDiffOn)
  have eq (v) (hv : v ∈ D) : back (coord v) = c.symm v := by
    change (d.symm (A.symm (A (d (lift v))))).val = c.symm v
    have hx : lift v ∈ (chartAt E p).source := (small hv).2.2.1
    have hsrc : lift v ∈ d.source := by simpa only [d,extChartAt_source] using hx
    rw [A.symm_apply_apply,d.left_inv hsrc]
    exact e.toPartialEquiv.right_inv (small hv).2.1
  refine ⟨D,ball_mem_nhds z hδ,whole.congr isOpen_ball ?_ ?_⟩
  · intro i v hv
    exact congrArg (F i) (eq v hv).symm
  · intro v hv
    exact congrArg f (eq v hv).symm

end RicciFlow.VolumeDichotomy
