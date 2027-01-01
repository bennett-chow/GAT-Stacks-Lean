import IndexTheory.Index.ActualCutoffLocalEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CoulombLocalNeighborhood4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
open CoulombCenterNormalization4 Spin4
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- A genuine frame cutoff, supported in the actual spin patch and equal to
one on a neighborhood of the given point, is constructed internally. -/
theorem exists_frame_cutoff [T2Space M] [CompactSpace M] [SigmaCompactSpace M] (p : M) :
    ∃ η : C^∞⟮I,M;ℝ⟯, tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt p) ∧
      ∀ᶠ x in 𝓝 p, η x=1 := by
  obtain ⟨η,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (C.isOpen_baseSet (C.indexAt p)).isClosed_compl isClosed_singleton
    (Set.disjoint_left.mpr fun x hx hp => by
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact hx (C.mem_baseSet_at p)) (n := ⊤)
  refine ⟨η,?_,hone.filter_mono (nhds_le_nhdsSet (mem_singleton p))⟩
  intro x hx
  by_contra hn
  have he : (η : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

omit [IsManifold I ∞ M] in
/-- A nonempty open base neighborhood fits simultaneously inside the actual
chart, actual spin patch, frame-one region and an arbitrarily small center ball. -/
theorem exists_subordinate_neighborhood (p : M) (f : M → ℝ)
    (hf : ∀ᶠ x in 𝓝 p, f x=1) (r : ℝ) (hr : 0<r) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ U ⊆ (chartAt H p).source ∧
      U ⊆ C.baseSet (C.indexAt p) ∧ (∀ x∈U, f x=1) ∧
      (fun x => toEuclidean (extChartAt I p x)) '' U ⊆
        Metric.ball (centerCoordinate (I := I) p) r := by
  have hc : ContinuousAt (fun x => toEuclidean (extChartAt I p x)) p :=
    toEuclidean.continuous.continuousAt.comp (continuousAt_extChartAt p)
  have hb : ∀ᶠ x in 𝓝 p, toEuclidean (extChartAt I p x) ∈
      Metric.ball (centerCoordinate (I := I) p) r :=
    hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have ha := (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  have hC := (C.isOpen_baseSet (C.indexAt p)).mem_nhds (C.mem_baseSet_at p)
  obtain ⟨U,hU,hUopen,hpU⟩ := mem_nhds_iff.mp (Filter.inter_mem ha (Filter.inter_mem hC (hf.and hb)))
  refine ⟨U,hUopen,hpU,fun x hx => (hU hx).1,fun x hx => (hU hx).2.1,
    fun x hx => (hU hx).2.2.1,?_⟩
  rintro y ⟨x,hx,rfl⟩
  exact (hU hx).2.2.2

end IndexTheory.Index.CoulombLocalNeighborhood4
#print axioms IndexTheory.Index.CoulombLocalNeighborhood4.exists_frame_cutoff
#print axioms IndexTheory.Index.CoulombLocalNeighborhood4.exists_subordinate_neighborhood
#lint- only unusedArguments simpNF synTaut
