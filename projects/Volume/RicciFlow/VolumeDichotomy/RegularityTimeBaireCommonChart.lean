/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireGradient

/-! # One time patch controlling the raw coordinate on a whole spatial chart core -/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The interval and the bound are selected for the raw family on the entire
compact chart core, before selecting any smaller supported spatial test. The
slice time and the time used for its metric may vary independently. -/
theorem exists_closed_time_patch_uniform_chart_core
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d : ℝ}
    (hG : MetricFamilyLocallySmoothOn G c d) (hcd : c < d)
    (α : M) {z : E} (χ : ContDiffBump z)
    (houter : closedBall z χ.rOut ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ (chartAt E α).source)
    (hsmall : extChartAt 𝓘(ℝ, E) α '' C ⊆ ball z χ.rIn)
    {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty) (v : ℝ → M → ℝ)
    (ht : ∀ x, ContinuousOn (fun t => v t x) S)
    (hv : ∀ t ∈ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t)) :
    ∃ a b L : ℝ, a < b ∧ (S ∩ Ioo a b).Nonempty ∧ 0 ≤ L ∧
      ∀ t ∈ S ∩ Ioo a b, ∀ s ∈ Icc c d, ∀ x ∈ C,
      |v t x| ≤ L ∧ normGradSqFun (G s) (v t) x ≤ L ∧
        |laplacian (LeviCivita (G s)) (G s) (v t) x| ≤ L := by
  let e := extChartAt 𝓘(ℝ, E) α
  let K := closedBall z χ.rIn
  let J := e '' C
  let u := fun t y => χ y * scalarOnE (I := 𝓘(ℝ, E)) α (v t) y
  have hsource : C ⊆ e.source := by simpa only [e,extChartAt_source] using hCs
  have hJ : IsCompact J := hC.image_of_continuousOn
    ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) α).mono hsource)
  have hJK : J ⊆ interior K :=
    hsmall.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  have hJchart : J ⊆ interior e.target := by
    rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hsource hx)
  have hsu (t : ℝ) (hs : t ∈ S) : ContDiff ℝ (⊤ : ℕ∞) (u t) := by
    apply (χ.contDiff.contDiffOn.mul
      (scalarOnE_contDiffOn (I := 𝓘(ℝ, E)) α (hv t hs))).contDiff_of_tsupport_subset
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α)
    apply tsupport_mul_subset_left.trans
    rwa [χ.tsupport_eq]
  have ht' (y : E) (_ : y ∈ K) : ContinuousOn (fun t => u t y) S :=
    continuousOn_const.mul (ht (e.symm y))
  have heq (t : ℝ) (y : E) (hy : y ∈ J) :
      scalarOnE (I := 𝓘(ℝ, E)) α (v t) =ᶠ[𝓝 y] u t := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hsmall hy)] with y' hy'
    simp only [u,hy',Pi.one_apply,one_mul]
  obtain ⟨m,a,b,hab,hpatch,hm⟩ := exists_time_interval_uniform_difference_bound
    u (isCompact_closedBall z χ.rIn) (convex_closedBall z χ.rIn) hS hne ht' hsu
  have hpc := (regularityChartLaplacianCost_continuousOn hG hcd α m).mono
    (Set.prod_mono (Subset.rfl (s := Icc c d)) hJchart)
  have hgc := (regularityChartGradientCost_continuousOn hG α m).mono
    (Set.prod_mono (Subset.rfl (s := Icc c d)) hJchart)
  obtain ⟨P,hP⟩ := (isCompact_Icc.prod hJ).exists_bound_of_continuousOn hpc
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hJ).exists_bound_of_continuousOn hgc
  let L := max (m : ℝ) (max D P)
  have hmL : (m : ℝ) ≤ L := le_max_left _ _
  refine ⟨a,b,L,hab,hpatch,(Nat.cast_nonneg m).trans hmL,?_⟩
  intro t hts s hs x hx
  have hy : e x ∈ J := ⟨x,hx,rfl⟩
  have hj := hJK hy
  have he := heq t (e x) hy
  have htD := hm t hts
  have hzval : v t x = u t (e x) := by
    have h := he.self_of_nhds
    change v t (e.symm (e x)) = u t (e x) at h
    rwa [e.left_inv (hsource hx)] at h
  refine ⟨?_,?_,?_⟩
  · rw [hzval]
    exact (mem_iInter.mp htD ⟨e x,interior_subset hj⟩).1.1.trans hmL
  · exact (normGradSqFun_le_regularityChartGradientCost (G s) α x (hCs hx) htD hj he).trans
      ((le_abs_self _).trans ((hD (s,e x) ⟨hs,hy⟩).trans
        ((le_max_left D P).trans (le_max_right _ _))))
  · exact (laplacian_le_regularityChartLaplacianCost (G s) α x (hCs hx) htD (hsu t hts.1)
      hj (hv t hts.1) he).trans ((le_abs_self _).trans ((hP (s,e x) ⟨hs,hy⟩).trans
        ((le_max_right D P).trans (le_max_right _ _))))

end RicciFlow.VolumeDichotomy
