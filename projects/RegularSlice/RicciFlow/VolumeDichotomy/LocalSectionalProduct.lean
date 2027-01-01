/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredChartCurvatureCone

/-! # The nonnegative local three-dimensional product at the escaping centers -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle


private theorem positive_cylinder_of_continuousAt {X : Type*} [TopologicalSpace X]
    {u : ℝ × X → ℝ} {y : X} (hc : ContinuousAt u (0, y)) (hp : 0 < u (0, y)) :
    ∃ a : ℝ, 0 < a ∧ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
      ∀ t ∈ Ioo (-a) a, ∀ z ∈ U, 0 < u (t,z) := by
  have hpos : u ⁻¹' Ioi 0 ∈ 𝓝 ((0 : ℝ),y) := hc (Ioi_mem_nhds hp)
  obtain ⟨A,U,hA,h₀,hU,hyU,hsub⟩ := mem_nhds_prod_iff'.mp hpos
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds h₀)
  refine ⟨a,ha,U,hU,hyU,fun t ht z hz => hsub (show (t,z) ∈ A ×ˢ U from ⟨hball ?_,hz⟩)⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht

/-- The same original chart subsequence yields a fixed two-sided product patch
through its normalized center. Its four-dimensional operator is nonnegative
on every bivector throughout the patch. The horizontal factor solves the
ordinary three-dimensional Ricci-flow equation. -/
def HasNonnegativeThreeFactorPatch (hn : normalizedGradientRicciSoliton g f)
    {x : ℕ → M} {hx : ∀ n, 0 < metricScalarAt g (x n)} {h r R : ℝ} {hab : -h ≤ h}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x (-h) h hab r R)
    (L : CenteredPotentialLine hn c) : Prop :=
  let y := c.domain.basepoint
  let P := perpSpace (c.flow.family.metric 0) y (L.V y)
  let J := perpModel (c.flow.family.metric 0) y (L.V y)
  Module.finrank ℝ P = 3 ∧ ∃ a : ℝ, ∃ h₀ : (0 : ℝ) ∈ Ioo (-a) a, a ≤ L.a ∧
    ∃ (K : TopologicalSpace.Opens P) (O : TopologicalSpace.Opens ℝ) (p : K) (z : O)
      (φ : K × O → c.domain.M) (hφ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ φ)
      (F : SolutionOn (I := J) (M := K) (RealTimeInterval.openInterval (-a) a 0 h₀)),
      IsSolutionOn F ∧ φ (p,z) = y ∧ range φ ⊆ L.U ∧
        (∀ t ∈ Ioo (-a) a, localPullMetric (c.flow.family.metric t) φ hφ =
          (F.family.metric t).prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
        (∀ t ∈ Ioo (-a) a, ∀ w : K × O,
          metricAlgebraicCurvatureTensorAt (c.flow.base.metric t) (φ w) ∈
            algebraicCurvatureOperatorNonnegativeCone)

set_option backward.isDefEq.respectTransparency true in
theorem CenteredPotentialLine.hasNonnegativeThreeFactorPatch
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : ℕ → M) {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hh : 0 < h) (hsmall : h < m / 4) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n)))
      x (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c)
    (hlim : ∀ A ∈ horizontalSectionalLimits g f, A.PosSemidef) :
    HasNonnegativeThreeFactorPatch hn c L := by
  let y := c.domain.basepoint
  have hpos : 0 < c.flow.scalar 0 y := by
    change 0 < metricScalarAt (c.flow.base.metric 0) c.domain.basepoint
    rw [c.scalar_basepoint_eq_one hn (fun n => hm.trans_le (hfloor n)) ⟨by linarith,hh.le⟩]
    exact zero_lt_one
  let u := fun p : ℝ × c.domain.M => c.flow.scalar p.1 p.2
  have hnh : Icc (-h) h ×ˢ (univ : Set c.domain.M) ∈ 𝓝 ((0 : ℝ),y) :=
    prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hh) hh) univ_mem
  have hcont : ContinuousAt u (0, y) :=
    (c.solution.scalarCont (0, y) (mem_of_mem_nhds hnh)).continuousAt hnh
  obtain ⟨b,hb,U,hU,hy,hpositive⟩ := positive_cylinder_of_continuousAt hcont hpos
  let a := min b L.a
  have ha := lt_min hb L.a_pos
  have h₀ : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hb' : Ioo (-a) a ⊆ Ioo (-b) b :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hL : Ioo (-a) a ⊆ Ioo (-L.a) L.a :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hJ : Ioo (-a) a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro t ht
    change -h < t ∧ t < h
    have hlt := hL ht
    constructor <;> linarith [L.le_chart, hlt.1, hlt.2]
  obtain ⟨hdimP,K,O,p,z,φ,hφ,F,hF,hcenter,himage,hprod,_⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h₀ hJ y
      (L.open_U.inter hU) ⟨L.center,hy⟩ L.V
      (fun w hw => L.unit w hw.1) (fun t ht w hw => L.parallel t (hL ht) w hw.1)
      (fun t ht w hw => L.dual t (hL ht) w hw.1)
  refine ⟨hdimP,a,h₀,min_le_right _ _,K,O,p,z,φ,hφ,F,hF,hcenter,
    fun w hw => (himage hw).1,hprod,?_⟩
  intro t ht w
  have hw := himage (mem_range_self w)
  exact L.curvatureOperator_nonnegative_of_scalar_pos hn hdim x hm hfloor hh hsmall hf hq c
    hlim (hL ht) (φ w) hw.1 (hpositive t (hb' ht) (φ w) hw.2)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Appendix B's complete local sign lemma, starting with an arbitrary escaping
zero-AVR sequence. The chart records the uniform curvature-scale neighborhoods,
the time-independent embeddings, and convergence in all spatial derivatives. -/
theorem exists_nonnegativeThreeFactorPatch_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ h r R : ℝ, ∃ hh : 0 < h, h < m / 4 ∧ 0 < r ∧ 0 < R ∧
      ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
        x (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c),
        HasNonnegativeThreeFactorPatch hn c L := by
  obtain ⟨m,hm,hfloor,h,r,R,hh,hsmall,hr,hR,⟨c⟩⟩ := exists_twoSided_scalar_chart_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol x hf hq
  obtain ⟨L⟩ := centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton hn hdim x m hm
    (fun n => hfloor (x n)) h r R hh hsmall c hf hq
  refine ⟨m,hm,hfloor,h,r,R,hh,hsmall,hr,hR,c,L,?_⟩
  exact L.hasNonnegativeThreeFactorPatch hn hdim x hm (fun n => hfloor (x n)) hh hsmall hf hq c
    (fun _ hA => horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare
      hreg hexclude hvol hA)

end RicciFlow.VolumeDichotomy
