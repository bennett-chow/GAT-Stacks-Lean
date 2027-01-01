/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-! # A positive-mass regular comparison core of uniformly bounded radius -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- Openness of the native regular spacetime chart restricts to openness on
each left-accumulation time slice. -/
theorem regularChart_isOpenMap_slice {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (s : φ.times)
    (ht : IsLeftAccumulationTime I (s : ℝ)) : IsOpenMap (φ.slice s) := by
  intro A hA
  have hopen := φ.isOpenEmbedding_toSpaceTime.isOpenMap _
    (hA.prod (isOpen_univ : IsOpen (univ : Set φ.times)))
  have he : φ.slice s '' A = (fun y : F.Slice ⟨s,φ.times_subset s.2⟩ => (⟨_,y⟩ : F.SpaceTime)) ⁻¹'
      (φ.toSpaceTime '' (A ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(a,s),⟨ha,trivial⟩,rfl⟩
    · rintro ⟨⟨a,s'⟩,⟨ha,-⟩,h⟩
      obtain ⟨rfl,hy⟩ := φ.eq_slice_of_toSpaceTime_eq h
      exact ⟨a,ha,hy⟩
  rw [he]
  exact hopen.preimage (F.continuous_sliceInclusion _ ht)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]
  {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A positive-mass core is obtained at any regular chart point from native
kernel-measure convergence and the same maps' metric convergence. -/
theorem RegularSliceComparison.exists_kernel_core
    {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}
    (c : RegularSliceComparison g p G ν m)
    (hm : ∀ C : Set D, C ∈ 𝓝 p → 0 < m C) :
    ∃ (C : Set c.domain) (a R : ℝ), IsCompact C ∧ 0 < a ∧ 0 < R ∧
      ∀ᶠ i in atTop, MeasurableSet (c.embed i '' C) ∧ a ≤ (ν (c.seq i)).real (c.embed i '' C) ∧
        ∀ y ∈ c.embed i '' C, riemannianEDistOf (G (c.seq i)) y (c.embed i ⟨p,c.contains⟩) ≤
          ENNReal.ofReal R := by
  let p' : c.domain := ⟨p,c.contains⟩
  obtain ⟨ρ,hρ,hcompact,hinc⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    g p (c.domain.isOpen.mem_nhds c.contains)
  let r := ρ/2
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  let B := riemannianClosedBallOf g p ρ
  let K := riemannianClosedBallOf g p r
  have hKB : K ⊆ B := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrρ.le)
  have hcompK := hcompact.of_isClosed_subset (isClosed_riemannianClosedBallOf g p r) hKB
  have hpre (A : Set D) (hA : IsCompact A) (hAU : A ⊆ c.domain) :
      IsCompact ((Subtype.val : c.domain → D) ⁻¹' A) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hA (fun x hx => ⟨⟨x,hAU hx⟩,rfl⟩)
  let C := (Subtype.val : c.domain → D) ⁻¹' K
  have hC := hpre K hcompK (hKB.trans hinc)
  have hB := hpre B hcompact hinc
  have hKn : K ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp
    (mem_interior_riemannianClosedBallOf g p hr)
  have hK' : (Subtype.val : c.domain → D) '' C = K := by
    ext y
    exact ⟨fun ⟨_,hz,he⟩ => he ▸ hz, fun hy => ⟨⟨y,hinc (hKB hy)⟩,hy,rfl⟩⟩
  have hmass := c.compactMass C hC
  rw [hK'] at hmass
  let a := m K / 2
  have ha : 0 < a := half_pos (hm K hKn)
  have he := hmass.eventually (lt_mem_nhds (half_lt_self (hm K hKn)))
  have hq := (c.metric _ hB 0).eventually_quadratic_bounds hB (show (0:ℝ) < 1 by norm_num)
  refine ⟨C,a,3*r,hC,ha,by positivity,?_⟩
  filter_upwards [he,hq] with i hi hqi
  refine ⟨(hC.image (c.localDiffeo i).contMDiff.continuous).measurableSet,hi.le,?_⟩
  have hupper (x : c.domain) (hx : x.val ∈ B) (v : TangentSpace (𝓡 d) x) :
      (G (c.seq i)).inner (c.embed i x) (mfderiv (𝓡 d) 𝓘(ℝ, E) (c.embed i) x v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (c.embed i) x v) ≤ (2:ℝ)^2 * g.inner x.val v v := by
    have hb := (hqi x hx v).2
    rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at hb
    linarith [metric_inner_self_nonneg g x.val v]
  have him := image_closedBall_subset_ball_of_metric_upper_on_opens (G (c.seq i)) g c.domain
    (c.embed i) (c.localDiffeo i) (c.injective i) p' hr hrρ (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)<3) hinc hupper
  intro y hy
  rw [riemannianEDistOf_comm]
  exact (him hy).le

end RicciFlow.VolumeDichotomy

