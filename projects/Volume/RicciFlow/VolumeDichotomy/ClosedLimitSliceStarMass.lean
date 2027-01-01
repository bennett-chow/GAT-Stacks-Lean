/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceNashWindow
import RicciFlow.VolumeDichotomy.ZeroAVRRegularTimes
import RicciFlow.VolumeDichotomy.RegularSliceStarMass
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence

/-! # Small parabolic-ball mass for the actual earlier slice of a closed limit

A fixed positive gap separates the tested time from the distinguished pole.
The same original kernels and reindexed correspondence are used at every
covering center. The constant may depend on the tested time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- At any *prescribed* earlier time the distinguished probability of a
P-star ball is at most a constant times its radius to the fourth power.
The choice of the center is unrestricted, and the slice need not be a
time of time-wise convergence. -/
theorem ClosedNoncollapsedLimitPresentation.strictPast_slice_star_mass
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) {t : ℝ} (ht : t < h) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    let μ := (Q.conjugate.probability ⟨t,ι ht⟩ : Measure (Q.flow.Slice ⟨t,ι ht⟩))
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p : F.SpaceTime × ℝ≥0, F.IsStarCoverBall (1/2) p →
      μ {y | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ F.starBall p.1 p.2} ≤
        (C : ℝ≥0∞) * (p.2 : ℝ≥0∞) ^ (4 : ℝ) := by
  intro ι F μ
  let s := min t (h-1)
  let a := s-3
  have hst : s ≤ t := min_le_left _ _
  have hsh := hst.trans_lt ht
  obtain ⟨B,hB⟩ := P.eventually_fixed_scale_nash_lower (s := s) (min_le_right _ _)
  have hd := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto :
    Tendsto (fun i => (P.depth i : ℝ)) atTop atTop)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hB.and (hd.eventually (eventually_gt_atTop (-a))))
  let σ := fun k : ℕ => k+j
  have hσ : StrictMono σ := fun _ _ H => Nat.add_lt_add_right H j
  let D := fun k => closedPoleSlab (P.depth (σ k)) h hh
  let S := fun k => toSolutionOn (P.metric (σ k)) (D k)
  let K := fun k => heatKernelOverOfLocallySmooth (P.metric (σ k)) ordConnected_Icc
    (P.ricciFlow (σ k)).locallySmooth
  have hall (k : ℕ) := hj (σ k) (Nat.le_add_left j k)
  have hslab (k) : Icc a h ⊆ (D k).carrier := by
    intro v hv
    have hdepth : -a < (P.depth (σ k) : ℝ) := (hall k).2
    exact ⟨by linarith only [hdepth,hv.1],hv.2⟩
  have hab (k) : -((P.depth (σ k) : ℝ)+1) ≤ h := by
    have := Nat.cast_nonneg (α := ℝ) (P.depth (σ k))
    linarith
  have hT (k) : IsGreatest (D k).carrier h := isGreatest_Icc (hab k)
  have hflow (k) : RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier :=
    ⟨(P.ricciFlow (σ k)).locallySmooth _ (left_mem_Icc.mpr (hab k))
       _ (right_mem_Icc.mpr (hab k)) (hab k),(P.ricciFlow (σ k)).equation⟩
  have hK (k) : IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k) := by
    intro v w hvw hw
    exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth _ ordConnected_Icc
      (P.ricciFlow (σ k)).locallySmooth (c := v) (hw (left_mem_Icc.mpr hvw.le))
      w (hw (right_mem_Icc.mpr hvw.le)) hvw.le
  have hN (k : ℕ) : -(-B) ≤ pointedNashEntropy (S k).base.metric (K k) s h (P.pole (σ k)) := by
    rw [neg_neg]
    exact (hall k).1
  let R : ∀ o : Option ℕ,
      MetricFlowPair.{u} (o.elim (Iic h) (fun k => (D k).carrier)) := fun o =>
    match o with
    | none => Q
    | some k => MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn ordConnected_Icc (hflow k) (hK k)).conjugateHeatKernelOfGreatest
        (hT k) (P.pole (σ k)))
  have hR : R = varyingFamily (fun k => closedPoleHeatPair hh (P.depth (σ k))
      (P.metric (σ k)) (P.ricciFlow (σ k)) (P.pole (σ k))) Q := by
    funext o
    cases o <;> rfl
  have hb₀ := exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point.{u, u}
    (M := fun _ => N) S (fun _ => ordConnected_Icc)
    (fun k => by change interior (Icc _ _) ⊆ Ioo _ _; rw [interior_Icc])
    hflow hK (a := a) (u := s) (v := t) (T := h) (Y := -B) (L := h-s)
    (δ := 1) (m := h-t) (σ := 1) hT hslab hst zero_lt_one
    (by dsimp [a]; linarith) le_rfl (sub_pos.mpr ht) le_rfl zero_lt_one
    (fun k => P.pole (σ k)) hN (𝓐 := Iic h) (J := ∅) Q
  have hb₁ : ∀ C : Correspondence.{u, u} (fun o => (R o).flow) (Iic h),
      ConvergesWithinOnCompacts R C ∅ →
      ∀ z : Q.flow.SpaceTime, a+1 ≤ (z.time : ℝ) →
      ∀ v : Q.times, (v : ℝ) ∈ Icc s t →
      ∀ r : ℝ≥0, (r : ℝ)^2 ≤ (1:ℝ)/4 →
      ∃ hb : (z.time : ℝ) - (r^2 : ℝ≥0) ∈ Q.times,
        (Q.conjugate.probability v : Measure (Q.flow.Slice v))
          {y | (⟨v,y⟩ : Q.flow.SpaceTime) ∈
            Q.flow.parabolicNeighborhood z r (r^2) (r^2) hb} ≤
          ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
            (-B) (h-s) 1 ((h-t)/2) 3 2 3 1 * (r:ℝ)^Module.finrank ℝ E) := by
    intro C hconv
    exact hb₀ C hconv ordConnected_Iic (by rw [full]; exact ordConnected_Iic)
      (show a ∈ Q.times by rw [full]; change a ≤ h; dsimp [a]; linarith)
      hH (⟨h,by rw [full]; exact self_mem_Iic⟩ : Q.times) ht
  rw [hR] at hb₁
  have hb := hb₁ (varyingReindex P.comparison σ)
    (P.converges.varyingSubsequence hσ.tendsto_atTop)
  let c := transportSliceKernelMassConstant 4 (-B) (h-s) 1 ((h-t)/2) 3 2 3 1
  have hc : 0 < c := transportSliceKernelMassConstant_pos (by norm_num) _ _ _ _
    (sub_nonneg.mpr hsh.le) zero_lt_one (half_pos (sub_pos.mpr ht)) zero_lt_one
  let cNN : ℝ≥0 := ⟨c,hc.le⟩
  refine ⟨cNN,hc,?_⟩
  rintro ⟨z,r⟩ hp
  by_cases hhit : ∃ y : F.Slice ⟨t,ht⟩, (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ F.starBall z r
  · obtain ⟨y,hy⟩ := hhit
    have htime := (time_mem_Icc_of_mem_starBall hy).2
    change t ≤ (z.time : ℝ) + (r:ℝ)^2 at htime
    have hr : (r : ℝ) ≤ 1/2 := by exact_mod_cast hp.2.1
    have hrs : (r : ℝ)^2 ≤ (1:ℝ)/4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1/2+(r:ℝ) by positivity)]
    have hcenter : a+1 ≤ (z.time : ℝ) := by
      dsimp only [a]
      linarith
    let z' : Q.flow.SpaceTime := ⟨⟨z.time.val,ι z.time.property⟩,z.point⟩
    obtain ⟨hbase,Hmass⟩ := hb z' hcenter ⟨t,ι ht⟩ ⟨hst,le_rfl⟩ r hrs
    rw [starBall_eq_parabolicBall hp.2.2]
    have Hmass' : μ {y | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ F.parabolicBall z r hp.2.2} ≤
        ENNReal.ofReal (c*(r:ℝ)^4) := by
      have hset :
          {y : F.Slice ⟨t,ht⟩ | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈
            F.parabolicBall z r hp.2.2} ⊆
          {y : Q.flow.Slice ⟨t,ι ht⟩ | (⟨⟨t,ι ht⟩,y⟩ : Q.flow.SpaceTime) ∈
            Q.flow.parabolicNeighborhood z' r (r^2) (r^2) hbase} := by
        intro y hy
        rcases hy with ⟨hyt,hup,hcost⟩
        exact ⟨hyt,hup,hcost⟩
      have hbound := (measure_mono hset).trans Hmass
      simpa only [hdim,c,μ] using! hbound
    have hcoe : ENNReal.ofReal c = (cNN : ℝ≥0∞) := by
      change ENNReal.ofReal (cNN : ℝ) = (cNN : ℝ≥0∞)
      simp only [ENNReal.ofReal_coe_nnreal]
    simpa only [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_pow r.coe_nonneg,
      ENNReal.ofReal_coe_nnreal,hcoe,ENNReal.rpow_ofNat] using Hmass'
  · have hempty : {y : F.Slice ⟨t,ht⟩ | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ F.starBall z r} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hhit ⟨y,hy⟩
    calc
      μ {y | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ F.starBall z r} = 0 :=
        (congrArg μ hempty).trans (measure_empty)
      _ ≤ _ := bot_le

/-- The closed-source codimension estimate supplies the existing
regular-chart existence consumer at every strict interior time, using
small-ball bounds for that very slice's distinguished probability. -/
theorem futureContinuousClosedLimitRegularSliceExistence_of_singularDimension
    (hc : ClosedFourDimensionalSingularDimension E N) :
    FutureContinuousClosedLimitRegularSliceExistenceStatement E N := by
  intro hdim h hh L Q hfuture hH hpole hP full t ht
  obtain ⟨P⟩ := hP
  obtain ⟨c,hcpos,hball⟩ := P.strictPast_slice_star_mass hdim full hH ht
  have hcodim := hc hdim hh L Q full hfuture hpole ⟨P⟩
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let F := Q.flow.restrict ι
  have hprob : IsProbabilityMeasure
      (Q.conjugate.probability ⟨t,ι ht⟩ : Measure (Q.flow.Slice ⟨t,ι ht⟩)) := inferInstance
  exact @exists_regularChart_of_slice_star_mass (Iio h) F (bamlerHn 4)
    (IsHConcentrated.restrict Q.flow hH ι) hcodim ⟨t,ht⟩
    (Q.conjugate.probability ⟨t,ι ht⟩ : Measure (Q.flow.Slice ⟨t,ι ht⟩)) hprob (1/2) c
    (by norm_num : (0:ℝ≥0) < 1/2) hcpos hball

end RicciFlow.VolumeDichotomy
