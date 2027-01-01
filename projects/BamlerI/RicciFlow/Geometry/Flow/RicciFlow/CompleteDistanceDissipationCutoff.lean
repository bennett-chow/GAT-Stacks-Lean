/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalCutoff
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import RicciFlow.Analysis.Parabolic.DistanceProfileSupport

/-!
# Complete-manifold distance cutoffs with vanishing dissipation error

Only a Ricci upper bound on a fixed small moving ball is needed for the
distance support. The cutoff radius w can grow while this small-ball bound
is held fixed. Completeness and joint continuity supply a common compact spatial support.
The positive time slices used here lie in the actual regular time domain;
there is no extension of the flow equation past either physical endpoint.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual distance cutoff equals one in radius w and zero outside
radius 2w. Its lower supports are proved from the local Ricci bound. -/
theorem exists_complete_distance_dissipation_cutoff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w K Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hK : 0 ≤ K) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (S.base.metric t)) (O : M)
    (hRic : ∀ t ∈ Icc 0 T, ∀ y,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v) :
    let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R
    let ε := Csq / w ^ 2 + Analysis.CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
    ∃ cut : ParabolicCutoff (flowG S) T ε,
      cut.chi = (fun t x => Analysis.CutoffProfile.value
        ((riemannianEDistOf (S.base.metric t) O x).toReal / w)) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ riemannianClosedBallOf (S.base.metric t) O w,
        cut.chi t x = 1) ∧
      (∀ t ∈ Icc 0 T, ∀ x, x ∉ riemannianBallOf (S.base.metric t) O (2 * w) →
        cut.chi t x = 0) := by
  let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R
  let ε := Csq / w ^ 2 + Analysis.CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
  let d := fun t x => (riemannianEDistOf (S.base.metric t) O x).toReal
  let χ := fun t x => Analysis.CutoffProfile.value (d t x / w)
  have hw : 0 < w := hR.trans_le hRw
  have hn : 0 ≤ (Module.finrank ℝ E - 1 : ℝ) := by
    have h := Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
    have h' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCη := Analysis.CutoffProfile.derivBound_nonneg
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hedist := Geometry.Riemannian.continuousOn_riemannianEDistOf S.base.metric
    ordConnected_Icc (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc 0 T ×ˢ univ) :=
    ENNReal.continuousOn_toReal.comp hedist (fun _ _ => riemannianEDistOf_ne_top _ _ _)
  obtain ⟨L, hL, hcover⟩ :=
    Geometry.Riemannian.exists_compact_riemannianEDistOf_le_of_isCompact S.base.metric
      hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O (2 * w)
  have hχ : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ univ) :=
    Analysis.CutoffProfile.contDiff.continuous.comp_continuousOn (hd.div_const w)
  have hlower : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, 0 < χ t x →
      Nonempty (ParabolicCutoffLowerSupportAt (flowG S) T ε χ t x) := by
    intro t ht htpos x _
    by_cases hsmall : d t x < w
    · have he : χ t x = 1 := Analysis.CutoffProfile.one_of_le_one
        ((div_le_one hw).mpr hsmall.le)
      refine ⟨{
        phi := fun _ _ => 1
        eq_at := he.symm
        lower_nhds := ?_
        time_diff := differentiableWithinAt_const 1
        space_diff_nhds := Eventually.of_forall fun _ => mdifferentiableAt_const
        grad_diff := ?_
        grad_sq_le := ?_
        parabolic_le := ?_ }⟩
      · have hevent := (hd (t, x) ⟨ht, mem_univ _⟩).eventually (Iio_mem_nhds hsmall)
        filter_upwards [hevent] with p hp
        refine ⟨zero_le_one, ?_⟩
        change 1 ≤ Analysis.CutoffProfile.value (d p.1 p.2 / w)
        rw [Analysis.CutoffProfile.one_of_le_one ((div_le_one hw).mpr hp.le)]
      · simp only [gradientFun_const]
        exact mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I)
      · simp only [gradientFun_const, map_zero, mul_one]
        exact hε
      · rw [parabolic_const]
        exact hε
    · obtain ⟨ρ, heq, hupper, htime, hspace, hgrad, hunit, hheat⟩ :=
        exists_distance_upper_support_of_ricci_le_on_ball S hS (hreg ⟨htpos, ht.2⟩)
          (hcomplete t ht) O hR hK (hRic t ht) x (hRw.trans (le_of_not_gt hsmall))
      apply Analysis.distanceProfile_lowerSupport (flowG S) hw hB hCsq hsq d ρ t x
        heq htime.differentiableWithinAt hspace hgrad hunit
      · rw [parabolicOperatorWithDrift_eq, htime.derivWithin (uniqueDiffOn_Icc hT t ht),
          heatOperatorWithDrift_zero_drift]
        exact hheat
      · have hsnd : Tendsto (Prod.snd : ℝ × M → M)
            (𝓝[spacetimeSlab (M := M) T] (t, x)) (𝓝 x) :=
          continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
        have hpos : 0 < d t x := hw.trans_le (le_of_not_gt hsmall)
        have hnear := (hd (t, x) ⟨ht, mem_univ _⟩).eventually (Ioi_mem_nhds hpos)
        filter_upwards [hsnd.eventually hupper, hnear] with p hp hpdist
        have hdistpos : 0 < riemannianEDistOf (S.base.metric p.1) O p.2 :=
          (ENNReal.toReal_pos_iff.mp hpdist).1
        have hρpos : 0 < ρ p.1 p.2 := ENNReal.ofReal_pos.mp (hdistpos.trans_le (hp p.1))
        exact ENNReal.toReal_le_of_le_ofReal hρpos.le (hp p.1)
  let cut : ParabolicCutoff (flowG S) T ε := {
    chi := χ
    support := L
    err_nonneg := hε
    support_compact := hL
    support_zero := by
      intro t ht x hx
      apply Analysis.CutoffProfile.zero_of_two_le
      apply (le_div_iff₀ hw).mpr
      have hh : ENNReal.ofReal (2 * w) ≤ riemannianEDistOf (S.base.metric t) O x := by
        by_contra hnot
        exact hx (hcover t ht x (le_of_not_ge hnot))
      exact (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top _ _ _)).mp hh
    range := fun _ _ _ => Analysis.CutoffProfile.mem_Icc _
    joint_cont := hχ.mono (prod_mono subset_rfl (subset_univ L))
    lowerSupport := hlower }
  refine ⟨cut, rfl, ?_, ?_⟩
  · intro t _ x hx
    apply Analysis.CutoffProfile.one_of_le_one
    apply (div_le_one hw).mpr
    exact ENNReal.toReal_le_of_le_ofReal hw.le hx
  · intro t _ x hx
    apply Analysis.CutoffProfile.zero_of_two_le
    apply (le_div_iff₀ hw).mpr
    change ¬ riemannianEDistOf (S.base.metric t) O x < ENNReal.ofReal (2 * w) at hx
    exact (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top _ _ _)).mp (le_of_not_gt hx)

end DifferentialGeometry.PDE.RicciFlow
