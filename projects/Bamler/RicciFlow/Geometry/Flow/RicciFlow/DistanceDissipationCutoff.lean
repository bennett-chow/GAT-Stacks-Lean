/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedDistanceSupport
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import RicciFlow.Analysis.Parabolic.DistanceProfileSupport

/-!
# Local distance cutoffs with vanishing dissipation error

Only a Ricci upper bound on a fixed small moving ball is needed for the
distance support. The cutoff radius w can grow while this small-ball bound
is held fixed. No future curvature bound is encoded in the cutoff itself.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual distance cutoff equals one in radius w and zero outside
radius 2w. Its lower supports are proved from the local Ricci bound. -/
theorem exists_distance_dissipation_cutoff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w K Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hK : 0 ≤ K) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric 0 T) (O : M)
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
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (hg.continuousOn_distance hT.le).comp
      (f := fun p : ℝ × M => (p.1, O, p.2)) (by fun_prop)
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hχ : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ univ) :=
    Analysis.CutoffProfile.contDiff.continuous.comp_continuousOn (hd.div_const w)
  have hlower : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, 0 < χ t x →
      Nonempty (ParabolicCutoffLowerSupportAt (flowG S) T ε χ t x) := by
    intro t ht _ x _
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
    · obtain ⟨ρ, heq, _, hupper, htime, _, hspace, hgrad, hunit, hheat⟩ :=
        exists_distance_upper_support_Icc_of_ricci_le_on_ball S hS hT hslab hreg hg ht
          O hR hK (hRic t ht) x (hRw.trans (le_of_not_gt hsmall))
      apply Analysis.distanceProfile_lowerSupport (flowG S) hw hB hCsq hsq d ρ t x
        heq htime.differentiableWithinAt hspace hgrad hunit
      · rw [parabolicOperatorWithDrift_eq, htime.derivWithin (uniqueDiffOn_Icc hT t ht),
          heatOperatorWithDrift_zero_drift]
        exact hheat
      · have hsnd : Tendsto (Prod.snd : ℝ × M → M)
            (𝓝[spacetimeSlab (M := M) T] (t, x)) (𝓝 x) :=
          continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
        filter_upwards [hsnd.eventually hupper, self_mem_nhdsWithin] with p hp hptime
        exact hp p.1 hptime.1
  let cut : ParabolicCutoff (flowG S) T ε := {
    chi := χ
    support := univ
    err_nonneg := hε
    support_compact := isCompact_univ
    support_zero := fun _ _ x hx => (hx (mem_univ x)).elim
    range := fun _ _ _ => Analysis.CutoffProfile.mem_Icc _
    joint_cont := hχ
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
