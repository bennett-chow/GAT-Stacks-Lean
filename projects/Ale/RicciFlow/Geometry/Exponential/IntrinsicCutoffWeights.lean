/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicSheetRatio
import RicciFlow.Geometry.Metric.InverseBranchCutoff
import RicciFlow.Topology.Manifold.RestrictedFiberSum
import RicciFlow.Topology.Manifold.WeightedFiberCount

/-! # Actual intrinsic exponential cutoff weights

The compactly supported radial cutoff has a smooth, everywhere positive
fiber-sum denominator. Its normalized inverse-branch differentials are
controlled in actual metric tangent coordinates independently of collapse.
-/

noncomputable section
open Bundle Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The literal exponential fiber sum of the radial cutoff is smooth and at
least one everywhere. Short-path lifting supplies an actual unit-weight
preimage; no covering or noncollapsing hypothesis is used. -/
theorem contMDiff_one_le_intrinsicFramedExp_cutoff_fiberSum
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {ρ L R : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ)) ∧
      ∀ q : M, 1 ≤ fiberSum (intrinsicFramedExp g hEnorm p)
        (Real.radialSmoothCutoff ρ) q := by
  let F := intrinsicFramedExp g hEnorm p
  let w : E → ℝ := Real.radialSmoothCutoff ρ
  let U : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  obtain ⟨hw, hws⟩ := Real.hasCompactSupport_radialSmoothCutoff (E := E) hρ
  have hwU : tsupport w ⊆ U := hws.trans (Metric.ball_subset_ball (by linarith))
  refine ⟨hloc.contMDiff_fiberSum_of_tsupport_subset U
    (Real.contDiff_radialSmoothCutoff ρ).contMDiff hw hwU, ?_⟩
  intro q
  have hzero : {z : E | z ∈ Metric.ball (0 : E) (ρ / 2 - L) ∧ F z = p}.Nonempty := by
    refine ⟨0, ?_, intrinsicFrame_zero g hEnorm p⟩
    simp only [Metric.mem_ball, dist_self]
    linarith
  have hcount := encard_intrinsicFramedExp_fiber_ball_le_of_riemannianEDist_le
    g hEnorm p p q (s := ρ / 2 - L) hL (hdiam p q) (by linarith) hloc
  simp only [sub_add_cancel] at hcount
  obtain ⟨z, hz, hfz⟩ := Set.encard_pos.mp (hzero.encard_pos.trans_le hcount)
  have hzU : z ∈ U := Metric.ball_subset_ball (by linarith : ρ / 2 ≤ R) hz
  have hwz : w z = 1 := Real.radialSmoothCutoff_eq_one hρ (Metric.ball_subset_closedBall hz)
  have hwr := hw.comp_subtype_val_of_tsupport_subset hwU
  have hfU := (isLocalDiffeomorph_restrict_open U hloc).isLocalHomeomorph
  have hbound := hfU.weight_le_fiberSum hwr.isCompact
    (subset_tsupport (fun x : U => w x))
    (fun x => (Real.radialSmoothCutoff_mem_Icc ρ (x : E)).1)
    (x := ⟨z, hzU⟩) (y := q) hfz
  change w z ≤ fiberSum (fun x : U => F x) (fun x : U => w x) q at hbound
  rw [hwz] at hbound
  exact hbound.trans_eq (fiberSum_restrict_eq F (U := (U : Set E))
    ((subset_tsupport w).trans hwU) q)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem cutoff_branch_derivatives
    (g : SmoothRiemannianMetric I M) (F : E → M)
    (hF : MDifferentiable 𝓘(ℝ, E) I F) {R : ℝ}
    (hm : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E, (1 / 2 : ℝ) * ‖v‖^2 ≤
      g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v) (mfderiv 𝓘(ℝ, E) I F x v))
    (s : Finset (Metric.ball (0 : E) R))
    (e : Metric.ball (0 : E) R → OpenPartialHomeomorph (Metric.ball (0 : E) R) M)
    {W : Set M} (hW : IsOpen W)
    (he : ∀ x ∈ s, (fun z : Metric.ball (0 : E) R => F z) = e x ∧ W ⊆ (e x).target)
    {q : M} (hq : q ∈ W)
    (hb : ∀ i : s, MDifferentiableAt I 𝓘(ℝ, E) (fun y => ((e i).symm y : E)) q)
    (T : V →L[ℝ] TangentSpace I q)
    (hT : ∀ v : V, g.inner q (T v) (T v) ≤ ‖v‖^2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ i : s, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => Real.radialSmoothCutoff ρ ((e i).symm y : E)) q ∧
      ‖(mvfderiv I (fun y => Real.radialSmoothCutoff ρ ((e i).symm y : E)) q).comp T‖ ≤
        2 * Real.radialSmoothCutoffDerivativeConstant / ρ := by
  intro i
  have hright : (F ∘ (fun y => ((e i).symm y : E))) =ᶠ[𝓝 q] id := by
    filter_upwards [hW.mem_nhds hq] with y hy
    exact (congrFun (he i i.property).1 ((e i).symm y)).trans
      ((e i).right_inv ((he i i.property).2 hy))
  refine ⟨((Real.contDiff_radialSmoothCutoff ρ).contMDiff.mdifferentiable
    (by simp) _).comp q (hb i), ?_⟩
  exact norm_mvfderiv_radialSmoothCutoff_comp_rightInverse_le g hright (hF _)
    (hb i) (hm _ ((e i).symm q).property) T hT hρ

/-- The actual normalized radial-cutoff weights have total differential at most
`4 C 10^n / rho` in any metric-contracting tangent parametrization. The
constant is independent of the number of sheets and of collapse. -/
theorem sum_norm_mvfderiv_intrinsicFramedExp_cutoff_weights_le [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {ρ L R : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ) (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2)
    (s : Finset (Metric.ball (0 : E) R))
    (e : Metric.ball (0 : E) R → OpenPartialHomeomorph (Metric.ball (0 : E) R) M)
    {W : Set M} (hW : IsOpen W)
    (he : ∀ x ∈ s, (fun z : Metric.ball (0 : E) R => intrinsicFramedExp g hEnorm p z) =
      e x ∧ W ⊆ (e x).target)
    (hd : (s : Set (Metric.ball (0 : E) R)).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z : Metric.ball (0 : E) R, Real.radialSmoothCutoff ρ (z : E) ≠ 0 →
      intrinsicFramedExp g hEnorm p z ∈ W → ∃ x ∈ s, z ∈ (e x).source)
    {q : M} (hq : q ∈ W)
    (hb : ∀ i : s, MDifferentiableAt I 𝓘(ℝ, E) (fun y => ((e i).symm y : E)) q)
    (T : V →L[ℝ] TangentSpace I q)
    (hT : ∀ v : V, g.inner q (T v) (T v) ≤ ‖v‖^2) :
    (∑ i : s, ‖(mvfderiv I (fun y =>
      Real.radialSmoothCutoff ρ ((e i).symm y : E) /
        fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) q).comp T‖) ≤
      4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^Module.finrank ℝ E / ρ := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let F := intrinsicFramedExp g hEnorm p
  let w : E → ℝ := Real.radialSmoothCutoff ρ
  let U : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let fr : U → M := fun z => F z
  let wr : U → ℝ := fun z => w z
  let Ainner : Set U := {z | (z : E) ∈ Metric.ball 0 (ρ / 2)}
  let Aouter : Set U := {z | (z : E) ∈ Metric.ball 0 ρ}
  have hiR : Metric.ball (0 : E) (ρ / 2) ⊆ U :=
    Metric.ball_subset_ball (by linarith)
  have hoR : Metric.ball (0 : E) ρ ⊆ U := Metric.ball_subset_ball (by linarith)
  have hncard (r : ℝ) (hr : Metric.ball (0 : E) r ⊆ U) :
      {z : U | (z : E) ∈ Metric.ball 0 r ∧ fr z = q}.ncard =
        {z : E | z ∈ Metric.ball 0 r ∧ F z = q}.ncard :=
    ncard_fiber_restrict_eq F hr q
  have hratio := intrinsicFramedExp_sheet_count_ratio_le
    g hEnorm G p q hL hρ hscale hρR hdiam hloc hmetric hcomp
  obtain ⟨hw, hws⟩ := Real.hasCompactSupport_radialSmoothCutoff (E := E) hρ
  have hwU : tsupport w ⊆ U := hws.trans hoR
  have hwr := hw.comp_subtype_val_of_tsupport_subset hwU
  have hsum (y : M) : fiberSum fr wr y = fiberSum F w y :=
    fiberSum_restrict_eq F (U := (U : Set E)) ((subset_tsupport w).trans hwU) y
  have hwr0 (z : U) : 0 ≤ wr z := (Real.radialSmoothCutoff_mem_Icc ρ (z : E)).1
  have hwr1 (z : U) (hz : z ∈ Ainner) : wr z = 1 :=
    Real.radialSmoothCutoff_eq_one hρ (Metric.ball_subset_closedBall hz)
  have hwrA : support wr ⊆ Aouter := by
    intro z hz
    exact Metric.ball_subset_ball (by linarith : 3 * ρ / 4 ≤ ρ)
      (Real.support_radialSmoothCutoff_subset hρ hz)
  have hinner : 0 < ({z : U | z ∈ Ainner ∧ fr z = q}.ncard : ℝ) := by
    change 0 < ({z : U | (z : E) ∈ Metric.ball 0 (ρ / 2) ∧ fr z = q}.ncard : ℝ)
    rw [hncard _ hiR]
    exact_mod_cast hratio.1
  have houter : {z : U | z ∈ Aouter ∧ fr z = q}.Finite :=
    (finite_intrinsicFramedExp_fiber_ball g hEnorm p q
      (by linarith : ρ < R) hloc).preimage Subtype.val_injective.injOn
  have hbranches := cutoff_branch_derivatives g F
    ((intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp))
    (fun x hx v => by
      rw [← intrinsicFrameMetric_apply g hEnorm p, ← hmetric x hx]
      exact (hcomp x hx v).1) s e hW he hq hb T hT hρ
  have hfU := (isLocalDiffeomorph_restrict_open U hloc).isLocalHomeomorph
  have hbound :
      (∑ i : s, ‖(mvfderiv I (fun y => wr ((e i).symm y) / fiberSum fr wr y) q).comp T‖) ≤
        (2 * (2 * Real.radialSmoothCutoffDerivativeConstant / ρ)) *
          (({z : U | z ∈ Aouter ∧ fr z = q}.ncard : ℝ) /
            ({z : U | z ∈ Ainner ∧ fr z = q}.ncard : ℝ)) :=
    hfU.sum_norm_mvfderiv_normalized_inverseBranch_weights_comp_le_sheet_ratio
      hwr.isCompact (subset_tsupport wr) hwr0 hwr1 hwrA s e hW he hd hc hq T
      (fun i => (hbranches i).1)
      hinner houter (div_nonneg
        (mul_nonneg (by norm_num) Real.radialSmoothCutoffDerivativeConstant_pos.le) hρ.le)
      (fun i => (hbranches i).2)
  rw [show fiberSum fr wr = fiberSum F w from funext hsum] at hbound
  have hratioU : ({z : U | z ∈ Aouter ∧ fr z = q}.ncard : ℝ) /
      ({z : U | z ∈ Ainner ∧ fr z = q}.ncard : ℝ) ≤ (10 : ℝ)^Module.finrank ℝ E := by
    change ({z : U | (z : E) ∈ Metric.ball 0 ρ ∧ fr z = q}.ncard : ℝ) /
      ({z : U | (z : E) ∈ Metric.ball 0 (ρ / 2) ∧ fr z = q}.ncard : ℝ) ≤ _
    rw [hncard _ hoR, hncard _ hiR]
    exact hratio.2
  calc
    _ ≤ _ := hbound
    _ ≤ (2 * (2 * Real.radialSmoothCutoffDerivativeConstant / ρ)) *
        (10 : ℝ)^Module.finrank ℝ E :=
      mul_le_mul_of_nonneg_left hratioU (mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (by norm_num)
          Real.radialSmoothCutoffDerivativeConstant_pos.le) hρ.le))
    _ = _ := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
