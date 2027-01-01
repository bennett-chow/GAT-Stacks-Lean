/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonCover

/-!
# Fibre counts of the conjugate-radius exponential cover

For the framed exponential map `π = framedExpMap g p` and a radius `ρ`, the **fibre count**
`fiberCount g p y ρ = #{z ∈ B(0, ρ) | π z = y} ∈ ℕ∞` counts the lifts of `y` of norm `< ρ`. On a
collapsed region (for example a thin flat circle) these counts are large; the chart cutoff
controls them only through ratios.

Throughout, `π` is assumed defined and a local diffeomorphism on a Euclidean ball `B(0, R)`
(this is Lemma C, `ChartComparisonCover`).

## Main results

- `fiberCount_le_fiberCount_of_dist_lt`: (F1) if `d(p, y) < s` and `ρ + s < R`, then
  `N_p(ρ) ≤ N_y(ρ + s)` (DifferentialGeometry, path lifting).
- `fiberCount_le_fiberCount_center_of_dist_lt`: (F2) the reverse injection: if `d(p, y) < s` and
  `ρ + s < R`, then `N_y(ρ) ≤ N_p(ρ + s)`. Each lift `u` of `y` is sent to the endpoint of the
  lift of the loop "radial segment from `p` to `y` along `u`, then back to `p` along a short
  path"; uniqueness of lifts makes this injective.
- `fiberCount_lt_top`: (F3) the fibre counts below `R` are finite.
- `one_le_fiberCount_self`: `1 ≤ N_p(ρ)` for `ρ > 0`.
- `fiberCount_eq_zero_of_le_dist`: `N_y(ρ) = 0` unless `d(p, y) < ρ`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `nonempty_embedding_fiber_framedExpMap_center` from
`nonempty_embedding_fiber_framedExpMap` in `Geometry/Exponential/NormalCoordinates/Fiber.lean`;
`fiberCount_le_fiberCount_center_of_dist_lt` from `encard_fiber_framedExpMap_le` in
`Geometry/Exponential/NormalCoordinates/Fiber.lean`. Changes: the reverse injection (lifts of a
nearby point `y` into lifts of the centre `p`, where DG embeds lifts of `p` into lifts of `q`), and
the corresponding count.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The **fibre count** `N_y(ρ) = #{z ∈ B(0, ρ) | framedExpMap g p z = y}` of the framed
exponential cover centred at `p`, as an extended natural number. -/
def fiberCount (g : SmoothRiemannianMetric I M) (p y : M) (ρ : ℝ) : ℕ∞ :=
  {z : E | z ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p z = y}.encard

omit [I.Boundaryless] [T2Space M] in
theorem fiberCount_def (g : SmoothRiemannianMetric I M) (p y : M) (ρ : ℝ) :
    fiberCount g p y ρ =
      {z : E | z ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p z = y}.encard :=
  rfl

omit [I.Boundaryless] [T2Space M] in
/-- Fibre counts are monotone in the radius. -/
theorem fiberCount_mono (g : SmoothRiemannianMetric I M) (p y : M) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    fiberCount g p y ρ ≤ fiberCount g p y ρ' :=
  Set.encard_le_encard fun _ hz => ⟨Metric.ball_subset_ball h hz.1, hz.2⟩

/-- The centre has at least one lift, namely `0`. -/
theorem one_le_fiberCount_self (g : SmoothRiemannianMetric I M) (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    1 ≤ fiberCount g p p ρ := by
  have h0 : (0 : E) ∈ {z : E | z ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p z = p} := by
    refine ⟨Metric.mem_ball_self hρ, ?_⟩
    rw [framedExpMap_apply, map_zero]
    exact expMap_zero g p
  exact Set.one_le_encard_iff_nonempty.mpr ⟨0, h0⟩

/-- A point with a lift of norm `< ρ` lies in the metric ball `B(p, ρ)`: `N_y(ρ) = 0` unless
`d(p, y) < ρ`. -/
theorem fiberCount_eq_zero_of_le_dist (g : SmoothRiemannianMetric I M) (p y : M) {ρ : ℝ}
    (hdom : ∀ z ∈ Metric.ball (0 : E) ρ, normalFrame g p z ∈ expDomain g p)
    (hy : ENNReal.ofReal ρ ≤ riemannianEDistOf g p y) :
    fiberCount g p y ρ = 0 := by
  rw [fiberCount, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, rfl⟩
  have hzρ : ‖z‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hle := riemannianEDistOf_framedExpMap_le g p (hdom z hz)
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  exact absurd (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).2 hzρ)) (not_lt.2 hy)

/-- **(F1) Lifts of the centre push forward to lifts of nearby points.** If `d(p, y) < s` and
`ρ + s < R`, then `N_p(ρ) ≤ N_y(ρ + s)`. -/
theorem fiberCount_le_fiberCount_of_dist_lt (g : SmoothRiemannianMetric I M) {p y : M}
    {R ρ s : ℝ} (hys : riemannianEDistOf g p y < ENNReal.ofReal s) (hfit : ρ + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R)) :
    fiberCount g p p ρ ≤ fiberCount g p y (ρ + s) :=
  encard_fiber_framedExpMap_le g hys hfit hdom hloc

/-- **The reverse injection.** If `d(p, y) < s` and `ρ + s < R`, the lifts of `y` of norm `< ρ`
embed into the lifts of `p` of norm `< ρ + s`: lift the loop that runs from `p` to `y` along the
radial segment of a lift `u`, then back to `p` along a path of length `< s`. -/
theorem nonempty_embedding_fiber_framedExpMap_center (g : SmoothRiemannianMetric I M)
    {p y : M} {R ρ s : ℝ} (hys : riemannianEDistOf g p y < ENNReal.ofReal s)
    (hfit : ρ + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R)) :
    Nonempty
      ({u : E | u ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p u = y} ↪
        {u : E | u ∈ Metric.ball (0 : E) (ρ + s) ∧ framedExpMap g p u = p}) := by
  classical
  by_cases hρ : 0 < ρ
  swap
  · have hempty : IsEmpty
        {u : E | u ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p u = y} :=
      ⟨fun u => (not_lt.mpr (le_of_not_gt hρ))
        ((norm_nonneg (u : E)).trans_lt (by
          simpa only [Metric.mem_ball, dist_zero_right] using u.2.1))⟩
    exact ⟨Function.Embedding.ofIsEmpty⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hs : 0 < s := ENNReal.ofReal_pos.mp (zero_le.trans_lt hys)
  have hyp : riemannianEDistOf g y p < ENNReal.ofReal s := by
    rwa [riemannianEDistOf_comm]
  obtain ⟨c, hcFlat, hcLen⟩ :=
    Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt (I := I) hyp
  have hR : 0 < R := (add_pos hρ hs).trans hfit
  have hρR : ρ < R := by linarith
  let F : E → M := framedExpMap g p
  let U : Set E := Metric.ball (0 : E) R
  let S : Set E := {u | u ∈ Metric.ball (0 : E) ρ ∧ F u = y}
  have huNorm (u : S) : ‖(u : E)‖ < ρ := by
    simpa only [Metric.mem_ball, dist_zero_right] using u.2.1
  have huU (u : S) : (u : E) ∈ U :=
    Metric.ball_subset_ball hρR.le u.2.1
  let radial (u : S) : Path p (F u) :=
    (radialPath g p (normalFrame g p u) (hdom u (huU u))).withSittingInstants
  let leg (u : S) : Path p y := (radial u).cast rfl u.2.2.symm
  let path (u : S) : Path p p := (leg u).trans c
  have hradialFlat (u : S) :
      Path.IsContMDiffWithSittingInstants (I := I) 1 (radial u) :=
    Path.isContMDiffWithSittingInstants_withSittingInstants
      (radialPath g p (normalFrame g p u) (hdom u (huU u)))
        ((contMDiffOn_extend_radialPath g p _ _).of_le (by norm_num))
  have hlegFlat (u : S) :
      Path.IsContMDiffWithSittingInstants (I := I) 1 (leg u) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [leg, Path.extend_cast] using (hradialFlat u).contMDiff
    · simpa only [leg, Path.extend_cast] using (hradialFlat u).eventuallyEq_zero
    · simpa only [leg, Path.extend_cast, u.2.2] using
        (hradialFlat u).eventuallyEq_one
  have hlegLen (u : S) :
      Path.riemannianELength (I := I) (leg u) = ENNReal.ofReal ‖(u : E)‖ := by
    have hflatLen := Path.riemannianELength_withSittingInstants (I := I)
      (radialPath g p (normalFrame g p u) (hdom u (huU u)))
      ((contMDiffOn_extend_radialPath g p _ _).mdifferentiableOn (by simp))
    have hlen := hflatLen.trans
      (riemannianELength_radialPath g hEnorm p (normalFrame g p u) (hdom u (huU u)))
    rw [normalFrame_inner, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg (u : E))] at hlen
    exact hlen
  have hpathFlat (u : S) :
      Path.IsContMDiffWithSittingInstants (I := I) 1 (path u) :=
    (hlegFlat u).trans hcFlat
  have hpathSmall (u : S) :
      Path.riemannianELength (I := I) (path u) < ENNReal.ofReal (ρ + s) := by
    dsimp only [path]
    rw [Path.riemannianELength_trans
      ((hlegFlat u).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
      (hcFlat.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero), hlegLen u]
    exact (ENNReal.add_lt_add
      ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (huNorm u)) hcLen).trans_eq
        (ENNReal.ofReal_add hρ.le hs.le).symm
  have hex (u : S) :
      ∃ η : ℝ → E, isLiftOn F (path u).extend U 0 0 1 η := by
    apply exists_isLiftOn_framedExpMap g hEnorm p zero_le_one
      (hpathFlat u).contMDiff.contMDiffOn (Path.extend_zero _)
    · exact (hpathSmall u).trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hfit)
    · exact hdom
    · exact hloc
  let lift (u : S) : ℝ → E := Classical.choose (hex u)
  have hlift (u : S) : isLiftOn F (path u).extend U 0 0 1 (lift u) :=
    Classical.choose_spec (hex u)
  have hliftNorm (u : S) : ‖lift u 1‖ < ρ + s := by
    have hcd := (hlift u).contDiffOn hloc (hpathFlat u).contMDiff.contMDiffOn
    have hrad := norm_le_pathELength_framedExpMap g hEnorm p zero_le_one
      (hlift u).2.1 hcd (fun t ht => hdom (lift u t) ((hlift u).mapsTo ht))
    have hlen : Manifold.pathELength I (F ∘ lift u) 0 1 =
        Path.riemannianELength (I := I) (path u) :=
      Manifold.pathELength_congr (fun t ht => (hlift u).2.2 t ht |>.2)
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos hρ hs)).mp
      ((hrad.trans_eq hlen).trans_lt (hpathSmall u))
  let f : S → {u : E | u ∈ Metric.ball (0 : E) (ρ + s) ∧ F u = p} :=
    fun u => ⟨lift u 1, by
      constructor
      · simpa only [Metric.mem_ball, dist_zero_right] using hliftNorm u
      · simpa only [Path.extend_one] using
          ((hlift u).2.2 1 ⟨zero_le_one, le_rfl⟩).2⟩
  refine ⟨⟨f, ?_⟩⟩
  intro u v huv
  apply Subtype.ext
  let ray (w : S) : ℝ → E :=
    fun t => Real.smoothTransition (3 * t - 1) • (w : E)
  have hrayOne (w : S) : ray w 1 = (w : E) := by
    simp only [ray, show 3 * (1 : ℝ) - 1 = 2 by norm_num,
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2), one_smul]
  have hrayLift (w : S) : isLiftOn F (leg w).extend U 0 0 1 (ray w) := by
    refine ⟨?_, ?_, ?_⟩
    · exact ((Real.smoothTransition.continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).smul
          continuous_const).continuousOn
    · simp only [ray, mul_zero, zero_sub,
        Real.smoothTransition.zero_of_nonpos (by norm_num : -(1 : ℝ) ≤ 0), zero_smul]
    · intro t _
      constructor
      · change ray w t ∈ Metric.ball (0 : E) R
        rw [Metric.mem_ball, dist_zero_right]
        have ht : |Real.smoothTransition (3 * t - 1)| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have hnorm : ‖ray w t‖ ≤ ‖(w : E)‖ := by
          simpa only [ray, norm_smul, Real.norm_eq_abs, one_mul] using
            mul_le_mul_of_nonneg_right ht (norm_nonneg (w : E))
        exact hnorm.trans_lt ((huNorm w).trans hρR)
      · have heq : (leg w).extend = (radial w).extend :=
          Path.extend_cast (radial w) rfl w.2.2.symm
        rw [heq]
        change F (ray w t) =
          (radialPath g p (normalFrame g p w) (hdom w (huU w))).withSittingInstants.extend t
        rw [extend_radialPath_withSittingInstants]
        simp only [F, framedExpMap_apply, ray, map_smul]
  have hend : lift u 1 = lift v 1 := congrArg Subtype.val huv
  have hray := isLiftOn.end_eq_of_append Metric.isOpen_ball hloc
    (hrayLift u) (hrayLift v) (hlift u) (hlift v) hend
  exact (hrayOne u).symm.trans (hray.trans (hrayOne v))

/-- **(F2) Lifts of nearby points pull back to lifts of the centre.** If `d(p, y) < s` and
`ρ + s < R`, then `N_y(ρ) ≤ N_p(ρ + s)`. -/
theorem fiberCount_le_fiberCount_center_of_dist_lt (g : SmoothRiemannianMetric I M)
    {p y : M} {R ρ s : ℝ} (hys : riemannianEDistOf g p y < ENNReal.ofReal s)
    (hfit : ρ + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R)) :
    fiberCount g p y ρ ≤ fiberCount g p p (ρ + s) := by
  obtain ⟨f⟩ := nonempty_embedding_fiber_framedExpMap_center g hys hfit hdom hloc
  exact f.encard_le

omit [I.Boundaryless] in
/-- **(F3) The fibre counts are finite below the cover radius.** If `π` is a local
diffeomorphism on `B(0, R)` and `ρ < R`, then `N_y(ρ) < ∞` for every `y`: the fibre is a discrete
subset of the compact ball `B̄(0, ρ)`. -/
theorem fiberCount_lt_top (g : SmoothRiemannianMetric I M) (p y : M) {R ρ : ℝ} (hρR : ρ < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R)) :
    fiberCount g p y ρ < ⊤ := by
  classical
  let F : E → M := framedExpMap g p
  let K : Set E := {z | z ∈ Metric.closedBall (0 : E) ρ ∧ F z = y}
  have hKsub : K ⊆ Metric.ball (0 : E) R := fun z hz =>
    Metric.closedBall_subset_ball hρR hz.1
  have hcont : ContinuousOn F (Metric.ball (0 : E) R) := fun z hz => by
    obtain ⟨Φ, hzΦ, hFΦ⟩ := hloc ⟨z, hz⟩
    have hnhds : Φ.source ∈ 𝓝 z := Φ.open_source.mem_nhds hzΦ
    have hca : ContinuousAt Φ z := Φ.contMDiffOn_toFun.continuousOn.continuousAt hnhds
    exact (hca.congr (Filter.eventuallyEq_of_mem hnhds fun w hw =>
      (hFΦ hw).symm)).continuousWithinAt
  have hKclosed : IsClosed K := by
    have hcball : IsClosed (Metric.closedBall (0 : E) ρ) := Metric.isClosed_closedBall
    have hcontK : ContinuousOn F (Metric.closedBall (0 : E) ρ) :=
      hcont.mono (Metric.closedBall_subset_ball hρR)
    exact hcontK.preimage_isClosed_of_isClosed hcball isClosed_singleton
  have hKcpt : IsCompact K :=
    (isCompact_closedBall (0 : E) ρ).of_isClosed_subset hKclosed fun _ hz => hz.1
  -- each point of `K` has an open neighbourhood on which `F` is injective
  have hnbhd : ∀ z ∈ K, ∃ V : Set E, IsOpen V ∧ z ∈ V ∧ InjOn F V := by
    intro z hz
    obtain ⟨Φ, hzΦ, hFΦ⟩ := hloc ⟨z, hKsub hz⟩
    refine ⟨Φ.source, Φ.open_source, hzΦ, fun a ha b hb hab => ?_⟩
    have hab' : Φ a = Φ b := by rw [← hFΦ ha, ← hFΦ hb]; exact hab
    exact Φ.toPartialEquiv.injOn ha hb hab'
  choose! V hVopen hzV hVinj using hnbhd
  obtain ⟨t, htK, hcover⟩ := hKcpt.elim_nhds_subcover V fun z hz =>
    (hVopen z hz).mem_nhds (hzV z hz)
  have hKfin : K.Finite := by
    have hsub : K ⊆ ⋃ z ∈ t, (K ∩ V z) := fun w hw => by
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (hcover hw)
      exact Set.mem_biUnion hzt ⟨hw, hwz⟩
    refine (t.finite_toSet.biUnion fun z hz => ?_).subset hsub
    exact Set.Subsingleton.finite fun a ha b hb =>
      hVinj z (htK z hz) ha.2 hb.2 (ha.1.2.trans hb.1.2.symm)
  have hsub : {z | z ∈ Metric.ball (0 : E) ρ ∧ F z = y} ⊆ K :=
    fun z hz => ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
  exact (hKfin.subset hsub).encard_lt_top

/-- The **cover sum** `A(y) = ∑_{z ∈ π⁻¹ y ∩ B(0, R)} F z` of a function `F : E → ℝ` over the lifts
of `y` under the framed exponential map. It is a genuinely finite sum when `F` is supported in a
closed ball of radius `< R` and `π` is a local diffeomorphism on `B(0, R)`. -/
def coverSum (g : SmoothRiemannianMetric I M) (p : M) (R : ℝ) (F : E → ℝ) (y : M) : ℝ :=
  ∑ᶠ z ∈ {z : E | z ∈ Metric.ball (0 : E) R ∧ framedExpMap g p z = y}, F z

omit [I.Boundaryless] in
/-- **(P3) The local sheet form of a cover sum.** If `π` is a local diffeomorphism on `B(0, R)`
and `0 ≤ b < R`, then every `y₀` has an open neighbourhood `W`, a finite set `Z` of lifts of `y₀`
in `B̄(0, b)` and partial inverses `(Φ z).symm` of `π` (with `(Φ z).symm y₀ = z`) such that for
every `F` supported in `B̄(0, b)`, `A = ∑_{z ∈ Z} F ∘ (Φ z).symm` on `W`. -/
theorem exists_coverSum_eq_sum_sheets (g : SmoothRiemannianMetric I M) (p : M) {R b : ℝ}
    (hb : 0 ≤ b) (hbR : b < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R))
    (y₀ : M) :
    ∃ (Z : Finset E) (Φ : E → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (W : Set M),
      IsOpen W ∧ y₀ ∈ W ∧
      (∀ z ∈ Z, z ∈ Metric.closedBall (0 : E) b ∧ framedExpMap g p z = y₀ ∧
        z ∈ (Φ z).source ∧ (Φ z).source ⊆ Metric.ball (0 : E) R ∧
        EqOn (framedExpMap g p) (Φ z) (Φ z).source ∧ W ⊆ (Φ z).target) ∧
      ∀ F : E → ℝ, support F ⊆ Metric.closedBall (0 : E) b → ∀ y ∈ W,
        coverSum g p R F y = ∑ z ∈ Z, F ((Φ z).symm y) := by
  classical
  let pr : E → M := framedExpMap g p
  have hcont : ContinuousOn pr (Metric.ball (0 : E) R) := fun z hz => by
    obtain ⟨Φ, hzΦ, hFΦ⟩ := hloc ⟨z, hz⟩
    have hnhds : Φ.source ∈ 𝓝 z := Φ.open_source.mem_nhds hzΦ
    have hca : ContinuousAt Φ z := Φ.contMDiffOn_toFun.continuousOn.continuousAt hnhds
    exact (hca.congr (Filter.eventuallyEq_of_mem hnhds fun w hw =>
      (hFΦ hw).symm)).continuousWithinAt
  -- the lifts of `y₀` in the closed ball form a finite set
  let K₀ : Set E := {z | z ∈ Metric.closedBall (0 : E) b ∧ pr z = y₀}
  have hK₀fin : K₀.Finite := by
    have hlt := fiberCount_lt_top g p y₀ (ρ := (b + R) / 2) (by linarith) hloc
    have hsub : K₀ ⊆ {z | z ∈ Metric.ball (0 : E) ((b + R) / 2) ∧ framedExpMap g p z = y₀} :=
      fun z hz => ⟨Metric.closedBall_subset_ball (by linarith) hz.1, hz.2⟩
    exact Set.encard_lt_top_iff.1 ((Set.encard_le_encard hsub).trans_lt hlt)
  let Z : Finset E := hK₀fin.toFinset
  have hZ : ∀ z, z ∈ Z ↔ z ∈ K₀ := fun z => hK₀fin.mem_toFinset
  have hZball : ∀ z ∈ Z, z ∈ Metric.ball (0 : E) R := fun z hz =>
    Metric.closedBall_subset_ball hbR ((hZ z).1 hz).1
  have : Nonempty (PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) :=
    ⟨(hloc ⟨0, Metric.mem_ball_self (hb.trans_lt hbR)⟩).choose⟩
  -- a partial diffeomorphism with source in the ball around every lift
  have hex : ∀ z ∈ Z, ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      z ∈ Φ.source ∧ Φ.source ⊆ Metric.ball (0 : E) R ∧ EqOn pr Φ Φ.source := by
    intro z hz
    obtain ⟨Ψ, hzΨ, hprΨ⟩ := hloc ⟨z, hZball z hz⟩
    let Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
      { toPartialEquiv := Ψ.toPartialEquiv.restr (Metric.ball (0 : E) R)
        open_source := Ψ.open_source.inter Metric.isOpen_ball
        open_target := Ψ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
          Ψ.open_target Metric.isOpen_ball
        contMDiffOn_toFun := Ψ.contMDiffOn_toFun.mono inter_subset_left
        contMDiffOn_invFun := Ψ.contMDiffOn_invFun.mono inter_subset_left }
    exact ⟨Φ, ⟨hzΨ, hZball z hz⟩, inter_subset_right, fun x hx => hprΨ hx.1⟩
  choose! Φ hΦsrc hΦball hΦeq using hex
  -- disjoint neighbourhoods of the lifts
  obtain ⟨O, hO, hdisj⟩ := Z.finite_toSet.t2_separation
  -- the part of the closed ball not covered by the sheets
  let Kc : Set E := Metric.closedBall (0 : E) b \ ⋃ z ∈ Z, (Φ z).source
  have hKcsub : Kc ⊆ Metric.ball (0 : E) R := fun z hz =>
    Metric.closedBall_subset_ball hbR hz.1
  have hKcpt : IsCompact Kc := by
    refine (isCompact_closedBall (0 : E) b).of_isClosed_subset ?_ sdiff_subset
    exact Metric.isClosed_closedBall.sdiff
      (isOpen_biUnion fun z _ => (Φ z).open_source)
  have hprKc : IsClosed (pr '' Kc) :=
    (hKcpt.image_of_continuousOn (hcont.mono hKcsub)).isClosed
  let W : Set M := (pr '' Kc)ᶜ ∩
    ⋂ z ∈ Z, ((Φ z).target ∩ (Φ z).symm ⁻¹' O z)
  have hWopen : IsOpen W := by
    refine hprKc.isOpen_compl.inter (isOpen_biInter_finset fun z _ => ?_)
    exact (Φ z).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage (Φ z).open_target
      (hO z).2
  have hsymm0 : ∀ z ∈ Z, (Φ z).symm y₀ = z := by
    intro z hz
    have hprz : pr z = y₀ := ((hZ z).1 hz).2
    rw [← hprz, hΦeq z hz (hΦsrc z hz)]
    exact (Φ z).left_inv (hΦsrc z hz)
  have hy₀W : y₀ ∈ W := by
    refine ⟨?_, mem_iInter₂.2 fun z hz => ⟨?_, ?_⟩⟩
    · rintro ⟨z', hz', hprz'⟩
      have hz'Z : z' ∈ Z := (hZ z').2 ⟨hz'.1, hprz'⟩
      exact hz'.2 (mem_biUnion hz'Z (hΦsrc z' hz'Z))
    · have hprz : pr z = y₀ := ((hZ z).1 hz).2
      rw [← hprz, hΦeq z hz (hΦsrc z hz)]
      exact (Φ z).map_source (hΦsrc z hz)
    · change (Φ z).symm y₀ ∈ O z
      rw [hsymm0 z hz]
      exact (hO z).1
  refine ⟨Z, Φ, W, hWopen, hy₀W, fun z hz => ⟨((hZ z).1 hz).1, ((hZ z).1 hz).2,
    hΦsrc z hz, hΦball z hz, hΦeq z hz, fun y hy => (mem_iInter₂.1 hy.2 z hz).1⟩, ?_⟩
  intro F hF y hy
  have hyT : ∀ z ∈ Z, y ∈ (Φ z).target := fun z hz => (mem_iInter₂.1 hy.2 z hz).1
  have hyO : ∀ z ∈ Z, (Φ z).symm y ∈ O z := fun z hz => (mem_iInter₂.1 hy.2 z hz).2
  have hinj : Set.InjOn (fun z => (Φ z).symm y) (Z : Set E) := by
    intro z₁ hz₁ z₂ hz₂ h12
    by_contra hne
    have hd := hdisj hz₁ hz₂ hne
    have h12' : (Φ z₁).symm y = (Φ z₂).symm y := h12
    have h2 : (Φ z₁).symm y ∈ O z₂ := by
      rw [h12']
      exact hyO z₂ hz₂
    exact Set.disjoint_left.1 hd (hyO z₁ hz₁) h2
  have hsum := finsum_mem_eq_sum_of_subset F (s := {z : E | z ∈ Metric.ball (0 : E) R ∧
      framedExpMap g p z = y}) (t := Z.image fun z => (Φ z).symm y) ?_ ?_
  · rw [coverSum, hsum, Finset.sum_image hinj]
  · rintro z' ⟨⟨hz'R, hprz'⟩, hFz'⟩
    have hz'b : z' ∈ Metric.closedBall (0 : E) b := hF hFz'
    have hz'S : z' ∈ ⋃ z ∈ Z, (Φ z).source := by
      by_contra hns
      exact hy.1 ⟨z', ⟨hz'b, hns⟩, hprz'⟩
    obtain ⟨z, hz, hz'z⟩ := mem_iUnion₂.1 hz'S
    rw [Finset.coe_image]
    refine ⟨z, hz, ?_⟩
    change (Φ z).symm y = z'
    have hΦz' : (Φ z) z' = y := by
      rw [← hΦeq z hz hz'z]
      exact hprz'
    rw [← hΦz']
    exact (Φ z).left_inv hz'z
  · intro z' hz'
    rw [Finset.coe_image] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    have hsrc : (Φ z).symm y ∈ (Φ z).source := (Φ z).map_target (hyT z hz)
    refine ⟨hΦball z hz hsrc, ?_⟩
    change pr ((Φ z).symm y) = y
    rw [hΦeq z hz hsrc]
    exact (Φ z).right_inv (hyT z hz)

omit [I.Boundaryless] in
/-- **(P1) Cover sums are smooth.** If `π` is a local diffeomorphism on `B(0, R)` and `F` is a
smooth function supported in `B̄(0, b)`, `0 ≤ b < R`, then the cover sum is smooth on `M`. -/
theorem contMDiff_coverSum (g : SmoothRiemannianMetric I M) (p : M) {R b : ℝ}
    (hb : 0 ≤ b) (hbR : b < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R))
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (hFsupp : support F ⊆ Metric.closedBall (0 : E) b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (coverSum g p R F) := by
  intro y₀
  obtain ⟨Z, Φ, W, hW, hy₀, hZ, hrep⟩ := exists_coverSum_eq_sum_sheets g p hb hbR hloc y₀
  have hsum : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ z ∈ Z, F ((Φ z).symm y)) W := by
    refine contMDiffOn_finsetSum fun z hz => ?_
    exact hF.contMDiff.comp_contMDiffOn ((Φ z).contMDiffOn_invFun.mono (hZ z hz).2.2.2.2.2)
  exact (hsum.contMDiffAt (hW.mem_nhds hy₀)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hW.mem_nhds hy₀) fun y hy => hrep F hFsupp y hy)

/-- **(P2) The support of a cover sum.** If the framed ball `B(0, R)` lies in the exponential
domain and `F` is supported in `B̄(0, b)`, then the cover sum vanishes off the closed metric ball
`{d(p, ·) ≤ b}`, and so does its topological support. -/
theorem tsupport_coverSum_subset (g : SmoothRiemannianMetric I M) (p : M) {R b : ℝ}
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    {F : E → ℝ} (hFsupp : support F ⊆ Metric.closedBall (0 : E) b) :
    tsupport (coverSum g p R F) ⊆ {y | riemannianEDistOf g p y ≤ ENNReal.ofReal b} := by
  have hclosed : IsClosed {y | riemannianEDistOf g p y ≤ ENNReal.ofReal b} :=
    isClosed_le (continuous_riemannianEDist g p) continuous_const
  refine closure_minimal (fun y hy => ?_) hclosed
  obtain ⟨z, ⟨hzR, rfl⟩, hFz⟩ := exists_ne_zero_of_finsum_mem_ne_zero hy
  have hzb : ‖z‖ ≤ b := by simpa only [Metric.mem_closedBall, dist_zero_right] using hFsupp hFz
  exact (riemannianEDistOf_framedExpMap_le g p (hdom z hzR)).trans
    (ENNReal.ofReal_le_ofReal hzb)

omit [I.Boundaryless] [T2Space M] in
/-- **Upper bound of a cover sum by a fibre count.** If `F ≤ 1` is supported in `B̄(0, b)`,
`b < b'` and the fibre in `B(0, b')` is finite, then `A(y) ≤ N_y(b')`. -/
theorem ofReal_coverSum_le_fiberCount (g : SmoothRiemannianMetric I M) (p y : M) {R b b' : ℝ}
    (hbb' : b < b') {F : E → ℝ} (hF1 : ∀ z, F z ≤ 1)
    (hFsupp : support F ⊆ Metric.closedBall (0 : E) b) (hfin : fiberCount g p y b' < ⊤) :
    ENNReal.ofReal (coverSum g p R F y) ≤ (fiberCount g p y b' : ℝ≥0∞) := by
  classical
  set s : Set E := {z : E | z ∈ Metric.ball (0 : E) R ∧ framedExpMap g p z = y}
  set s' : Set E := {z : E | z ∈ Metric.ball (0 : E) b' ∧ framedExpMap g p z = y}
  have hsub : s ∩ support F ⊆ s' := fun z hz =>
    ⟨Metric.closedBall_subset_ball hbb' (hFsupp hz.2), hz.1.2⟩
  have hs'fin : s'.Finite := Set.encard_lt_top_iff.1 hfin
  have hTfin : (s ∩ support F).Finite := hs'fin.subset hsub
  rw [coverSum, finsum_mem_eq_sum F hTfin]
  have hle : ∑ z ∈ hTfin.toFinset, F z ≤ (hTfin.toFinset.card : ℝ) := by
    calc ∑ z ∈ hTfin.toFinset, F z ≤ ∑ _z ∈ hTfin.toFinset, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => hF1 z
      _ = (hTfin.toFinset.card : ℝ) := by simp
  have hcard : (hTfin.toFinset.card : ℕ∞) ≤ fiberCount g p y b' := by
    rw [← hTfin.encard_eq_coe_toFinset_card]
    exact Set.encard_le_encard hsub
  calc ENNReal.ofReal (∑ z ∈ hTfin.toFinset, F z) ≤
        ENNReal.ofReal (hTfin.toFinset.card : ℝ) := ENNReal.ofReal_le_ofReal hle
    _ = ((hTfin.toFinset.card : ℕ∞) : ℝ≥0∞) := by simp
    _ ≤ (fiberCount g p y b' : ℝ≥0∞) := ENat.toENNReal_mono hcard

omit [I.Boundaryless] [T2Space M] in
/-- **Lower bound of a cover sum by a fibre count.** If `0 ≤ F`, `F = 1` on `B(0, a)`, `F` is
supported in `B̄(0, b)` and the fibre of `y` in `B(0, b')`, `b < b' ≤ R`, is finite, then
`N_y(a) ≤ A(y)` for `a ≤ R`. -/
theorem fiberCount_le_ofReal_coverSum (g : SmoothRiemannianMetric I M) (p y : M)
    {R a b b' : ℝ} (haR : a ≤ R) (hbb' : b < b') {F : E → ℝ}
    (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z ∈ Metric.ball (0 : E) a, F z = 1)
    (hFsupp : support F ⊆ Metric.closedBall (0 : E) b) (hfin : fiberCount g p y b' < ⊤) :
    (fiberCount g p y a : ℝ≥0∞) ≤ ENNReal.ofReal (coverSum g p R F y) := by
  classical
  set s : Set E := {z : E | z ∈ Metric.ball (0 : E) R ∧ framedExpMap g p z = y}
  set s' : Set E := {z : E | z ∈ Metric.ball (0 : E) b' ∧ framedExpMap g p z = y}
  set sa : Set E := {z : E | z ∈ Metric.ball (0 : E) a ∧ framedExpMap g p z = y}
  have hsub : s ∩ support F ⊆ s' := fun z hz =>
    ⟨Metric.closedBall_subset_ball hbb' (hFsupp hz.2), hz.1.2⟩
  have hs'fin : s'.Finite := Set.encard_lt_top_iff.1 hfin
  have hTfin : (s ∩ support F).Finite := hs'fin.subset hsub
  have hasub : sa ⊆ s ∩ support F := fun z hz =>
    ⟨⟨Metric.ball_subset_ball haR hz.1, hz.2⟩, by rw [mem_support, hF1 z hz.1]; norm_num⟩
  have hafin : sa.Finite := hTfin.subset hasub
  rw [coverSum, finsum_mem_eq_sum F hTfin]
  have hsubF : hafin.toFinset ⊆ hTfin.toFinset := Set.Finite.toFinset_subset_toFinset.2 hasub
  have hge : (hafin.toFinset.card : ℝ) ≤ ∑ z ∈ hTfin.toFinset, F z := by
    calc (hafin.toFinset.card : ℝ) = ∑ z ∈ hafin.toFinset, F z := by
          rw [Finset.sum_congr rfl fun z hz => hF1 z ((hafin.mem_toFinset).1 hz).1]
          simp
      _ ≤ ∑ z ∈ hTfin.toFinset, F z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubF fun z _ _ => hF0 z
  have hcard : fiberCount g p y a = (hafin.toFinset.card : ℕ∞) :=
    hafin.encard_eq_coe_toFinset_card
  rw [hcard]
  calc ((hafin.toFinset.card : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (hafin.toFinset.card : ℝ) := by
        simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal hge

end RicciFlow.Geometry.ChartCutoff
