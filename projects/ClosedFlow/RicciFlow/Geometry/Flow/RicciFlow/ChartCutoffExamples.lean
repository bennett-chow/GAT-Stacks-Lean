/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoff
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompactExamples
import DifferentialGeometry.Geometry.Metric.Path.Speed

/-!
# The chart cutoff on the static flat circle: a collapsed example

The static flat circle `staticCircle t = (ℝ/ℤ, dθ²)` (circumference `1`) at scale `r = 2` is
collapsed: its injectivity radius `1/2` is far below `r`, so the framed exponential map from
`T_0 S¹` wraps around the circle and the centre has at least two lifts of norm `< 2`. The chart
cutoff of `ChartCutoff` nevertheless applies, with the dimension constant `C(1)`.

**The scale `r = 2` is degenerate for the cutoff** (R-AIR4 AD-2): every point lies within `1/2`
of `0`, so the plateau `B(0, r/4) = B(0, 1/2)` is the circle minus the antipode, continuity
forces `w ≡ 1`, and the derivative bounds hold trivially. At `r = 2` the examples show only that
collapse is real and the hypotheses are satisfiable. The scale `r = 4/5` combines collapse with a
non-constant cutoff: the framed exponential map is still not injective on `B(0, 3r/2)`
(`N_0(6/5) ≥ 2`), while the plateau is `B(0, 1/5)` and `tsupport w ⊆ B(0, 2/5)`; the antipode
`1/2` is at distance `1/2 > 2/5` from `0`, so `w(1/2) = 0 ≠ 1 = w(0)`. (That lower distance
bound is not formalized here, so the non-constancy is not part of the Lean statement.)

## Main results

- `two_le_fiberCount_of_forall_dist_lt`: on a compact manifold whose points all lie within `s`
  of `p`, the framed exponential cover has `N_p(ρ + s) ≥ 2` when `s < ρ` (otherwise `π` would
  be a homeomorphism from a Euclidean ball onto a compact space).
- `riemannianEDistOf_staticCircle_zero_le`: every point of the circle is within `1/2` of `0`.
- `two_le_fiberCount_staticCircle`: `N_0(2) ≥ 2` for the static flat circle (collapse).
- `exists_cutoff_staticCircle`: the chart cutoff exists for the static flat circle at `r = 2`
  (degenerate: `w ≡ 1`).
- `two_le_fiberCount_staticCircle_six_fifths`: `N_0(6/5) ≥ 2`, the collapse at `r = 4/5`.
- `exists_cutoff_staticCircle_four_fifths`: collapse and the chart cutoff at `r = 4/5`, where the
  cutoff is not constant.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff.Examples

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates
open Bamler.StdParabolic.StaticCircle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Compactness forces wrapping.** If every point of the compact manifold `M` lies within `s`
of `p`, `s < ρ`, `ρ + s < R`, and `π` is a local diffeomorphism on `B(0, R)`, then the centre has
at least two lifts of norm `< ρ + s`. Otherwise every fibre in `B(0, ρ)` would be a single point
by (F1) and (F2), and `π` would be a homeomorphism of the non-compact ball onto `M`. -/
theorem two_le_fiberCount_of_forall_dist_lt (g : SmoothRiemannianMetric I M) (p : M)
    {R ρ s : ℝ} (hsρ : s < ρ) (hfit : ρ + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R))
    (hdist : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal s) :
    2 ≤ fiberCount g p p (ρ + s) := by
  classical
  by_contra hlt
  have hle1 : fiberCount g p p (ρ + s) ≤ 1 := by
    rw [not_le] at hlt
    exact Order.le_of_lt_succ hlt
  have hs : 0 < s := by
    have h := hdist p
    rw [riemannianEDistOf_self] at h
    exact ENNReal.ofReal_pos.1 h
  have hρ : 0 < ρ := hs.trans hsρ
  -- every fibre in `B(0, ρ)` has exactly one point
  have hone : ∀ y, {z : E | z ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p z = y}.encard = 1 := by
    intro y
    apply le_antisymm
    · exact (fiberCount_le_fiberCount_center_of_dist_lt g (hdist y) hfit hdom hloc).trans hle1
    · have h1 := one_le_fiberCount_self g p (sub_pos.2 hsρ)
      have h2 := fiberCount_le_fiberCount_of_dist_lt g (ρ := ρ - s) (hdist y)
        (by linarith) hdom hloc
      rw [sub_add_cancel] at h2
      exact h1.trans h2
  let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) ρ, Metric.isOpen_ball⟩
  let f : U → M := fun z => framedExpMap g p z
  have hlocU : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (U : Set E) := fun z =>
    hloc ⟨z, Metric.ball_subset_ball (by linarith) z.2⟩
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f := isLocalDiffeomorph_restrict_open U hlocU
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have hsub := Set.encard_le_one_iff.1 (hone (f a)).le
      exact Subtype.ext (hsub a b ⟨a.2, rfl⟩ ⟨b.2, hab.symm⟩)
    · have hne : {z : E | z ∈ Metric.ball (0 : E) ρ ∧ framedExpMap g p z = y}.Nonempty := by
        rw [← Set.encard_pos, hone y]
        exact one_pos
      obtain ⟨z, hz, hzy⟩ := hne
      exact ⟨⟨z, hz⟩, hzy⟩
  let e : U ≃ₜ M := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen
    (IsLocalDiffeomorph.isLocalHomeomorph hf).continuous
    (IsLocalDiffeomorph.isLocalHomeomorph hf).isOpenMap
  have : CompactSpace U := e.symm.compactSpace
  have hcpt : IsCompact (Metric.ball (0 : E) ρ) := isCompact_iff_compactSpace.2 this
  obtain ⟨v, hv⟩ := exists_norm_eq E hρ.le
  have hvcl : v ∈ closure (Metric.ball (0 : E) ρ) := by
    rw [closure_ball (0 : E) hρ.ne', Metric.mem_closedBall, dist_zero_right, hv]
  rw [hcpt.isClosed.closure_eq, Metric.mem_ball, dist_zero_right, hv] at hvcl
  exact lt_irrefl ρ hvcl

end Collapse

/-- Every point of the static flat circle lies within distance `1/2` of `0`: the curve
`τ ↦ τ a` with `a ∈ [-1/2, 1/2)` a representative of `y` has unit-speed parametrization scaled
by `|a| ≤ 1/2`. -/
theorem riemannianEDistOf_staticCircle_zero_le (t : ℝ) (y : AddCircle (1 : ℝ)) :
    riemannianEDistOf (staticCircle t) 0 y ≤ ENNReal.ofReal (1 / 2) := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  set a : ℝ := toIcoMod one_pos (-(1 / 2)) y₀ with ha_def
  have ha : a ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := toIcoMod_mem_Ico _ _ _
  have habs : |a| ≤ 1 / 2 := abs_le.2 ⟨ha.1, by linarith [ha.2]⟩
  have hcoe : ((a : ℝ) : AddCircle (1 : ℝ)) = (y₀ : AddCircle (1 : ℝ)) := by
    rw [ha_def, toIcoMod, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul,
      AddCircle.coe_period, smul_zero, sub_zero]
  let γ : ℝ → AddCircle (1 : ℝ) := fun τ => ((τ * a : ℝ) : AddCircle (1 : ℝ))
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = (y₀ : AddCircle (1 : ℝ)) := by simp only [γ, one_mul, hcoe]
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun τ : ℝ => τ * a) :=
    (contDiff_id.mul contDiff_const).contMDiff
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ := AddCircle.contMDiff_coe.comp hlin
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, ℝ) : AddCircle (1 : ℝ) → Type _) :=
    ⟨(staticCircle t).toRiemannianMetric⟩
  have hspeed : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ τ 1‖ₑ ≤ ENNReal.ofReal (1 / 2) := by
    intro τ _
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ τ 1 =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (τ * a) a := by
      have hc := mfderiv_comp τ (AddCircle.contMDiff_coe.mdifferentiableAt (by simp))
        (hlin.mdifferentiableAt (by simp) (x := τ))
      have hl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ * a) τ 1 = a := by
        let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a
        have hL : (fun τ : ℝ => τ * a) = ⇑L := by
          funext x
          simp [L]
        rw [hL, L.mfderiv_eq]
        change ((1 : ℝ →L[ℝ] ℝ) 1) • a = a
        simp
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun s : ℝ => (s : AddCircle (1 : ℝ))) ∘
        fun τ : ℝ => τ * a) τ 1 = _
      rw [hc, ContinuousLinearMap.comp_apply, hl]
    rw [hd]
    calc _ = ENNReal.ofReal (Real.sqrt (AddCircle.flatMetric.inner
          ((τ * a : ℝ) : AddCircle (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (τ * a) a)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (τ * a) a))) :=
          tensor0SBundle_enorm_eq_riemannianBundle_enorm (staticCircle t) _ _
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal
          (((congrArg Real.sqrt (AddCircle.flatMetric_inner_mfderiv_coe (τ * a) a a)).trans
            (Real.sqrt_mul_self_eq_abs a)).le.trans habs)
  have h := Manifold.riemannianEDist_le_of_curve_speed_bound (I := 𝓘(ℝ, ℝ)) zero_le_one
    (hγs.contMDiffOn.of_le (by norm_num)) hspeed
  rw [hγ0, hγ1, sub_zero, ENNReal.ofReal_one, mul_one] at h
  exact h

/-- The hypotheses of the chart cutoff hold for the static flat circle at every scale `r`: the
circle is compact and flat. -/
theorem staticCircle_hypotheses (t : ℝ) (p : AddCircle (1 : ℝ)) {r : ℝ} :
    IsCompact (closure {y | riemannianEDistOf (staticCircle t) p y < ENNReal.ofReal (2 * r)}) ∧
      ∀ y, riemannianEDistOf (staticCircle t) p y < ENNReal.ofReal (2 * r) →
        CheegerGromovCompactness.curvDerivNorm 0 (staticCircle t) y ≤ (r ^ 2)⁻¹ :=
  ⟨isClosed_closure.isCompact, fun y _ => by
    rw [curvDerivNorm_staticCircle]
    positivity⟩

/-- **The static flat circle at `r = 2` is collapsed**: the framed exponential cover at `0` has
at least two lifts of `0` of norm `< 2`. -/
theorem two_le_fiberCount_staticCircle (t : ℝ) :
    2 ≤ fiberCount (staticCircle t) 0 0 2 := by
  have hcpt : IsCompact (closure {y | riemannianEDistOf (staticCircle t) 0 y <
      ENNReal.ofReal 3}) := isClosed_closure.isCompact
  have hRm : ∀ y, riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal 3 →
      CheegerGromovCompactness.curvDerivNorm 0 (staticCircle t) y ≤ ((2 : ℝ) ^ 2)⁻¹ :=
    fun y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity
  have hRπ : (3 : ℝ) < Real.pi / 2 * 2 := by nlinarith [Real.pi_gt_d2]
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le (staticCircle t) 0
    (by norm_num : (0 : ℝ) < 2) hRπ hcpt hRm
  have hdom : ∀ z ∈ Metric.ball (0 : ℝ) 3, normalFrame (staticCircle t) 0 z ∈
      expDomain (staticCircle t) 0 := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact (staticCircle t) 0 hcpt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have h := two_le_fiberCount_of_forall_dist_lt (staticCircle t) 0 (ρ := 7 / 5) (s := 3 / 5)
    (by norm_num) (by norm_num) hdom hloc fun y =>
      (riemannianEDistOf_staticCircle_zero_le t y).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  norm_num at h
  exact h

/-- **The chart cutoff on the collapsed static flat circle** at scale `r = 2`. Degenerate
(R-AIR4 AD-2): every point is within `1/2` of `0`, so the plateau `B(0, 1/2)` is dense and
`w ≡ 1`. See `exists_cutoff_staticCircle_four_fifths` for a non-constant collapsed instance. -/
theorem exists_cutoff_staticCircle (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal (2 / 4) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal (2 / 2)} ∧
      ∀ y, Real.sqrt ((staticCircle t).inner y
          (Geometry.Operator.gradientFun (staticCircle t) w y)
          (Geometry.Operator.gradientFun (staticCircle t) w y)) ≤ C / 2 ∧
        |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (staticCircle t))
          (staticCircle t) w y| ≤ C / 2 ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨C, hC, hcut⟩ := exists_metricCutoff_of_curvature_bound ℝ
  obtain ⟨hcpt, hRm⟩ := staticCircle_hypotheses t (0 : AddCircle (1 : ℝ)) (r := 2)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) (staticCircle t) 0
    (by norm_num) hcpt hRm
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun y => ⟨(hder y).1, (hder y).2.1⟩⟩

/-- **The static flat circle at `r = 4/5` is collapsed**: the framed exponential cover at `0` has
at least two lifts of `0` of norm `< 6/5 = 3r/2`. The cover is a local diffeomorphism on
`B(0, 5/4)`, since `5/4 < (π/2) r`; apply `two_le_fiberCount_of_forall_dist_lt` with
`ρ = 13/20` and `s = 11/20 > 1/2`. -/
theorem two_le_fiberCount_staticCircle_six_fifths (t : ℝ) :
    2 ≤ fiberCount (staticCircle t) 0 0 (6 / 5) := by
  have hcpt : IsCompact (closure {y | riemannianEDistOf (staticCircle t) 0 y <
      ENNReal.ofReal (5 / 4)}) := isClosed_closure.isCompact
  have hRm : ∀ y, riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal (5 / 4) →
      CheegerGromovCompactness.curvDerivNorm 0 (staticCircle t) y ≤ ((4 / 5 : ℝ) ^ 2)⁻¹ :=
    fun y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity
  have hRπ : (5 / 4 : ℝ) < Real.pi / 2 * (4 / 5) := by nlinarith [Real.pi_gt_d2]
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le (staticCircle t) 0
    (by norm_num : (0 : ℝ) < 4 / 5) hRπ hcpt hRm
  have hdom : ∀ z ∈ Metric.ball (0 : ℝ) (5 / 4), normalFrame (staticCircle t) 0 z ∈
      expDomain (staticCircle t) 0 := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact (staticCircle t) 0 hcpt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have h := two_le_fiberCount_of_forall_dist_lt (staticCircle t) 0 (ρ := 13 / 20)
    (s := 11 / 20) (by norm_num) (by norm_num) hdom hloc fun y =>
      (riemannianEDistOf_staticCircle_zero_le t y).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  norm_num at h
  exact h

/-- **The chart cutoff on the collapsed static flat circle at scale `r = 4/5`** (R-AIR4 AD-2):
the collapse `N_0(6/5) ≥ 2` together with a cutoff `w`, `w = 1` on `B(0, 1/5)`,
`tsupport w ⊆ B(0, 2/5)`, `|∇w| ≤ C/r`, `|Δw| ≤ C/r²`. Unlike the scale `r = 2`, the cutoff is
not constant: the antipode `1/2` lies at distance `1/2 > 2/5` from `0`, so `w(1/2) = 0`. (The
lower distance bound behind this is not formalized here.) -/
theorem exists_cutoff_staticCircle_four_fifths (t : ℝ) :
    2 ≤ fiberCount (staticCircle t) 0 0 (6 / 5) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal (1 / 5) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle t) 0 y < ENNReal.ofReal (2 / 5)} ∧
      ∀ y, Real.sqrt ((staticCircle t).inner y
          (Geometry.Operator.gradientFun (staticCircle t) w y)
          (Geometry.Operator.gradientFun (staticCircle t) w y)) ≤ C / (4 / 5) ∧
        |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (staticCircle t))
          (staticCircle t) w y| ≤ C / (4 / 5) ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  refine ⟨two_le_fiberCount_staticCircle_six_fifths t, ?_⟩
  obtain ⟨C, hC, hcut⟩ := exists_metricCutoff_of_curvature_bound ℝ
  obtain ⟨hcpt, hRm⟩ := staticCircle_hypotheses t (0 : AddCircle (1 : ℝ)) (r := 4 / 5)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) (staticCircle t) 0
    (by norm_num) hcpt hRm
  have e1 : (4 / 5 : ℝ) / 4 = 1 / 5 := by norm_num
  have e2 : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
  rw [e1] at h1
  rw [e2] at hsupp
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun y => ⟨(hder y).1, (hder y).2.1⟩⟩

end RicciFlow.Geometry.ChartCutoff.Examples
