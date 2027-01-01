/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.DistanceHeatCutoffLocal
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffContinuous
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatBarrier

/-!
# Local heat cutoffs on a relatively compact ball of a noncompact manifold

The localized form of Bamler I (arXiv:2008.07093v3) Lemma 9.13 (`Lem_subsolution`, actual Ricci
flows, Codex correction C9limited), formalized for closed connected manifolds as
`DifferentialGeometry.PDE.RicciFlow.exists_local_heat_cutoff_with_barrier` and
`exists_local_heat_cutoff_normalized_with_barrier`.

Here the manifold is only σ-compact and Hausdorff: it need not be compact, connected or
complete. Instead, the closure of the terminal ball `B_{g_b}(O, α r)` is compact (gap G1 of the
Lemma 9.19 blueprint). The slab `[a, b]` has any duration `0 < b - a ≤ r²` (finding F1). The
constants are Bamler I's: explicit functions of `(n, α, K)` only, fixed before the geometry.
The metric family is a general family of smooth metrics that is locally smoothly extendible
across the closed slab and solves `∂ₜ g = -2 Ric` on it; DifferentialGeometry Ricci-flow
solutions are covered by `metricPDE_Icc`.

The cutoff is `e^{-C(s-a)/r²} φ((min(d_s(O,·), 4Ar) - Ar)/(Ar))`: the truncation at `4Ar` only
removes infinite distances, since `φ` vanishes beyond `2Ar`.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff ENNReal Manifold

namespace RicciFlow.Geometry.LocalBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Bamler I Lemma 9.13 on a relatively compact ball, any short slab.** A metric family
solving the Ricci flow equation on `[a, b]`, `0 < b - a ≤ r²`, with `|Ric| ≤ K r⁻²` on the
terminal ball `B_{g_b}(O, α r)` whose closure is compact, carries a continuous cutoff with
values in `[0, 1]` which is a joint-barrier and past-tested viscosity heat subsolution on the
closed slab, has compact support in the moving ball of radius `localHeatCutoffOuterRadius α K · r`
(itself inside the terminal `α r`-ball), and is at least `localHeatCutoffCoreRadius n α K` on the
moving core ball of that radius. The cutoff is the explicit `localHeatBarrier` and is locally
Lipschitz on `Ioo a b ×ˢ interior (extChartAt I x).target` in every chart (the hypothesis of the
integration lead's Lipschitz pairing theorem; S-PAIR L3). -/
theorem exists_local_heat_cutoff_with_barrier_of_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {a b r α K : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) (hab : a < b) (hdur : b - a ≤ r ^ 2)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (O : M)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)}))
    (hRic : ∀ s ∈ Icc a b, ∀ y : M, riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r) →
      ∀ v : TangentSpace I y, |ricciTensor (g s) y v v| ≤ K / r ^ 2 * (g s).inner y v v) :
    ∃ u : ℝ → M → ℝ,
      IsBarrierHeatSubsolutionOn g u a b ∧
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn g u a b ∧
      (∀ x : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I x).target)
        (fun z : ℝ × E => u z.1 ((extChartAt I x).symm z.2))) ∧
      ∀ s ∈ Icc a b,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (localHeatCutoffOuterRadius α K * r)} ∧
        {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (localHeatCutoffOuterRadius α K * r)} ⊆
          {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} ∧
        ∀ y, riemannianEDistOf (g s) O y <
          ENNReal.ofReal (localHeatCutoffCoreRadius (Module.finrank ℝ E) α K * r) →
          localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  let A := localHeatCutoffScale α K
  let C := localHeatCutoffDecay (Module.finrank ℝ E) α K
  let d := fun s y => (min (riemannianEDistOf (g s) O y) (ENNReal.ofReal (4 * A * r))).toReal
  let u := localHeatBarrier g O a r A C
  have hA : 0 < A := localHeatCutoffScale_pos hα
  have hAr : 0 < A * r := mul_pos hA hr
  have hrsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hC : 0 ≤ C := localHeatCutoffDecay_nonneg _ _ _
  have hCr : 0 ≤ C / r ^ 2 := div_nonneg hC hrsq.le
  have hKr : 0 ≤ K / r ^ 2 := div_nonneg hK hrsq.le
  have hball (s : ℝ) (hs : s ∈ Icc a b) :
      {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (8 * A * r)} ⊆
        {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} := by
    have hb := ball_subset_of_local_ricci g (K := K / r ^ 2) (t := s) (t₀ := b) (R := α * r)
      O hpde hRic hs ⟨hab.le, le_rfl⟩
    have habs : |s - b| ≤ r ^ 2 := by
      rw [abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1]
    have hKs : K / r ^ 2 * |s - b| ≤ K := by
      calc K / r ^ 2 * |s - b| ≤ K / r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left habs hKr
        _ = K := div_mul_cancel₀ K hrsq.ne'
    have hexp : Real.exp (-K) ≤ Real.exp (-(K / r ^ 2 * |s - b|)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h8 : 8 * A * r = Real.exp (-K) * (α * r) := by
      dsimp only [A, localHeatCutoffScale]
      ring
    intro y hy
    apply hb
    change riemannianEDistOf (g s) O y < _
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by
      rw [h8]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)))
  have hRicSmall : ∀ s ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (g s) O y < ENNReal.ofReal (A * r / 2) →
        ∀ v : TangentSpace I y, ricciTensor (g s) y v v ≤ K / r ^ 2 * (g s).inner y v v := by
    intro s hs y hy v
    have hybig : riemannianEDistOf (g s) O y < ENNReal.ofReal (8 * A * r) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [hAr]))
    exact (le_abs_self _).trans (hRic s hs y (hball s hs hybig) v)
  have hballKc (s : ℝ) (hs : s ∈ Icc a b) :
      {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (8 * A * r)} ⊆
        closure {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} :=
    (hball s hs).trans subset_closure
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a b ×ˢ univ) :=
    continuousOn_min_riemannianEDistOf_of_local_ricci g hKr O hpde
      (fun s hs y hy v => hRic s hs y hy v) hball (by nlinarith [hAr])
  have hsub := truncatedDistance_quarticCutoff_barrier_subsolution g hab hg hpde O
    (half_pos hAr) (show A * r / 2 ≤ A * r by linarith) hAr hKr hRicSmall
    (show A * r + A * r ≤ 4 * A * r by nlinarith [hAr])
    (show 4 * A * r < 8 * A * r by nlinarith [hAr]) hcpt hballKc hd
  dsimp only at hsub
  rw [localHeatCutoff_physicalDecay (Module.finrank ℝ E) hα hr] at hsub
  have hfin (s : ℝ) (y : M) :
      min (riemannianEDistOf (g s) O y) (ENNReal.ofReal (4 * A * r)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) := by
    apply ContinuousOn.mul (by fun_prop)
    exact Real.continuous_quarticCutoff.comp_continuousOn
      ((hd.sub continuousOn_const).div_const (A * r))
  refine ⟨u, hsub.1, hu, ?_, hsub.2, fun x => ?_, ?_⟩
  · intro s hs y
    exact Real.exp_quarticCutoff_mem_Icc hCr hs (d s y)
  · exact locallyLipschitzOn_chart_localHeatBarrier_Ioo g hKr O hpde
      (fun s hs y hy v => hRic s hs y hy v) hball hAr (by nlinarith [hAr]) x
  · intro s hs
    have hds : Continuous (d s) := by
      rw [← continuousOn_univ]
      exact hd.comp (f := fun y : M => (s, y)) (by fun_prop) (fun y _ => ⟨hs, mem_univ y⟩)
    have ht := Real.tsupport_quarticCutoff_subset hds (Real.exp (-(C / r ^ 2) * (s - a)))
      (A * r) hAr (R := 3 * A * r) (by nlinarith [hAr])
    have hsupp : tsupport (u s) ⊆
        {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (3 * A * r)} := by
      intro y hy
      have hdy : d s y < 3 * A * r := ht hy
      have hmin := (ENNReal.lt_ofReal_iff_toReal_lt (hfin s y)).mpr hdy
      rcases min_lt_iff.mp hmin with h | h
      · exact h
      · exact absurd h (not_lt.mpr (ENNReal.ofReal_le_ofReal (by nlinarith [hAr])))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hcpt.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans ?_)
      intro y hy
      exact hballKc s hs (show riemannianEDistOf (g s) O y < _ from
        hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [hAr])))
    · intro y hy
      exact (hsupp hy).trans_le (ENNReal.ofReal_le_ofReal (by
        dsimp only [localHeatCutoffOuterRadius]
        nlinarith [hAr]))
    · intro y hy
      apply hball s hs
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (by
        dsimp only [localHeatCutoffOuterRadius]
        nlinarith [hAr]))
    · intro y hy
      have hc := min_le_left (A / 2) (Real.exp (-C) / 2)
      have hcy : localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤ A / 2 := hc
      have hmin : min (riemannianEDistOf (g s) O y) (ENNReal.ofReal (4 * A * r)) <
          ENNReal.ofReal (localHeatCutoffCoreRadius (Module.finrank ℝ E) α K * r) :=
        (min_le_left _ _).trans_lt hy
      have hdlt := ENNReal.toReal_lt_of_lt_ofReal hmin
      have hdy : d s y ≤ A * r := by
        have hh := mul_le_mul_of_nonneg_right hcy hr.le
        change (min (riemannianEDistOf (g s) O y) (ENNReal.ofReal (4 * A * r))).toReal ≤ A * r
        nlinarith [hAr]
      have hprofile : Real.quarticCutoff ((d s y - A * r) / (A * r)) = 1 :=
        Real.quarticCutoff_eq_one
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdy) hAr.le)
      change localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤
        Real.exp (-(C / r ^ 2) * (s - a)) * Real.quarticCutoff ((d s y - A * r) / (A * r))
      rw [hprofile, mul_one]
      have htime : s - a ≤ r ^ 2 := by linarith [hs.2]
      have htime' := mul_le_mul_of_nonneg_left htime hCr
      rw [div_mul_cancel₀ C hrsq.ne'] at htime'
      have he : Real.exp (-C) ≤ Real.exp (-(C / r ^ 2) * (s - a)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (min_le_right _ _).trans ((by linarith [Real.exp_pos (-C)] :
        Real.exp (-C) / 2 ≤ Real.exp (-C)).trans he)

/-- **Normalized form.** The same localized cutoff with Bamler I's continuous universal
constants `0 < c₁ ≤ c₀ < 1`, built on the smaller terminal `min α 1`-ball; support and Ricci
hypothesis refer to the original `α r`-ball. The chart-Lipschitz clause is carried along. -/
theorem exists_local_heat_cutoff_normalized_with_barrier_of_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {a b r α K : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) (hab : a < b) (hdur : b - a ≤ r ^ 2)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (O : M)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)}))
    (hRic : ∀ s ∈ Icc a b, ∀ y : M, riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r) →
      ∀ v : TangentSpace I y, |ricciTensor (g s) y v v| ≤ K / r ^ 2 * (g s).inner y v v) :
    ∃ u : ℝ → M → ℝ,
      IsBarrierHeatSubsolutionOn g u a b ∧
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn g u a b ∧
      (∀ x : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I x).target)
        (fun z : ℝ × E => u z.1 ((extChartAt I x).symm z.2))) ∧
      ∀ s ∈ Icc a b,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (g s) O y <
            ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ∧
        {y | riemannianEDistOf (g s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ⊆
          {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} ∧
        ∀ y, riemannianEDistOf (g s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K * r) →
          localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  have hβ : 0 < min α 1 := lt_min hα zero_lt_one
  have hsub : {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (min α 1 * r)} ⊆
      {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} :=
    fun _ hy => hy.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left α 1) hr.le))
  obtain ⟨u, hbar, hu, hbounds, hvisc, hLip, hprops⟩ :=
    exists_local_heat_cutoff_with_barrier_of_isCompact
    g hr hβ hK hab hdur hg hpde O
    (hcpt.of_isClosed_subset isClosed_closure (closure_mono hsub))
    (fun s hs y hy v => hRic s hs y (hsub hy) v)
  refine ⟨u, hbar, hu, hbounds, hvisc, hLip, fun s hs => ?_⟩
  obtain ⟨hc, hsupport, hcontain, hplateau⟩ := hprops s hs
  exact ⟨hc, hsupport, hcontain.trans hsub, hplateau⟩

/-- The half-radius outer constant is smaller than the half radius. -/
theorem localHeatCutoffNormalizedOuterRadius_half_lt {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) :
    localHeatCutoffNormalizedOuterRadius (α / 2) K < α / 2 := by
  have he : Real.exp (-K) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hK)
  have hm0 : 0 < min (α / 2) 1 := lt_min (half_pos hα) one_pos
  have hprod : min (α / 2) 1 * Real.exp (-K) ≤ α / 2 :=
    (mul_le_of_le_one_right hm0.le he).trans (min_le_left _ _)
  unfold localHeatCutoffNormalizedOuterRadius localHeatCutoffOuterRadius localHeatCutoffScale
  linarith

/-- **The chart-barrier shape.** With the half-radius constants
`c₀ = localHeatCutoffNormalizedOuterRadius (α / 2) K` and
`c₁ = localHeatCutoffNormalizedCoreRadius n (α / 2) K`, which satisfy
`0 < c₁ ≤ c₀ < 1` and `c₀ < α / 2`, the localized cutoff has its moving support ball inside the
terminal `α r / 2`-ball. The chart-Lipschitz clause is carried along. -/
theorem exists_local_heat_cutoff_half_of_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {a b r α K : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) (hab : a < b) (hdur : b - a ≤ r ^ 2)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (O : M)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)}))
    (hRic : ∀ s ∈ Icc a b, ∀ y : M, riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r) →
      ∀ v : TangentSpace I y, |ricciTensor (g s) y v v| ≤ K / r ^ 2 * (g s).inner y v v) :
    let c₀ := localHeatCutoffNormalizedOuterRadius (α / 2) K
    let c₁ := localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) (α / 2) K
    0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 ∧ c₀ < α / 2 ∧
      ∃ u : ℝ → M → ℝ,
        IsBarrierHeatSubsolutionOn g u a b ∧
        ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
        (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) ∧
        IsViscosityHeatSubsolutionOn g u a b ∧
        (∀ x : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I x).target)
          (fun z : ℝ × E => u z.1 ((extChartAt I x).symm z.2))) ∧
        ∀ s ∈ Icc a b,
          IsCompact (tsupport (u s)) ∧
          tsupport (u s) ⊆ {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (c₀ * r)} ∧
          {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (c₀ * r)} ⊆
            {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α / 2 * r)} ∧
          ∀ y, riemannianEDistOf (g s) O y < ENNReal.ofReal (c₁ * r) → c₁ ≤ u s y := by
  have hα2 : 0 < α / 2 := half_pos hα
  obtain ⟨hc₁, hcle, hc₀⟩ := localHeatCutoffNormalized_radii (Module.finrank ℝ E) hα2 hK
  have hhalf := localHeatCutoffNormalizedOuterRadius_half_lt hα hK
  have hsub : {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α / 2 * r)} ⊆
      {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} :=
    fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (half_le_self hα.le) hr.le))
  refine ⟨hc₁, hcle, hc₀, hhalf, ?_⟩
  exact exists_local_heat_cutoff_normalized_with_barrier_of_isCompact g hr hα2 hK hab hdur hg hpde
    O (hcpt.of_isClosed_subset isClosed_closure (closure_mono hsub))
    (fun s hs y hy v => hRic s hs y (hsub hy) v)

end RicciFlow.Geometry.LocalBarrier
