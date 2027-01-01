/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Strong

/-! # Spatial positivity using compact coordinate barriers

The local barrier argument follows the pinned strong maximum principle, using
compact sublevels rather than compactness of the ambient manifold.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `exists_positive_terminal_cylinder` from private
`exists_positive_terminal_cylinder` in `Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean`;
private `positivity_of_compact_sublevel` from private
`time_dependent_metric_with_drift_strong_maximum_principle_of_barrier` in
`Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean`;
`terminal_positive_everywhere_of_positive_at` from
`scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial` in
`Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean`. Changes: the first lemma is copied; in the
others the compactness of the manifold is removed and a compact sublevel set of the barrier is used
instead, and the radius function is renamed.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open SmoothBumpFunction
open scoped Manifold ContDiff Topology Pointwise
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem exists_positive_terminal_cylinder
    {T : Real} (hT : 0 ≤ T) (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    {c : M} (hc : 0 < u T c) :
    ∃ delta eta : Real, 0 < delta ∧ 0 < eta ∧ ∃ V ∈ nhds c,
      ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x ∈ V, eta ≤ u t x := by
  let eta : Real := u T c / 2
  have heta : 0 < eta := by
    dsimp [eta]
    linarith
  have hp : (T, c) ∈ spacetimeSlab (M := M) T :=
    ⟨⟨hT, le_rfl⟩, Set.mem_univ c⟩
  have htarget : Set.Ioi eta ∈ nhds (u T c) := by
    exact Ioi_mem_nhds (by dsimp [eta]; linarith)
  have hpre : (fun p : Real × M => u p.1 p.2) ⁻¹' Set.Ioi eta ∈
      nhdsWithin (T, c) (spacetimeSlab (M := M) T) :=
    (hu_cont (T, c) hp).preimage_mem_nhdsWithin htarget
  change (fun p : Real × M => u p.1 p.2) ⁻¹' Set.Ioi eta ∈
      nhdsWithin (T, c) (Set.Icc 0 T ×ˢ Set.univ) at hpre
  rcases mem_nhdsWithin_prod_iff.mp hpre with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨delta, hdelta, hball⟩
  have hV' : V ∈ nhds c := by simpa using hV
  refine ⟨delta, eta, hdelta, heta, V, hV', ?_⟩
  intro t ht htclose x hx
  have htball : t ∈ Metric.ball T delta := by
    change dist t T < delta
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  have htU : t ∈ U := hball ⟨htball, ht⟩
  have htx : (t, x) ∈ U ×ˢ V := ⟨htU, hx⟩
  have hpos := hUV htx
  exact le_of_lt hpos

private theorem positivity_of_compact_sublevel
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hgrad_cont : ContinuousOn (fun p : Real × M =>
      (G.metric p.1).inner p.2
        (gradientFun (I := I) (G.metric p.1) rho p.2)
        (gradientFun (I := I) (G.metric p.1) rho p.2))
      (spacetimeSlab (M := M) T))
    (hheat_cont : ContinuousOn (fun p : Real × M =>
      heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      (spacetimeSlab (M := M) T))
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let S : Set (Real × M) := Set.Icc 0 T ×ˢ K
  let q : Real × M → Real := fun p => (G.metric p.1).inner p.2
    (gradientFun (I := I) (G.metric p.1) rho p.2)
    (gradientFun (I := I) (G.metric p.1) rho p.2)
  let ell : Real × M → Real := fun p =>
    |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2|
  have hKcompact : IsCompact K := by
    exact hcompact.of_isClosed_subset
      ((isClosed_le continuous_const hrho.continuous).inter
        (isClosed_le hrho.continuous continuous_const)) (fun _ hx => hx.2)
  have hScompact : IsCompact S := isCompact_Icc.prod hKcompact
  have hq_cont : ContinuousOn q S := by
    exact hgrad_cont.mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  have hell_cont : ContinuousOn ell S := by
    exact (hheat_cont.abs).mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  obtain ⟨m, B, hm, hB, hgrad_lower, hheat_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ p ∈ S, m ≤ q p) ∧
        (∀ p ∈ S,
          heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2 ≤ B) := by
    by_cases hKne : K.Nonempty
    · have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        exact ⟨(0, x), ⟨⟨le_rfl, hT.le⟩, hx⟩⟩
      obtain ⟨pm, hpm, hpmin⟩ := hScompact.exists_isMinOn hSne hq_cont
      obtain ⟨pB, hpB, hpBmax⟩ := hScompact.exists_isMaxOn hSne hell_cont
      have hqm : 0 < q pm := by
        exact (G.metric pm.1).pos pm.2 _
          (hgrad_ne pm.1 hpm.1 pm.2 hpm.2.1 hpm.2.2)
      refine ⟨q pm, ell pB, hqm, by positivity, hpmin, ?_⟩
      intro p hp
      have habs := hpBmax hp
      have hself := le_abs_self
        (heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      change |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2| ≤
        ell pB at habs
      exact hself.trans habs
    · refine ⟨1, 0, by positivity, le_rfl, ?_, ?_⟩
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2), div_pos hR hT_sq]
  have hinit : R ≤ kappa * T ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hT_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have htime : R ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hdelta_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * T + B := by positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have := div_nonneg hnum hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp [alpha]
    linarith
  apply scalar_strong_maximum_principle_of_compact_sublevel_barrier (I := I)
    G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super hrho
    hrho_nonneg hR hdelta heta hlocal hcompact (m := m) (B := B)
    (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hxr hxR
    exact hgrad_lower (t, x) ⟨ht, hxr, hxR⟩
  · intro t ht htpos x hxr hxR
    exact hheat_upper (t, x) ⟨ht, hxr, hxR⟩
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

/-- On a connected, possibly noncompact manifold, one positive terminal value
forces positivity on the whole terminal slice. Only local compact barriers
are used; no global bounds on the solution or completeness are required. -/
theorem terminal_positive_everywhere_of_positive_at
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  let P : Set M := {x | 0 < u T x}
  have hTs : T ∈ Set.Icc (0 : Real) T := ⟨hT.le, le_rfl⟩
  have huT_cont : Continuous (u T) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hu_mdiff T hTs hT x).continuousAt
  have hPopen : IsOpen P := isOpen_lt continuous_const huT_cont
  have hPclosed : IsClosed P := by
    rw [← closure_subset_iff_isClosed]
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    let b : SmoothBumpFunction I a := Classical.choice inferInstance
    let Cchart : Real :=
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
    have hCchart : 0 < Cchart := by
      dsimp [Cchart]
      linarith [norm_nonneg
        (toEuclidean (E := E)).symm.toContinuousLinearMap]
    let S : Set E :=
      Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
        {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ <
          b.rIn / (4 * Cchart)}
    have hSopen : IsOpen S := by
      exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
    have haS : extChartAt I a a ∈ S := by
      constructor
      · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
        rw [dist_self]
        exact half_pos b.rIn_pos
      · change ‖(toEuclidean (E := E))
          (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (4 * Cchart)
        rw [sub_self, map_zero, norm_zero]
        exact div_pos b.rIn_pos (mul_pos (by norm_num) hCchart)
    let U : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
    have hUopen : IsOpen U := isOpen_extChartAt_preimage a hSopen
    have haU : a ∈ U := ⟨mem_chart_source H a, haS⟩
    obtain ⟨c, hcU, hcP⟩ := (mem_closure_iff.mp ha) U hUopen haU
    have hcsource : c ∈ (chartAt H a).source := hcU.1
    have hc_dist_half :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hcU.2.1
    have hc_dist :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn := by
      linarith [b.rIn_pos]
    have hc_eucl_small :
        ‖(toEuclidean (E := E))
          (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (4 * Cchart) := hcU.2.2
    let s : Real :=
      (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * Cchart)
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (sub_pos.mpr hc_dist) (mul_pos (by norm_num) hCchart)
    have hsmall_lt_s : b.rIn / (4 * Cchart) < s := by
      have hden : 0 < 4 * Cchart := mul_pos (by norm_num) hCchart
      calc
        b.rIn / (4 * Cchart) <
            (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) /
              (4 * Cchart) := by
          apply (div_lt_div_iff₀ hden hden).mpr
          nlinarith [hc_dist_half]
        _ = s := by
          dsimp [s]
          field_simp
          ring
    have hc_eucl : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < s :=
      hc_eucl_small.trans hsmall_lt_s
    let Q : Real := s ^ 2
    have hQ : 0 < Q := sq_pos_of_pos hs
    have hqaQ : chartRadiusSq (I := I) a c a < Q := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr
      change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a c)‖ < s
      simpa only [map_sub, norm_sub_rev] using hc_eucl
    obtain ⟨delta, eta, hdelta, heta, V, hV, hlocal⟩ :=
      exists_positive_terminal_cylinder (M := M) hT.le u hu_cont hcP
    obtain ⟨r, hr, hrV⟩ := exists_cutoffChartRadiusSq_sublevel_subset (I := I)
      b hcsource hQ hV
    let rho : M → Real := cutoffChartRadiusSq (I := I) b c Q
    have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
      cutoffChartRadiusSq_contMDiff (I := I) b Q
    have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
      cutoffChartRadiusSq_nonneg (I := I) b hQ.le
    have hbc : b c = 1 := b.one_of_dist_le hcsource hc_dist.le
    have hrhoc : rho c = 0 := by
      simp [rho, cutoffChartRadiusSq, chartRadiusSq, hbc]
    have hrhoa : rho a = chartRadiusSq (I := I) a c a := by
      simp [rho, cutoffChartRadiusSq]
    let R : Real := (rho a + Q) / 2
    have hrhoaR : rho a < R := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hRQ : R < Q := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hR : 0 < R := lt_of_le_of_lt (hrho_nonneg a) hrhoaR
    have hcompact : IsCompact {x : M | rho x ≤ R} :=
      isCompact_sublevel_cutoffChartRadiusSq b hRQ
    have hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x : M, r ≤ rho x → rho x ≤ R →
        gradientFun (I := I) (G.metric t) rho x ≠ 0 := by
      intro t _ x hxr hxR
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hxR.trans_lt hmidR
      have hrad := pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt (I := I) b hmidQ hltmid
      have hbx : b x ≠ 0 := ne_of_gt hrad.1
      have hxsource : x ∈ (chartAt H a).source := by
        apply b.support_subset_source
        simpa [Function.mem_support] using hbx
      have hxcore :
          dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply dist_lt_rIn_of_chartRadiusSq_lt (I := I) b hc_dist
        simpa [Q, s, Cchart] using hrad.2
      have hxc : x ≠ c := by
        intro heq
        subst x
        rw [hrhoc] at hxr
        linarith
      exact cutoffChartRadiusSq_gradient_ne_zero (I := I) (G.metric t) b hcsource
        hxsource hxcore hxc Q
    have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
        rho x < r → eta ≤ u t x := by
      intro t ht htnear x hxr
      exact hlocal t ht htnear x (hrV hxr)
    have hpos :=
      positivity_of_compact_sublevel (I := I)
      G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super hrho
      hrho_nonneg hR hdelta heta hlocal' hcompact hgrad
      (hgrad_cont rho hrho) (hheat_cont rho hrho) hrhoaR
    exact (haP hpos).elim
  have hPuniv : P = Set.univ :=
    IsClopen.eq_univ ⟨hPclosed, hPopen⟩ ⟨c, hc⟩
  have hyP : y ∈ P := by rw [hPuniv]; exact Set.mem_univ y
  exact hyP


end RicciFlow.Analysis.Parabolic
