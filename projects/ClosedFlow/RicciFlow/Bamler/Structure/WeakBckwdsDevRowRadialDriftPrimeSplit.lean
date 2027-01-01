/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialTransportPrime

/-! # Drift′ over a pointwise drift at families converging to one regular point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 q∞ = 0`) and the worldline sentence (l.5831–5833: trajectories of `∂_𝔱`, which lie in
`ℛ`). Bamler II, arXiv:2009.03244v2, Theorem 9.31 (local smooth convergence on `ℛ`).

`weakBckwdsDevRowRadialDrift'_of_driftAtRegular` proves the frozen Drift′
(`WeakBckwdsDevRowRadialDriftStatement'`, `WeakBckwdsDevRowRadialTransportPrime.lean`) over one
child, the pointwise drift at families converging to a single regular point
(`WeakBckwdsDevRowRadialDriftAtRegularStatement'`). The reduction is a compactness argument
along the worldline segment `x([t(x), σ])`:

* if Drift′ fails, there are a subsequence `ν` and slab times `v k` between `s (ν k)` and `σ`
  at which the drift bound fails (`eventually_forall_uIcc_of_subseq`);
* a further subsequence has `v k → c ∈ [t(x), σ]` (Bolzano–Weierstrass);
* `c` is a survival time of `x` (the survival times form an interval), so the family read at
  the constant slab time `c` converges within `C` to the survivor `x(c)` (the proved
  `limitRowBandFamilySurvivor_of_timeNormalize limitRowFamilyTimeNormalize`);
* the child at the regular point `x(c)`, with the times `v k → c`, gives the drift bound
  eventually along that subsequence, a contradiction.

So the worldline enters only through the survival hypothesis of Drift′, at times in
`[t(x), σ]`; the child is a local statement at one regular point.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, the all-band-point b1-i
nor a radial mass statement is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Real analysis: the extraction along `[s m, σ]` -/

/-- **An eventual bound on the segments `[s m, σ]` from bounds along converging times.** Let
`s m → a ≤ σ`. Suppose that for every strictly increasing `ν` with `ν k ≥ M` and all times
`v k` between `s (ν k)` and `σ` that converge to some `c ∈ [a, σ]`, the property `P (ν k) (v k)`
holds frequently. Then eventually in `m`, `P m u` holds for all `u` between `s m` and `σ`. -/
theorem eventually_forall_uIcc_of_subseq {s : ℕ → ℝ} {a σ : ℝ} {M : ℕ} {P : ℕ → ℝ → Prop}
    (hs : Tendsto s atTop (𝓝 a)) (haσ : a ≤ σ)
    (h : ∀ ν : ℕ → ℕ, StrictMono ν → (∀ k, M ≤ ν k) → ∀ v : ℕ → ℝ,
      (∀ k, v k ∈ uIcc (s (ν k)) σ) → ∀ c ∈ Icc a σ, Tendsto v atTop (𝓝 c) →
      ∃ᶠ k in atTop, P (ν k) (v k)) :
    ∀ᶠ m in atTop, ∀ u ∈ uIcc (s m) σ, P m u := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  have hnear : ∀ᶠ m in atTop, s m ∈ Icc (a - 1) (a + 1) :=
    hs.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ν, hν, hνP⟩ := extraction_of_frequently_atTop
    (hne.and_eventually ((eventually_ge_atTop M).and hnear))
  have hbad : ∀ k, ∃ u, u ∈ uIcc (s (ν k)) σ ∧ ¬ P (ν k) u := by
    intro k
    have h1 := (hνP k).1
    push Not at h1
    exact h1
  choose v hv hvP using hbad
  have hvK : ∀ k, v k ∈ Icc (min (a - 1) σ) (max (a + 1) σ) := by
    intro k
    have hk := (hνP k).2.2
    have hvk := hv k
    rw [mem_uIcc] at hvk
    constructor
    · rcases hvk with hvk | hvk
      · exact (min_le_left _ _).trans (hk.1.trans hvk.1)
      · exact (min_le_right _ _).trans hvk.1
    · rcases hvk with hvk | hvk
      · exact hvk.2.trans (le_max_right _ _)
      · exact hvk.2.trans (hk.2.trans (le_max_left _ _))
  obtain ⟨c, -, ψ', hψ', hvc⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hvK
  have hsν : Tendsto (fun k => s (ν (ψ' k))) atTop (𝓝 a) :=
    hs.comp ((hν.comp hψ').tendsto_atTop)
  have hlo : Tendsto (fun k => min (s (ν (ψ' k))) σ) atTop (𝓝 (min a σ)) :=
    hsν.min tendsto_const_nhds
  have hhi : Tendsto (fun k => max (s (ν (ψ' k))) σ) atTop (𝓝 (max a σ)) :=
    hsν.max tendsto_const_nhds
  rw [min_eq_left haσ] at hlo
  rw [max_eq_right haσ] at hhi
  have hc : c ∈ Icc a σ := by
    constructor
    · refine le_of_tendsto_of_tendsto hlo hvc (Eventually.of_forall fun k => ?_)
      exact (hv (ψ' k)).1
    · refine le_of_tendsto_of_tendsto hvc hhi (Eventually.of_forall fun k => ?_)
      exact (hv (ψ' k)).2
  obtain ⟨k, hk⟩ := (h (ν ∘ ψ') (hν.comp hψ') (fun k => (hνP (ψ' k)).2.1) (v ∘ ψ')
    (fun k => hv (ψ' k)) c hc hvc).exists
  exact hvP (ψ' k) hk

/-! ## The child: the pointwise drift at families converging to one regular point -/

variable (E) in
/-- **The pointwise drift at families converging to one regular point** (Bamler III,
`eq_q_infty_idenitities`, l.5753, at the row level; Bamler II Theorem 9.31). In the situation of
b2, for `q₁ > 0`, `G₁` and `η > 0`: for every regular `z` with `t(z) ∈ [-2, 0)`, every family of
row points `p m` read at the constant slab time `t(z)` and converging within `C` to `z`, and all
slab times `v m → t(z)`, eventually in `m`: if `qⱼ(p m, Tⱼ + v m) ≥ q₁` and
`fⱼ(p m, Tⱼ + v m) ≤ G₁`, then `u ↦ qⱼ(p m, Tⱼ + u)` and `u ↦ Σₖ yⱼ,ₖ(p m, Tⱼ + u)²` have
derivatives of size `≤ η` at `v m`.

*Why true (route).* `z ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar` on a window of a tail with its
`Setting`). By Theorem 9.31 the rows converge smoothly on a compact parabolic neighbourhood `K`
of `z` in `ℛ`, with `ψ_m^* ∂_t → ∂_𝔱`; the family is eventually `o(1)`-close to `ψ_m(z)`, and
since `v m → t(z)` the points `(p m, Tⱼ + v m)` lie in `ψ_m(K)`. On `ψ_m(K)` the metric, the
kernel (with a floor), `fⱼ` and `yⱼ` are uniformly smooth (`SliceConvergence.chart_spacetime_data`
gives this on a chart window). With `∂_t fⱼ = -Δfⱼ + |∇fⱼ|² - R + n/(2τ)` and the Perelman
identity, `∂_u qⱼ = -4τR + 4(τ(R + Δfⱼ) - n/2) - 4wⱼ - 2Σ yⱼ Δyⱼ`, where `wⱼ` is the pointwise
Perelman defect, and `∂_u |yⱼ|² = 2Σ yⱼ Δyⱼ`. The `εⱼ`-static, `εⱼ`-selfsimilar and strong
splitting bounds make these defects small in weighted `L¹`/`L²` on the slab; uniform derivative
bounds and the kernel floor on `ψ_m(K)` upgrade this to pointwise smallness. Equivalently, along
a subsequence `qⱼ → q∞`, `yⱼ → y∞` smoothly on `K`, and the derivatives tend to `∂_𝔱 q∞ = 0`
and `2 y∞ · ∂_𝔱 y∞ = 0` (l.5753, `∂_𝔱 y∞ = Δ y∞ = 0`). The band hypotheses are not needed for
this route; they only weaken the statement.

*Refute verdict.* Survives. Static flat rows and static flat cone rows off the axis: both
derivatives vanish. A row bubble of scale `δ → 0` near `p m` is excluded because the points
converge into a compact part of `ℛ`, where the convergence is smooth. No worldline, survival or
forward statement enters: only the point `z` and times converging to `t(z)`. -/
def WeakBckwdsDevRowRadialDriftAtRegularStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ q₁ G₁ η : ℝ, 0 < q₁ → 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ᶠ m in atTop,
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (p m) →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m) ≤ G₁ →
      ∃ d e : ℝ,
        HasDerivAt (fun w => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
          (y (L.subsequence (ξ (φ (κ m)))))
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + w) (p m)) d (v m) ∧
        HasDerivAt (fun w => ∑ k, y (L.subsequence (ξ (φ (κ m)))) k
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + w) (p m) ^ 2) e (v m) ∧
        |d| ≤ η ∧ |e| ≤ η

/-! ## The assembly -/

/-- **Drift′ over the pointwise drift at one regular point.** By
`eventually_forall_uIcc_of_subseq` (with `s m → t(x) ≤ σ`) it suffices to treat a subsequence
`ν` with `ν k ≥ M` and times `v k` between `s (ν k)` and `σ` converging to `c ∈ [t(x), σ]`. Then
`c` is a survival time of `x` (`ordConnected_survivalTimes`), and the family read at `c`
converges within `C` to `x(c)` (`limitRowBandFamilySurvivor_of_timeNormalize`, with
`shiftStart < -3 ≤ t(x)` along the tail `M`). The child at the regular point `x(c)`, of time `c`,
gives the drift bound eventually, hence frequently. -/
theorem weakBckwdsDevRowRadialDrift'_of_driftAtRegular
    (hat : WeakBckwdsDevRowRadialDriftAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowRadialDriftStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ t₂
    η hq₁ ht₂ hη x hxt κ s p hκ hconv σ hσ hσs
  refine eventually_forall_uIcc_of_subseq (M := M) hconv.tendsto_time hσ.1 ?_
  intro ν hν hνM v hv c hc hvc
  have hcs : c ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x :=
    ((R.flow.regularPartSpacetime hI hIn hcompat).ordConnected_survivalTimes x).out
      ((R.flow.regularPartSpacetime hI hIn hcompat).time_mem_survivalTimes x) hσs
      ⟨by rw [regularPartSpacetime_time]; exact hc.1, hc.2⟩
  have hss : ∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ ((κ ∘ ν) k))).shiftStart ≤
      ((x : R.flow.SpaceTime).time : ℝ) := by
    intro k
    have hk : M ≤ κ (ν k) := (hνM k).trans (hκ.id_le _)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
    have h3 := hlt k'
    simp only [Function.comp_apply]
    rw [hk']
    linarith [hxt.1]
  have hconvc := limitRowBandFamilySurvivor_of_timeNormalize limitRowFamilyTimeNormalize Y _
    ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hlim hI hIn hcompat x (κ ∘ ν) (hκ.comp hν) (s ∘ ν) (fun k => p (ν k))
    (hconv.comp hν) c hc.1 (by linarith [hc.2, hσ.2]) hcs hss
  obtain ⟨z, hzS⟩ : ∃ z, (R.flow.regularPartSpacetime hI hIn hcompat).SurvivesTo x c z :=
    ⟨_, (R.flow.regularPartSpacetime hI hIn hcompat).survivesTo_survivalPoint hcs⟩
  rw [hzS.survivalPoint_eq] at hconvc
  have hzt : ((z : R.flow.SpaceTime).time : ℝ) = c := hzS.time_eq
  subst hzt
  have hzI : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 :=
    ⟨by linarith [hc.1, hxt.1], by linarith [hc.2, hσ.2]⟩
  exact (hat n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ η
    hq₁ hη z hzI (κ ∘ ν) (fun k => p (ν k)) (hκ.comp hν) hconvc v hvc).frequently

/-- **The consumer 3b′-S′ over the kernel identity, b1-i′, the family transfer and the pointwise
drift at one regular point** (`weakBckwdsDevCaptureStaticPersistence'_of_primed` with Drift′ from
`weakBckwdsDevRowRadialDrift'_of_driftAtRegular`). -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_driftAtRegular
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (htr : Thm1560SlabRadiusFamilyFloorStatement.{u} E)
    (hat : WeakBckwdsDevRowRadialDriftAtRegularStatement'.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E :=
  weakBckwdsDevCaptureStaticPersistence'_of_primed hK hrow htr
    (weakBckwdsDevRowRadialDrift'_of_driftAtRegular hat)

end RicciFlow.Bamler.Structure
