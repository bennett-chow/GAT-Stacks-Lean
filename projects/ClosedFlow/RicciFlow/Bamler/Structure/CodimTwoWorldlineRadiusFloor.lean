/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularWorldlineCompleteProof
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed

/-! # The worldline children of the codimension-two limit, over a radius floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
lines 5826–5828: "by Lemma `Lem_tdrrm` every trajectory `γ` of `∂_𝔱` with `𝔱(γ(t)) = t` is
defined on an interval of the form `(-∞, t*)` ... with `lim_{t ↗ t*} f_∞(t) = ∞` if `t* < 0`".

The two frozen children of `CodimTwoRegularWorldlineCompleteProof.lean`,
`CodimTwoWorldlineBackwardStatementGen` and `CodimTwoWorldlineForwardDeathStatementGen`, are
proved here over:

* `CodimTwoWorldlineEndpointRadiusFloorStatementGen E n` (**new child, a source gap**): at a
  finite endpoint `T < 0` of the survival interval of a regular point, `liminf r̃ > 0` along
  the worldline;
* `Thm1560SlabRadiusDeathStatement E` (**new child**, `Lem_tdrrm` (g), the death clause for
  the slab radius on `ℛ` of the limit): a worldline dying at `T` within `r̃²` of a point of
  radius `≥ r` makes every later kernel vanish along it;
* the proved `thm1560SlabRadiusFiniteUnscathed` (`Lem_tdrrm` (g), unscathed neighbourhoods)
  and the proved selection `thm1560_exists_slabWindowRadius` (`Lem_tdrrm` (a)).

The argument is generic: a worldline in `ℛ` with `r̃ ≥ r` near a finite endpoint `T` passes
`T` backward (the backward unscathed window of height `r²/4` at a point within `r²/4` of `T`);
forward, the unscathed branch passes `T` as well, so the death clause applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (a radius floor at finite endpoints of worldlines; Bamler III, l.5826–5828).** In
the situation of `CodimTwoRegularWorldlineCompleteStatementGen`, let `r̃` be a selected radius
of `Lem_tdrrm` (a) (`Thm1560IsSlabWindowRadius`, along `φ ∘ ψ`). Let `x ∈ ℛ` with `𝔱(x) < 0`
and let `T < 0`, `T ≠ 𝔱(x)`, be a finite endpoint of the maximal interval `I'_x` on which the
trajectory of `∂_𝔱` through `x` stays in `ℛ`: `x` survives until every time between `T` and
`𝔱(x)` other than `T`, but not until `T`. Then `liminf_{t → T} r̃(x(t)) > 0`: there is `r > 0`
with `r ≤ r̃(x(t))` for every survival time `t` of `x` near `T`.

SOURCE GAP: Bamler III l.5826–5828 cites only Lem_tdrrm; the q∞ = 0 case is not covered by
the Claim eq_tdrrm_q_bound. The equivalent alternative 'q∞ > 0 on ℛ_{<0}' is obtained in the
paper only at l.5925–5940, downstream of this step, so it cannot be cited here.

Why believed true. Where `q∞(x) > 0`, the Claim `eq_tdrrm_q_bound` (l.5803–5836) gives
`r̃ ≥ c √q∞` and `∂_𝔱 q∞ = 0` (`eq_q_infty_idenitities`) keeps `q∞` constant along the
trajectory, which is the floor. In general: on `ℛ` the limit is Ricci flat and the kernel is
translation invariant, so the geometry around `x(t)` is locally static; a trajectory running
into a singular point at a finite time (the test case: towards the vertex of a cone limit)
would have to move towards it in a static chart, which a `∂_𝔱`-trajectory does not. The
implicit input is that the endpoint limit of `x(t)` is regular (ε-regularity there, or the
codimension-four size of the singular set), so that `r̃` (continuous, `Lem_tdrrm`) is bounded
below near it. -/
def CodimTwoWorldlineEndpointRadiusFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C)
      (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (fun i => (X i).toLimitRow) φ R C ψ Rad →
      ∀ (x : R.flow.regularPart) (T : ℝ),
      ((x : R.flow.SpaceTime).time : ℝ) < 0 → T < 0 → T ≠ ((x : R.flow.SpaceTime).time : ℝ) →
      uIcc T ((x : R.flow.SpaceTime).time : ℝ) \ {T} ⊆
        (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      T ∉ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 T,
        t ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
        ENNReal.ofReal r ≤ Rad ((R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalPoint
            x t).val

variable (E) in
/-- **Child (the death clause of `Lem_tdrrm` (g) for the slab radius on `ℛ`; Bamler III,
l.4752–4760).** In the setting of Theorem 15.60, let `r̃` be a selected radius
(`Thm1560IsSlabWindowRadius`), `x ∈ ℛ`, `0 < r ≤ r̃(x)`, and let `x` survive on `[𝔱(x), T)` but
not until `T`, with `𝔱(x) < T < 0` and `T - 𝔱(x) < r²`. Then `K(x''; x(t)) → 0` as `t ↗ T`
for every `x''` with `T < 𝔱(x'') < 0`.

Why true. `Lem_tdrrm` (g) (proved for the window rows as `lem1516g`) at `x` gives `T* > 0` with
`x` surviving on `(𝔱(x) - r̃², 𝔱(x) + T*)`, so `𝔱(x) + T* ≤ T`; if `T* < T - 𝔱(x) < r̃²` the
death clause makes `x` die at `𝔱(x) + T* < T`, against the survival on `[𝔱(x), T)`. Hence
`T* = T - 𝔱(x) < r̃²`, and the kernel clause of (g) on `B(x, r')`, `r' < r̃(x)`, read on a window
`(a, 0)`, `a < 𝔱(x) - r̃(x)² - 1`, and transported to `ℛ` (as in
`thm1560_supTendstoZero_restrict`) gives the vanishing along the worldline of the centre. -/
def Thm1560SlabRadiusDeathStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (x : R.flow.regularPart) (r T : ℝ), 0 < r → ENNReal.ofReal r ≤ Rad x.val →
        ((x : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
        T - ((x : R.flow.SpaceTime).time : ℝ) < r ^ 2 →
        Ico ((x : R.flow.SpaceTime).time : ℝ) T ⊆
          (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes x →
        T ∉ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes x →
        ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
          (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero {x} T
            (fun z => R.flow.regularPartHeatKernel x'' z)

/-! ## Elementary lemmas -/

/-- **The last exit time backward.** If `S ∋ t`, `t < 0`, is a neighbourhood of each of its
negative points, and no `T < t` is a last exit time (`(T, t] ⊆ S`, `T ∉ S`), then `S`
contains `(-∞, t]`. -/
theorem mem_of_no_last_exit {S : Set ℝ} {t s : ℝ} (ht : t ∈ S)
    (hopen : ∀ σ ∈ S, σ < 0 → S ∈ 𝓝 σ) (hst : s ≤ t) (ht0 : t < 0)
    (hexit : ∀ T, T < t → Ioc T t ⊆ S → T ∉ S → False) : s ∈ S := by
  by_contra hsS
  set A : Set ℝ := {σ | σ ∈ Icc s t ∧ σ ∉ S}
  have hsA : s ∈ A := ⟨⟨le_rfl, hst⟩, hsS⟩
  have hne : A.Nonempty := ⟨s, hsA⟩
  have hbdd : BddAbove A := ⟨t, fun σ h => h.1.2⟩
  set T : ℝ := sSup A
  have hsT : s ≤ T := le_csSup hbdd hsA
  have hTt : T ≤ t := csSup_le hne fun σ h => h.1.2
  have hIoc : Ioc T t ⊆ S := by
    intro σ hσ
    by_contra hσS
    have : σ ≤ T := le_csSup hbdd ⟨⟨by linarith [hσ.1], hσ.2⟩, hσS⟩
    linarith [hσ.1]
  have hTS : T ∉ S := by
    intro hTS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hopen T hTS (by linarith))
    obtain ⟨a, haA, haT⟩ := exists_lt_of_lt_csSup hne (show T - ε < T by linarith)
    have haT' : a ≤ T := le_csSup hbdd haA
    apply haA.2
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨haT, by linarith⟩
  have hTt' : T < t := lt_of_le_of_ne hTt fun h => hTS (h ▸ ht)
  exact hexit T hTt' hIoc hTS

/-- **The worldline through `x(σ)` is the worldline through `x`**: if `x` survives until `σ`,
every survival time of `x` is one of `x(σ)`, with the same point. -/
theorem survivesTo_survivalPoint_of_survivesTo {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} {x w : 𝓜} {σ t : ℝ}
    (hσ : σ ∈ 𝓢.survivalTimes x) (h : 𝓢.SurvivesTo x t w) :
    𝓢.SurvivesTo (𝓢.survivalPoint x σ) t w := by
  have h₁ := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint hσ
  have hw : 𝓢.time (𝓢.survivalPoint x σ) = σ := h₁.time_eq
  have hx : 𝓢.SurvivesTo (𝓢.survivalPoint x σ) (𝓢.time x) x := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := h₁
    exact ⟨γ, by rw [hw, uIcc_comm]; exact hγ, by rw [hw]; exact hγw, hγx⟩
  exact thm1560_survivesTo_trans hx h

/-! ## The two worldline children -/

/-- **The backward child over the radius floor**: at a last exit time `T < 𝔱(x)`, a point
`x(σ)`, `σ ∈ (T, T + r²/4)`, of radius `≥ r` has an unscathed backward window of height `r²/4`
(`thm1560SlabRadiusFiniteUnscathed` at radius `r/2`), so `x(σ)`, hence `x`, survives until
`T`. -/
theorem codimTwoWorldlineBackward_of_radiusFloor {n : ℕ}
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoWorldlineBackwardStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC x hx0 s hs
  set 𝓢 := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hZ
  have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h0 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h0
  refine mem_of_no_last_exit ht
    (fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ
      (by rw [hRC.2.1]; exact Iic_mem_nhds hσ0)) hs hx0 ?_
  intro T hTx hIoc hTS
  have hT0 : T < 0 := by linarith
  have hsub : uIcc T ((x : R.flow.SpaceTime).time : ℝ) \ {T} ⊆ 𝓢.survivalTimes x := by
    rintro σ ⟨hσ, hσT⟩
    rw [uIcc_of_le hTx.le] at hσ
    exact hIoc ⟨lt_of_le_of_ne hσ.1 (Ne.symm hσT), hσ.2⟩
  obtain ⟨r, hr, hev⟩ := hfloor hE Y X y δ htol hδ hsplit hst hss φ R C hRC ψ Rad hRad x T
    hx0 hT0 hTx.ne hsub hTS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  set η : ℝ := min (min ε ((r / 2) ^ 2)) (((x : R.flow.SpaceTime).time : ℝ) - T) / 2
    with hηdef
  have hη0 : 0 < η := by
    have : 0 < min (min ε ((r / 2) ^ 2)) (((x : R.flow.SpaceTime).time : ℝ) - T) :=
      lt_min (lt_min hε (by positivity)) (by linarith)
    positivity
  have hη1 : η < ε := by
    have := min_le_left (min ε ((r / 2) ^ 2)) (((x : R.flow.SpaceTime).time : ℝ) - T)
    have := min_le_left ε ((r / 2) ^ 2)
    linarith
  have hη2 : η < (r / 2) ^ 2 := by
    have := min_le_left (min ε ((r / 2) ^ 2)) (((x : R.flow.SpaceTime).time : ℝ) - T)
    have := min_le_right ε ((r / 2) ^ 2)
    linarith
  have hη3 : η < ((x : R.flow.SpaceTime).time : ℝ) - T := by
    have := min_le_right (min ε ((r / 2) ^ 2)) (((x : R.flow.SpaceTime).time : ℝ) - T)
    linarith
  set σ : ℝ := T + η with hσdef
  have hσS : σ ∈ 𝓢.survivalTimes x := hIoc ⟨by linarith, by linarith⟩
  have hσR : ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x σ).val := by
    refine hball ?_ hσS
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  set z := 𝓢.survivalPoint x σ
  have hzt : 𝓢.time z = σ := 𝓢.time_survivalPoint hσS
  have hr2 : 0 < r / 2 := by positivity
  have hlt : ENNReal.ofReal (r / 2) < Rad z.val :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)) hσR
  obtain ⟨T', hT'0, -, hU, -⟩ := thm1560SlabRadiusFiniteUnscathed (E := E) Y
    (fun i => (X i).toLimitRow) htol φ R C hZ (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC) ψ Rad hRad z
    (lt_of_eq_of_lt hzt (by linarith)) (r / 2) hr2 hlt
  have hTz : T ∈ 𝓢.survivalTimes z := by
    refine hU.2 z (𝓢.mem_sliceBall_self hr2) ⟨⟨?_, ?_⟩, ?_⟩
    · change 𝓢.time z - (r / 2) ^ 2 < T
      rw [hzt]
      linarith
    · change T < 𝓢.time z + T'
      rw [hzt]
      linarith
    · rw [hRC.2.1]
      exact hT0.le
  exact hTS (thm1560_survivalTimes_subset hσS hTz)

/-- **The forward-death child over the radius floor and the death clause**: at a first exit
time `T ∈ (𝔱(x), 0)` the floor gives `r̃(x(σ)) ≥ r` for `σ ∈ (T - r²/2, T)`; `x(σ)` survives
on `[σ, T)` but not until `T`, with `T - σ < r²`, so `Thm1560SlabRadiusDeathStatement` at
`x(σ)` makes the kernels vanish along the worldline of `x(σ)`, which is that of `x`. -/
theorem codimTwoWorldlineForwardDeath_of_radiusFloor {n : ℕ}
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n)
    (hdeath : Thm1560SlabRadiusDeathStatement.{u} E) :
    CodimTwoWorldlineForwardDeathStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC x T hxT hT0 hIco hTS x'' hx''1 hx''2
  set 𝓢 := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hZ
  have hsub : uIcc T ((x : R.flow.SpaceTime).time : ℝ) \ {T} ⊆ 𝓢.survivalTimes x := by
    rintro σ ⟨hσ, hσT⟩
    rw [uIcc_of_ge hxT.le] at hσ
    exact hIco ⟨hσ.1, lt_of_le_of_ne hσ.2 hσT⟩
  obtain ⟨r, hr, hev⟩ := hfloor hE Y X y δ htol hδ hsplit hst hss φ R C hRC ψ Rad hRad x T
    (by linarith) hT0 hxT.ne' hsub hTS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  set η : ℝ := min (min ε (r ^ 2)) (T - ((x : R.flow.SpaceTime).time : ℝ)) / 2
    with hηdef
  have hη0 : 0 < η := by
    have : 0 < min (min ε (r ^ 2)) (T - ((x : R.flow.SpaceTime).time : ℝ)) :=
      lt_min (lt_min hε (by positivity)) (by linarith)
    positivity
  have hη1 : η < ε := by
    have := min_le_left (min ε (r ^ 2)) (T - ((x : R.flow.SpaceTime).time : ℝ))
    have := min_le_left ε (r ^ 2)
    linarith
  have hη2 : η < r ^ 2 := by
    have := min_le_left (min ε (r ^ 2)) (T - ((x : R.flow.SpaceTime).time : ℝ))
    have := min_le_right ε (r ^ 2)
    linarith
  have hη3 : η < T - ((x : R.flow.SpaceTime).time : ℝ) := by
    have := min_le_right (min ε (r ^ 2)) (T - ((x : R.flow.SpaceTime).time : ℝ))
    linarith
  set σ : ℝ := T - η with hσdef
  have hσS : σ ∈ 𝓢.survivalTimes x := hIco ⟨by linarith, by linarith⟩
  have hσR : ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x σ).val := by
    refine hball ?_ hσS
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  set z := 𝓢.survivalPoint x σ
  have hzt : ((z : R.flow.SpaceTime).time : ℝ) = σ := by
    have h := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h
  have hIcoz : Ico ((z : R.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
    intro t ht
    obtain ⟨w, hw⟩ := hIco ⟨by linarith [ht.1], ht.2⟩
    exact (survivesTo_survivalPoint_of_survivesTo hσS hw).mem_survivalTimes
  have hTSz : T ∉ 𝓢.survivalTimes z := fun h => hTS (thm1560_survivalTimes_subset hσS h)
  have hD := hdeath Y (fun i => (X i).toLimitRow) htol φ R C hZ
    (isBadRowSlabLimit_ordConnected hRC) (isBadRowSlabLimit_nontrivial hRC)
    (isBadRowSlabLimit_compat hRC) ψ Rad hRad z r T hr hσR (by rw [hzt]; linarith) hT0
    (by rw [hzt]; linarith) hIcoz hTSz x'' hx''1 hx''2
  intro ε' hε'
  obtain ⟨δ', hδ', hh⟩ := hD ε' hε'
  refine ⟨δ', hδ', fun t htT w hw v hv => ?_⟩
  rw [mem_singleton_iff] at hw
  subst hw
  exact hh t htT z (mem_singleton z) v (survivesTo_survivalPoint_of_survivesTo hσS hv)

end RicciFlow.Bamler.Structure
