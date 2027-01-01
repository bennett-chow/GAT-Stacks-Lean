/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWorldlineRadiusFloor
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularSliceNonemptyDenseConeData

/-! # A forward-only replacement for the worldline endpoint radius floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
lines 5826–5829, and `Lem_tdrrm` (g), lines 4752–4760. Correction note:
the project notes
`the project notes`.

The source gap `CodimTwoWorldlineEndpointRadiusFloorStatementGen` (a floor `liminf r̃ > 0` at
both backward and forward finite endpoints of a worldline in `ℛ`) is used by the cone data
consumer `CodimTwoRegularSliceConeDataAtAgeStatementGen` only through the nonemptiness
`ℛ_{-a} ≠ ∅`, `a ∈ (1, 2)`. A regular point at a time in `(-2, -a)` exists
(`thm1560RegularTimesDense`), so only **forward** survival to `-a` is needed, and forward
survival needs only the input of the death clause of `Lem_tdrrm` (g) at one point of the
worldline.

* `CodimTwoWorldlineForwardReachStatementGen E n` (**new child**, strictly weaker than the
  floor, `codimTwoWorldlineForwardReach_of_radiusFloor`): at a first exit time `T < 0` of the
  worldline of `x`, some selected radius `r̃` and some `σ ∈ [𝔱(x), T)` satisfy
  `T - σ < r̃(x(σ))²`; that is, the worldline does not run into `T` inside the parabolic
  shrinking region `r̃² ≤ T - σ`.
* `codimTwoWorldlineForwardDeath_of_forwardReach`: the frozen forward-death child over it and
  the proved death clause `thm1560SlabRadiusDeath`.
* `codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach`: `ℛ_{-a} ≠ ∅` over the weak
  kernel form and the new child (no backward floor).
* `codimTwoRegularSliceConeDataAtAge_of_forwardReach`: the cone data consumer over the tail
  slice convergence, the weak kernel form, the new child and the three row children.
* `codimTwoRegularWorldlineComplete_of_backwardReach`: full worldline completeness over the
  backward child and the new child.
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

variable (E) in
/-- **Child (the forward reach of the death clause; Bamler III, l.5826–5829 with `Lem_tdrrm`
(g), l.4752–4760).** In the situation of `CodimTwoRegularWorldlineCompleteStatementGen`, let a
regular point `x` survive on `[𝔱(x), T)`, `𝔱(x) < T < 0`, but not until `T`. Then for some
selected radius `r̃` of `Lem_tdrrm` (a) (`Thm1560IsSlabWindowRadius`) there are
`σ ∈ [𝔱(x), T)` and `r > 0` with `r ≤ r̃(x(σ))` and `T - σ < r²`.

This is implied by the source gap `CodimTwoWorldlineEndpointRadiusFloorStatementGen`
(`codimTwoWorldlineForwardReach_of_radiusFloor`) and concerns forward endpoints only. Its
failure is the scenario `r̃²(x(σ)) ≤ T - σ` for every `σ < T`: the worldline enters the
singular set at time `T` inside its own parabolic scale, as `Lem_tdrrm` (f)
(`|∂_𝔱 r̃²| ≤ C`) allows.

Why believed true. Where `q∞ > 0`, the Claim `eq_tdrrm_q_bound` (l.5803–5836) and
`∂_𝔱 q∞ = 0` give `r̃(x(σ)) ≥ c √q∞(x) > 0`, so any `σ` close to `T` works. In the a posteriori
model (the static cone `ℝ^{n-2} × C(S¹) × ℝ₋` of the theorem's conclusion) no worldline of `ℛ`
has a finite exit time, so the statement is vacuous there. -/
def CodimTwoWorldlineForwardReachStatementGen (n : ℕ) : Prop :=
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
      (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart) (T : ℝ),
      ((x : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : R.flow.SpaceTime).time : ℝ) T ⊆
        (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      T ∉ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      ∃ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (fun i => (X i).toLimitRow) φ R C ψ Rad ∧
        ∃ σ r : ℝ, σ ∈ Ico ((x : R.flow.SpaceTime).time : ℝ) T ∧ 0 < r ∧ T - σ < r ^ 2 ∧
          ENNReal.ofReal r ≤ Rad ((R.flow.regularPartSpacetime
            (isBadRowSlabLimit_ordConnected hRC) (isBadRowSlabLimit_nontrivial hRC)
            (isBadRowSlabLimit_compat hRC)).survivalPoint x σ).val

/-- **The forward reach child is weaker than the endpoint radius floor**: the floor at the first
exit time `T` gives `r̃(x(σ)) ≥ r` for `σ` near `T`; take `σ ∈ (T - r², T)`. -/
theorem codimTwoWorldlineForwardReach_of_radiusFloor {n : ℕ}
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoWorldlineForwardReachStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC x T hxT hT0 hIco hTS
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
  have hσI : T - η ∈ Ico ((x : R.flow.SpaceTime).time : ℝ) T := ⟨by linarith, by linarith⟩
  refine ⟨ψ, Rad, hRad, T - η, r, hσI, hr, by linarith, ?_⟩
  refine hball ?_ (hIco hσI)
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- **The forward-death child over the forward reach child and the death clause**: at the
point `z = x(σ)` given by the reach child, `z` survives on `[σ, T)` but not until `T`, with
`T - σ < r² ≤ r̃(z)²`, so `Thm1560SlabRadiusDeathStatement` at `z` makes the kernels vanish along
the worldline of `z`, which is that of `x`. -/
theorem codimTwoWorldlineForwardDeath_of_forwardReach {n : ℕ}
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hdeath : Thm1560SlabRadiusDeathStatement.{u} E) :
    CodimTwoWorldlineForwardDeathStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC x T hxT hT0 hIco hTS x'' hx''1 hx''2
  set 𝓢 := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ, Rad, hRad, σ, r, hσI, hr, hTσ, hσR⟩ :=
    hreach hE Y X y δ htol hδ hsplit hst hss φ R C hRC x T hxT hT0 hIco hTS
  have hσS : σ ∈ 𝓢.survivalTimes x := hIco hσI
  set z := 𝓢.survivalPoint x σ
  have hzt : ((z : R.flow.SpaceTime).time : ℝ) = σ := by
    have h := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h
  have hIcoz : Ico ((z : R.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
    intro t ht
    obtain ⟨w, hw⟩ := hIco ⟨by linarith [ht.1, hσI.1], ht.2⟩
    exact (survivesTo_survivalPoint_of_survivesTo hσS hw).mem_survivalTimes
  have hTSz : T ∉ 𝓢.survivalTimes z := fun h => hTS (thm1560_survivalTimes_subset hσS h)
  have hD := hdeath Y (fun i => (X i).toLimitRow) htol φ R C hZ
    (isBadRowSlabLimit_ordConnected hRC) (isBadRowSlabLimit_nontrivial hRC)
    (isBadRowSlabLimit_compat hRC) ψ Rad hRad z r T hr hσR (by rw [hzt]; exact hσI.2) hT0
    (by rw [hzt]; exact hTσ) hIcoz hTSz x'' hx''1 hx''2
  intro ε' hε'
  obtain ⟨δ', hδ', hh⟩ := hD ε' hε'
  refine ⟨δ', hδ', fun t htT w hw v hv => ?_⟩
  rw [mem_singleton_iff] at hw
  subst hw
  exact hh t htT z (mem_singleton z) v (survivesTo_survivalPoint_of_survivesTo hσS hv)

/-- **Forward survival over the weak kernel form and the forward reach child**: every regular
point `x` survives until every time `s ∈ [𝔱(x), 0)`. -/
theorem codimTwoWorldline_forward_of_forwardReach {n : ℕ}
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    [NeZero (Module.finrank ℝ E)] (hE : Module.finrank ℝ E = n) (Y : ℝ)
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart)
    (s : ℝ) (hxs : ((x : R.flow.SpaceTime).time : ℝ) ≤ s) (hs : s < 0) :
    s ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
      (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x :=
  codimTwoWorldline_forward (thm1560RicciFlat_of_glueCore limitRowGlueMapsCoreTendsto')
    (thm1560KernelIdentity_of_glueCore limitRowGlueMapsCoreTendsto' hweak)
    (thm1560NoEarlyDeath_of_translation thm1560KernelTranslation)
    (codimTwoWorldlineForwardDeath_of_forwardReach hreach thm1560SlabRadiusDeath)
    hE Y X y δ htol hδ hsplit hst hss φ R C hRC x s hxs hs

/-- **`ℛ_{-a} ≠ ∅` over forward survival only.** A regular point at a time in `(-2, -a)`
(`thm1560RegularTimesDense`) survives forward until `-a`
(`codimTwoWorldline_forward_of_forwardReach`), and its point at `-a` lies in an
`n`-dimensional chart (`limitRowSliceManifold_nonempty_of_regular`). -/
theorem codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach {n : ℕ}
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n) :
    CodimTwoBadRowRegularSliceNonemptyStaticStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨x, hx, -, hx2⟩ := thm1560RegularTimesDense (E := E) Y (fun i => (X i).toLimitRow)
    htol φ R C hZ (-2) (-a) (by linarith [ha.2]) (by linarith [ha.1])
  set S := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hsurv : -a ∈ S.survivalTimes ⟨x, hx⟩ :=
    codimTwoWorldline_forward_of_forwardReach hweak hreach hdim Y X y δ htol hδ hsplit hst hss
      φ R C hRC ⟨x, hx⟩ (-a) (by change (x.time : ℝ) ≤ -a; linarith) (by linarith [ha.1])
  have ht : ((S.survivalPoint ⟨x, hx⟩ (-a) : R.flow.SpaceTime).time : ℝ) = -a :=
    S.time_survivalPoint hsurv
  have h := limitRowSliceManifold_nonempty_of_regular htol hZ (by linarith [ha.1])
    _ (S.survivalPoint ⟨x, hx⟩ (-a)).2 ht
  rw [hdim] at h
  exact h

/-- **The cone data at an age over the forward reach child** (the counterpart of
`codimTwoRegularSliceConeDataAtAge_of_worldlineLeaves` with the endpoint radius floor replaced
by the forward reach child): over the tail slice convergence, the weak kernel form, the forward
reach child and the three row children. -/
theorem codimTwoRegularSliceConeDataAtAge_of_forwardReach {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_alongStatic
      (codimTwoBadRowSliceConvergenceAlong_of_tail hconv)
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      (codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach hweak hreach)
      (codimTwoTdrrmQBoundGen_of_children
        (codimTwoTdrrmRowRadius_of_children hent hstatic hsplit)
        (codimTwoTdrrmBallCompact_of_children
          (codimTwoBadRowRegularScaleCompactness_of_children
            codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
          codimTwoBadRowSliceLimitUnique)))

/-- **Worldline completeness over the backward child and the forward reach child** (the
forward half of the endpoint radius floor is replaced; the backward half remains the frozen
child `CodimTwoWorldlineBackwardStatementGen`). -/
theorem codimTwoRegularWorldlineComplete_of_backwardReach {n : ℕ}
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hBack : CodimTwoWorldlineBackwardStatementGen.{u} E n)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n) :
    CodimTwoRegularWorldlineCompleteStatementGen.{u} E n :=
  codimTwoRegularWorldlineComplete_of_children
    (thm1560RicciFlat_of_glueCore limitRowGlueMapsCoreTendsto')
    (thm1560KernelIdentity_of_glueCore limitRowGlueMapsCoreTendsto' hweak)
    (thm1560NoEarlyDeath_of_translation thm1560KernelTranslation) hBack
    (codimTwoWorldlineForwardDeath_of_forwardReach hreach thm1560SlabRadiusDeath)

end RicciFlow.Bamler.Structure
