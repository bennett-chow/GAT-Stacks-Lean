/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SublevelCover
import RicciFlow.Bamler.Structure.Thm1528NullEveryOfCover
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Theorem 15.28(c), (d) from (b), and the updated closure of Theorem 15.28

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28
(`Thm_SS_dimension_bound_limit`, l.4988–5001), proof of (c) l.5019–5086, proof of (d)
l.5088–5200.

## (c), `Thm1528LengthMetricOfNullStatement`

* `d_t ≤ d_{g_t}` on `ℛ_t` is proved in the repository
  (`edist_le_sliceEDist_regularPartSpacetime`), "the opposite inequality is clear" (l.5020).
* At `t = 0` the slice is a point (`R.HasSingletonSlice 0`), so both sides vanish.
* For `t < 0` the source (l.5021–5023, after Chen–Wang) reduces `d_{g_t} ≤ d_t` to: every
  `d_{g_t}`-`1`-Lipschitz function on `ℛ_t` is `d_t`-`1`-Lipschitz, applied to the truncated
  distance `min(d_{g_t}(p, ·), K)`. The comparison is the child
  `Thm1528LengthLipschitzOfNullStatement`; the reduction is proved here
  (`le_edist_of_lipschitz_transfer`).

## (d), `Thm1528HeatFlowOfNullStatement`

The source (l.5090–5092) subtracts the metric-flow heat flow `u'` of `u χ_{ℛ_{t'}}`, a solution
continuous on `ℛ_{[t',0)}` with `u' = u` on `ℛ_{t'}`, and proves uniqueness. Children:

* `Thm1528KernelHeatFlowRegularStatement`: the heat flow `thm1528KernelHeatFlow` of
  `u χ_{ℛ_{t'}}` is again a `Thm1528RegularHeatSolution` (Bamler II, Theorem 9.12(c), plus
  continuity at the initial slice);
* `Thm1528HeatUniquenessOfNullStatement`: two regular heat solutions agreeing on `ℛ_{t'}` agree on
  `ℛ_{(t',0)}` (the integration-by-parts argument, l.5092–5200).

Agreement of the heat flow with `u` on `ℛ_{t'}` is `kernel_refl` (proved here).

## Closure

`thm1528_of_grandchildren'` proves `Thm1528Statement` from the grandchildren of (a)
(`Thm1528FullSublevelCoverStatement`, `Thm1528RadiusExtensionStatement`,
`LimitRowWindowRadiusTransferStatement`), the almost-every-time child of (b), and the three
children above; the every-time half of (b) is Lane C's proved `thm1528NullEveryOfCover`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (c): the length metric -/

/-- If `a ≤ b + c` with `a, b` finite, then `(a - b)₊ ≤ c` in real terms. -/
theorem ofReal_toReal_sub_le_of_le_add {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a ≤ b + c) : ENNReal.ofReal (a.toReal - b.toReal) ≤ c := by
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]
  exact tsub_le_iff_left.2 h

/-- **The Chen–Wang reduction** (l.5021–5023). Let `d` be an extended pseudodistance on `β` and
`e : β → X` a map to a metric space. If every `d`-`1`-Lipschitz real function is
`dist ∘ e`-`1`-Lipschitz, then `d ≤ edist ∘ e`: apply it to `min(d(p, ·), K)`. -/
theorem le_edist_of_lipschitz_transfer {β X : Type*} [MetricSpace X] (e : β → X)
    (d : β → β → ℝ≥0∞) (hself : ∀ y, d y y = 0) (hcomm : ∀ y z, d y z = d z y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (htr : ∀ g : β → ℝ, (∀ y z, ENNReal.ofReal (g y - g z) ≤ d y z) →
      ∀ y z, g y - g z ≤ dist (e y) (e z)) (p q : β) : d p q ≤ edist (e p) (e q) := by
  have hK : ∀ K : ℝ≥0, min (d p q) (K : ℝ≥0∞) ≤ edist (e p) (e q) := by
    intro K
    let g : β → ℝ := fun y => (min (d p y) (K : ℝ≥0∞)).toReal
    have hfin : ∀ y, min (d p y) (K : ℝ≥0∞) ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have hg : ∀ y z, ENNReal.ofReal (g y - g z) ≤ d y z := by
      intro y z
      refine ofReal_toReal_sub_le_of_le_add (hfin y) (hfin z) ?_
      calc min (d p y) (K : ℝ≥0∞) ≤ min (d p z + d z y) (K + d z y) :=
            min_le_min (htri p z y) le_self_add
        _ = min (d p z) (K : ℝ≥0∞) + d z y := min_add_add_right _ _ _
        _ = min (d p z) (K : ℝ≥0∞) + d y z := by rw [hcomm z y]
    have h := htr g hg q p
    have hp0 : g p = 0 := by simp [g, hself p]
    rw [hp0, sub_zero, dist_comm] at h
    calc min (d p q) (K : ℝ≥0∞) = ENNReal.ofReal (g q) := (ENNReal.ofReal_toReal (hfin q)).symm
      _ ≤ ENNReal.ofReal (dist (e p) (e q)) := ENNReal.ofReal_le_ofReal h
      _ = edist (e p) (e q) := (edist_dist _ _).symm
  have hne : edist (e p) (e q) ≠ ⊤ := edist_ne_top _ _
  rcases min_le_iff.1 (hK ((edist (e p) (e q)).toNNReal + 1)) with h | h
  · exact h
  · exfalso
    push_cast at h
    rw [ENNReal.coe_toNNReal hne] at h
    exact (not_le.2 (ENNReal.lt_add_right hne one_ne_zero)) h

variable (E) in
/-- **Child ((c) at `t < 0`: the Chen–Wang Lipschitz comparison, l.5021–5086).** In the setting
of Theorem 15.28 with `Δ ≥ 4`, given (b) at every time: for `t < 0`, every real function on
`X_t` that is `1`-Lipschitz on `ℛ_t` for the length metric `d_{g_t}` (`sliceEDist` of
`regularPartSpacetime`) is `1`-Lipschitz on `ℛ_t` for `d_t`. *Why true:* it is the source's
reduction of (c) ("every `u ∈ C⁰(ℛ*_t)` that is `L`-Lipschitz w.r.t. `d_{g_t}` is also
`L`-Lipschitz w.r.t. `d_t`", l.5022), proved there by smoothing and cutting off `u` with `η_r`
(Lem 15.27(b), `∫ (|∇u_r| - 1)₊ ≤ C r^{.5}` for `Δ ≥ 4`), the heat flows of the transplanted
`u_r` on the rows (`□|∇u*| ≤ 0`, Bamler I Gaussian bounds), and future continuity. It is also a
consequence of (c) itself (`d_{g_t} = d_t` on `ℛ_t`), so it is no stronger than the frozen claim.
Values of `f` off `ℛ_t` are unconstrained and unused. -/
def Thm1528LengthLipschitzOfNullStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ f : R.flow.Slice t → ℝ,
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∀ (p q : R.flow.Slice t), (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → f p - f q ≤ dist p q

/-- **Theorem 15.28(c) from (b), over the Lipschitz comparison.** `d_t ≤ d_{g_t}` is
`edist_le_sliceEDist_regularPartSpacetime`; at `t = 0` the slice is a point; for `t < 0`,
`le_edist_of_lipschitz_transfer` on `ℛ_t`. -/
theorem thm1528LengthMetricOfNull_of_lipschitz {n Δ : ℕ}
    (hlip : Thm1528LengthLipschitzOfNullStatement.{u} E n Δ) :
    Thm1528LengthMetricOfNullStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t p q hp hq
  classical
  let S := R.flow.regularPartSpacetime hI hIn hc
  refine le_antisymm ?_ (edist_le_sliceEDist_regularPartSpacetime hI hIn hc p q hp hq)
  have ht0 : (t : ℝ) ≤ 0 := (Set.ext_iff.mp hZ.2.1 _).1 t.2
  rcases ht0.lt_or_eq with htlt | hteq
  · let β := {y : R.flow.Slice t // (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}
    let d : β → β → ℝ≥0∞ := fun y z => S.sliceEDist (t : ℝ) ⟨⟨t, y.1⟩, y.2⟩ ⟨⟨t, z.1⟩, z.2⟩
    refine le_edist_of_lipschitz_transfer (β := β) Subtype.val d
      (fun y => S.sliceEDist_self rfl) (fun y z => S.sliceEDist_comm _ _ _)
      (fun x y z => S.sliceEDist_triangle _ _ _ _) ?_ ⟨p, hp⟩ ⟨q, hq⟩
    intro g hg y z
    let f : R.flow.Slice t → ℝ := fun w =>
      if hw : (⟨t, w⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart then g ⟨w, hw⟩ else 0
    have hf : ∀ w : β, f w.1 = g w := fun w => by
      simp only [f, w.2, ↓reduceDIte]
      rfl
    have h := hlip hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t htlt f
      (fun p' q' hp' hq' => by
        rw [hf ⟨p', hp'⟩, hf ⟨q', hq'⟩]
        exact hg ⟨p', hp'⟩ ⟨q', hq'⟩) y.1 z.1 y.2 z.2
    rwa [hf y, hf z] at h
  · obtain ⟨h0, hsub⟩ := hZ.2.2.2.2.1
    have htt : t = ⟨0, h0⟩ := Subtype.ext hteq
    subst htt
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    exact le_trans (le_of_eq (S.sliceEDist_self rfl)) bot_le

/-! ## (d): heat flows -/

/-- The metric-flow heat flow `x ↦ ∫ f dν_{x;t'}` of an initial condition `f` on `X_{t'}`, at
times `≥ t'` (`0` before `t'`, where it is not used). -/
def thm1528KernelHeatFlow {I : Set ℝ} (F : MetricFlow.{u} I) (t' : I) (f : F.Slice t' → ℝ)
    (x : F.SpaceTime) : ℝ :=
  if h : t' ≤ x.time then ∫ y, f y ∂(F.kernel t' x.time h x.point) else 0

/-- The initial condition `u χ_{ℛ_{t'}}` on `X_{t'}`. -/
def thm1528RegularInitial {I : Set ℝ} (F : MetricFlow.{u} I) (t' : I)
    (u : F.SpaceTime → ℝ) : F.Slice t' → ℝ :=
  Set.indicator {y : F.Slice t' | (⟨t', y⟩ : F.SpaceTime) ∈ F.regularPart}
    (fun y => u ⟨t', y⟩)

/-- The heat flow at the initial time is the initial condition (`kernel_refl`). -/
theorem thm1528KernelHeatFlow_initial {I : Set ℝ} (F : MetricFlow.{u} I) (t' : I)
    (f : F.Slice t' → ℝ) (y : F.Slice t') :
    thm1528KernelHeatFlow F t' f ⟨t', y⟩ = f y := by
  have h : t' ≤ (⟨t', y⟩ : F.SpaceTime).time := le_refl t'
  simp only [thm1528KernelHeatFlow, h, ↓reduceDIte]
  change ∫ z, f z ∂(F.kernel t' t' le_rfl y) = f y
  rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply, integral_dirac]

variable (E) in
/-- **Child ((d): the heat flow of `u χ_{ℛ_{t'}}` is a regular heat solution).** In the setting
of Theorem 15.28 (`Δ ≥ 3`; the guards are not used by the argument): for a regular heat solution
`u` from `t'`, the metric-flow heat flow of `u χ_{ℛ_{t'}}` is again bounded and continuous on
`ℛ_{[t',0)}`, smooth with `□ = 0` in regular charts at times in `(t', 0)`. *Why true:* bounded by
`sup |u|` (Markov kernels); smooth with `□ = 0` on `ℛ_{(t',0)}` by Bamler II, Theorem 9.12(c)
(`Thm_regular_part_XX`(c), heat flows over the left-open `(t', 0)`; `Def_regular_pt`(4));
continuous at points `x ∈ ℛ_{t'}` since `u χ_{ℛ_{t'}}` is continuous and bounded near `x` and
`ν_{y;t'} → δ_x` as `y → x` within `ℛ` (in a regular chart `ν_{y;t'} = K(y;·) dg` is the smooth
heat kernel, Thm 9.12(f)). This is the "uniformly bounded solution `u'` to the heat flow with
initial condition `u χ_{ℛ_{t'}}`" of l.5090, used there as continuous on `ℛ_{[t',0)}`. -/
def Thm1528KernelHeatFlowRegularStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        Thm1528RegularHeatSolution R.flow t'
          (thm1528KernelHeatFlow R.flow t' (thm1528RegularInitial R.flow t' u))

variable (E) in
/-- **Child ((d): uniqueness, l.5092–5200).** In the setting of Theorem 15.28 with `Δ ≥ 3`,
given (b) at every time: two regular heat solutions from `t'` that agree on `ℛ_{t'}` agree on
`ℛ_{(t',0)}`. *Why true:* their difference `u` is a regular heat solution with `u = 0` on
`ℛ_{t'}`; for `x* ∈ ℛ_{t*}` and `v = K(x*; ·)`, the integration by parts
`Cl_int_parts_v_star` with the cutoffs `η_r` (boundary terms
`≤ C r^{-2} |{r̃ ≤ 2r} ∩ P*| ≤ C r^{Δ-2-ε} → 0` for `Δ ≥ 3`) and the cutoff `φ_L = η ∘ w_L` give
`∫_{ℛ*_{t''}} u² v dg ≤ C L⁻¹` for all `L`, so `= 0`; `v > 0` on `ℛ`, so `u ≡ 0` on
`ℛ*_{t''}`, and on `ℛ_{t''}` by (b) and continuity. -/
def Thm1528HeatUniquenessOfNullStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u₁ u₂ : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u₁ →
        Thm1528RegularHeatSolution R.flow t' u₂ →
        (∀ y : R.flow.Slice t', (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          u₁ ⟨t', y⟩ = u₂ ⟨t', y⟩) →
        ∀ x ∈ R.flow.regularPart, (t' : ℝ) < x.time → (x.time : ℝ) < 0 → u₁ x = u₂ x

/-- **Theorem 15.28(d) from (b), over its two children**: compare `u` with the heat flow of
`u χ_{ℛ_{t'}}`, which agrees with `u` on `ℛ_{t'}` (`thm1528KernelHeatFlow_initial`). -/
theorem thm1528HeatFlowOfNull_of_children {n Δ : ℕ}
    (hreg : Thm1528KernelHeatFlowRegularStatement.{u} E n Δ)
    (huniq : Thm1528HeatUniquenessOfNullStatement.{u} E n Δ) :
    Thm1528HeatFlowOfNullStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu x hx h ht' hx0
  have hw := hreg hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu
  have heq := huniq hnull hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u _ hu hw
    (fun y hy => by
      rw [thm1528KernelHeatFlow_initial, thm1528RegularInitial, Set.indicator_of_mem
        (by exact hy :
          y ∈ {y : R.flow.Slice t' | (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart})])
    x hx ht' hx0
  rw [heq]
  simp only [thm1528KernelHeatFlow, h, ↓reduceDIte]
  rfl

/-! ## The updated closure of Theorem 15.28 -/

/-- **Theorem 15.28 over its remaining open inputs.** (a) from the grandchildren of
Proposition 15.26 and the radius transfer (`thm1528Cover_of_grandchildren`); (b) every time is
Lane C's proved `thm1528NullEveryOfCover`; (b) almost every time is its child; (c) over the
Lipschitz comparison; (d) over the heat-flow regularity and uniqueness children. -/
theorem thm1528_of_grandchildren' {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hext : Thm1528RadiusExtensionStatement.{u} E)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E)
    (hAE : Thm1528NullAEOfCoverStatement.{u} E n Δ)
    (hlip : Thm1528LengthLipschitzOfNullStatement.{u} E n Δ)
    (hreg : Thm1528KernelHeatFlowRegularStatement.{u} E n Δ)
    (huniq : Thm1528HeatUniquenessOfNullStatement.{u} E n Δ) : Thm1528Statement.{u} E n Δ :=
  thm1528_of_children (thm1528SublevelCover_of_children hfull hext) htr thm1528NullEveryOfCover
    hAE (thm1528LengthMetricOfNull_of_lipschitz hlip) (thm1528HeatFlowOfNull_of_children hreg huniq)

end RicciFlow.Bamler.Structure
