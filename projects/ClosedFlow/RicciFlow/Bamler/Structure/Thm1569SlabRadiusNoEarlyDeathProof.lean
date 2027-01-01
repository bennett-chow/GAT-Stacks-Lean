/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusForwardExistenceProof

/-! # Theorem 15.69, child (fw-nd) of (ER-fwd): no early death, split into three steps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (g) (TeX l.4752–4760), the
paragraph after Claim 15.65 (l.5512–5519), (15.71) and the `Δ ≥ 3` paragraph of the proof of
Theorem 15.69 (l.5722–5725).

`Thm1569SlabRadiusNoEarlyDeathStatement'` (fw-nd, `Thm1569SlabRadiusForwardExistenceProof.lean`)
is proved here (`thm1569SlabRadiusNoEarlyDeath'_of_children`) over three named steps, following
the source argument by contradiction. Fix `r, a ≤ b < 0, F₀`, a regular `z` in the slab and
`T ∈ (0, T₁)` with `P° := P°(z; r/2, -r²/4, T)` unscathed, and suppose that no point of `P°`
survives until `t_d := 𝔱(z) + T`.

* (nd-A) `Thm1569NoEarlyDeathDecayStatement`: the death of `P°` at `t_d` gives the
  kernel-decay clause of `Lem_tdrrm` (g) on the worldline ball `B(z, r/4)(t)`, `t ↗ t_d`, for
  every `x''` with `t_d < 𝔱(x'') < 0`. (The `T*` of the PROVED `lem1516g` at `z` equals `T`.)
* (nd-B) `Thm1569NoEarlyDeathFlowLineStatement'`: for `T` below a uniform `T₁`, the flow line
  `γ` of `∂_𝔱 - ∇f` through `z` exists on `(𝔱(z) - ε, t_d)` and `γ(t)` lies in the worldline
  ball `B(z, r/4)(t)` for `t ∈ [𝔱(z), t_d)` (bounded speed, short time).
* (nd-C) `Thm1569NoEarlyDeathKernelStatement'`: along a flow line `γ` of `∂_𝔱 - ∇f` on
  `(σ - ε, t_d)`, `t_d < 0`, the kernels `K(x''; γ(t))` cannot all tend to `0` as `t ↗ t_d`
  ((15.71) and the strong maximum principle).

The glue: (nd-A) and (nd-B) give `limsup_{t ↗ t_d} K(x''; γ(t)) ≤ 0` for all such `x''`, which
(nd-C) excludes. `T₁ := min T₂ (min (r²/4) (-b))`, `T₂` from (nd-B), so that `T < r²/4` and
`t_d < 0` (the hypotheses of (nd-A)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Step (nd-A): death of `P°` at `t_d` gives kernel decay on the worldline ball** (Bamler III,
`Lem_tdrrm` (g), TeX l.4757–4760, read on `ℛ` of the slab limit). In the setting of
`Thm1560SlabRadiusFiniteUnscathedStatement`: let `z ∈ ℛ`, `r̃(z) ≥ r > 0`, `T ∈ (0, r²/4)` with
`𝔱(z) + T < 0`, `P°(z; r/2, -r²/4, T)` unscathed, and suppose no point of it survives until
`t_d := 𝔱(z) + T`. Then for every `x''` with `t_d < 𝔱(x'') < 0`,
`sup_{B(z, r/4)(t)} K(x''; ·) → 0` as `t ↗ t_d` (`SupTendstoZero`, the `limsup ≤ 0` form).

*Why true.* Apply the PROVED, hypothesis-free `lem1516g` (or `lem1516g_finite` with the proved
`lem1516gRowGeometry`) at `z` on the window `(𝔱(z) - r² - 1, 0)` of a far tail of `φ ∘ ψ`, as in
`thm1560SlabRadiusFiniteUnscathed_of_rowGeometry`; its radius is `Rad z ≥ r`. Its height `T*`
equals `T`: if `T* > T`, then `z ∈ P°` survives until `t_d` (unscathedness of the `lem1516g`
neighbourhood), against the death; if `T* < T`, the death clause of `lem1516g` (applicable:
`T* < T < r²/4 ≤ r̃(z)²`, `𝔱(z) + T* < 0`) kills `z` at `𝔱(z) + T*`, against the
unscathedness of `P°` at `T`. With `T* = T` the kernel-decay clause at `r' = r/4 < r̃(z)` holds
on the window, and passes to `ℛ` of `R.flow` (`survivalTimes_restrictRegularPart`, the slice
balls of the window are those of `R.flow`, the kernel of the window flow is that of `R.flow` at
times of the window). Est. 150–250 lines (the window transfer of the decay clause is the bulk;
the death/unscathedness transfer is already in `Thm1560SharpThm924Proof.lean`, and
`thm1560_supTendstoZero_restrict` (`Thm1560LocalSurvivalProof.lean`, with
`regularPartHeatKernel_restrict_eq`) transfers the decay for the centre `{x}`; the ball version
is the same proof with `y ∈ B(x, r')` in place of `x`). -/
def Thm1569NoEarlyDeathDecayStatement : Prop :=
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
      ∀ r : ℝ, 0 < r → ∀ z : R.flow.regularPart, ENNReal.ofReal r ≤ Rad z →
      ∀ T : ℝ, 0 < T → T < (r / 2) ^ 2 → ((z : R.flow.SpaceTime).time : ℝ) + T < 0 →
        (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2) ((r / 2) ^ 2) T →
        (∀ y ∈ (thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd z (r / 2)
            ((r / 2) ^ 2) T,
          ((z : R.flow.SpaceTime).time : ℝ) + T ∉
            (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y) →
        ∀ x'' : R.flow.SpaceTime, ((z : R.flow.SpaceTime).time : ℝ) + T < x''.time →
          (x''.time : ℝ) < 0 →
          (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero
            ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall z (r / 4))
            (((z : R.flow.SpaceTime).time : ℝ) + T)
            (fun w => R.flow.regularPartHeatKernel x'' (w : R.flow.SpaceTime))

variable (E) in
/-- **Step (nd-B): the flow line of `∂_𝔱 - ∇f` stays in the worldline ball for a uniform time**
(Bamler III, l.5725 with `Lem_tdrrm` (a), l.4743–4745, and (15.70)). For every `r > 0`, window
`a ≤ 𝔱 ≤ b < 0` and level `F₀` there is `T₂ > 0` such that for every regular `z` with
`a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r`, `f(z) ≤ F₀` and every `T ∈ (0, T₂)` with `P°(z; r/2, -r²/4, T)`
unscathed, a flow line `γ` of `∂_𝔱 - ∇f` with `γ(𝔱(z)) = z` exists on `(𝔱(z) - ε, 𝔱(z) + T)`
for some `ε > 0`, and for `t ∈ [𝔱(z), 𝔱(z) + T)` the point `γ(t)` is `y(t)` for some `y` in the
slice ball `B(z, r/4)`.

*Why true.* The worldlines of `B(z, r/2)` exist on `[𝔱(z), 𝔱(z) + T)` (unscathedness) and,
with the compact closures of the smaller balls, form a product chart (`unscathedChartRealizationK`).
`r̃(z) ≥ r` bounds `|Rm|` by `C r⁻²` on the two-sided `P(z; r/2, ±r²/4)` (`Lem_tdrrm` (a),
two-sided `r_Rm`), so `g_t` and `g_{𝔱(z)}` are `2`-bi-Lipschitz on the chart for `T ≤ c r²`. The
speed `|∇f|` is bounded on the chart by `V'(r, b, F₀, W)` (`τ|∇f|² ≤ f - W`, `τ ≥ -b/2`, and
`√(f - W)` Lipschitz from the value `≤ F₀` at `z`, as in `thm1569ChartPotentialGradientBound'`).
Picard–Lindelöf (`chartGradientFlowUniform`, forward) and the a priori bound
`d_{g_{𝔱(z)}}(z, γ(t)) ≤ 2 V' (t - 𝔱(z)) < r/4` for `T₂ := min(c r², r/(8V'))` keep `γ` inside
the chart up to `𝔱(z) + T`; `thm1569IsFlowLine_of_chartCurve` reads it as a flow line.
Est. 250–350 lines; shares the chart and speed bound with (fw-ch). -/
def Thm1569NoEarlyDeathFlowLineStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 → ∃ T₂ : ℝ, 0 < T₂ ∧
            ∀ z : R.flow.regularPart, a ≤ ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ b → ENNReal.ofReal r ≤ Rad z →
              thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∀ T : ℝ, 0 < T → T < T₂ →
                (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                  ((r / 2) ^ 2) T →
                ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → R.flow.SpaceTime,
                  γ ((z : R.flow.SpaceTime).time) = z ∧
                  Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ
                    (Ioo (((z : R.flow.SpaceTime).time : ℝ) - ε)
                      (((z : R.flow.SpaceTime).time : ℝ) + T)) ∧
                  ∀ t ∈ Ico ((z : R.flow.SpaceTime).time : ℝ)
                      (((z : R.flow.SpaceTime).time : ℝ) + T),
                    ∃ y ∈ (thm1560Spacetime R.flow hI hIn hcompat).sliceBall z (r / 4),
                      ∃ w : R.flow.regularPart,
                        (thm1560Spacetime R.flow hI hIn hcompat).SurvivesTo y t w ∧
                          (w : R.flow.SpaceTime) = γ t

variable (E) in
/-- **Step (nd-C): the kernel cannot decay along a flow line of `∂_𝔱 - ∇f` before time `0`**
(Bamler III, the paragraph after Claim 15.65, l.5512–5519, with (15.71) for
`τ∂_𝔱 - τ∇f`, l.5719–5721). If `γ` is a flow line of `∂_𝔱 - ∇f` on `(σ - ε, t_d)`,
`σ < t_d < 0`, then it is not the case that `limsup_{t ↗ t_d} K(x''; γ(t)) ≤ 0` for every
`x''` with `t_d < 𝔱(x'') < 0`.

*Why true.* `ℛ_{t''} ≠ ∅` for some `t'' ∈ (t_d, 0)` (`ℛ_t` has full `ν_{x₀;t}`-measure);
take `x'' ∈ ℛ_{t''}`. Let `Φ_s` be the local flow of `X := τ(∂_𝔱 - ∇f)`, which scales `𝔱` by
`e^{-s}`; `γ` is an `X`-line after reparametrisation, so `Φ_s γ(t) = γ(e^{-s} t)`.
(15.71) (`Thm1569KernelIdentity`) integrates to `K(Φ_s x''; Φ_s y) = e^{ns/2} K(x''; y)` while
both lines exist. Fix `s < 0` so small that `Φ_s x''` exists and `e^{-s} t_d > σ - ε`. Then
`K(Φ_s x''; γ(e^{-s} t)) = e^{ns/2} K(x''; γ(t))` has `limsup ≤ 0` as `t ↗ t_d`, so by
continuity of `K(Φ_s x''; ·)` on `ℛ` and of `γ`, `K(Φ_s x''; γ(e^{-s} t_d)) ≤ 0`, against the
strong maximum principle (`regularPartHeatKernel_pos_of_isHConcentrated`: `K > 0` on regular
pairs). The static analogue is `Thm1560NoEarlyDeathStatement` (`Thm1560LocalSurvivalProof.lean`,
worldlines of `∂_𝔱` and `eq_K_dt_invariant`). Est. 200–300 lines (integration of (15.71) along
the two lines is the bulk). -/
def Thm1569NoEarlyDeathKernelStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (σ td ε : ℝ) (γ : ℝ → R.flow.SpaceTime), 0 < ε → σ < td → td < 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Ioo (σ - ε) td) →
          (∀ x'' : R.flow.SpaceTime, td < x''.time → (x''.time : ℝ) < 0 →
            ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
              ∀ t ∈ Ioo (td - δ) td, R.flow.regularPartHeatKernel x'' (γ t) < η) →
          False

/-! ## Glue -/

/-- **(fw-nd) over (nd-A), (nd-B) and (nd-C)** (Bamler III, l.5512–5519 adapted to
`∂_𝔱 - ∇f`). With `T₁ := min T₂ (min (r²/4) (-b))`: if no point of `P°(z; r/2, -r²/4, T)` survived
until `t_d = 𝔱(z) + T`, (nd-A) would give kernel decay on the worldline ball `B(z, r/4)(t)`,
which contains the flow line of (nd-B) at times `t ∈ [𝔱(z), t_d)`; (nd-C) excludes that. -/
theorem thm1569SlabRadiusNoEarlyDeath'_of_children {n Δ : ℕ}
    (hA : Thm1569NoEarlyDeathDecayStatement.{u} E)
    (hB : Thm1569NoEarlyDeathFlowLineStatement'.{u} E n Δ)
    (hC : Thm1569NoEarlyDeathKernelStatement'.{u} E n Δ) :
    Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  obtain ⟨T₂, hT₂, hB'⟩ := hB hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn
    hcompat ψ Rad hRad r hr a b F₀ hb
  have hr2 : 0 < (r / 2) ^ 2 := by positivity
  refine ⟨min T₂ (min ((r / 2) ^ 2) (-b)), lt_min hT₂ (lt_min hr2 (by linarith)),
    fun z hza hzb hzr hzf T hT0 hT1 hU => ?_⟩
  have hTT₂ : T < T₂ := lt_of_lt_of_le hT1 (min_le_left _ _)
  have hTr : T < (r / 2) ^ 2 :=
    lt_of_lt_of_le hT1 ((min_le_right _ _).trans (min_le_left _ _))
  have hTb : T < -b := lt_of_lt_of_le hT1 ((min_le_right _ _).trans (min_le_right _ _))
  have htd : ((z : R.flow.SpaceTime).time : ℝ) + T < 0 := by linarith
  by_contra hno
  have hdie : ∀ y ∈ (thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd z (r / 2)
      ((r / 2) ^ 2) T,
      ((z : R.flow.SpaceTime).time : ℝ) + T ∉
        (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y :=
    fun y hy hs => hno ⟨y, hy, hs⟩
  obtain ⟨ε, hε, γ, -, hγ, hγB⟩ := hB' z hza hzb hzr hzf T hT0 hTT₂ hU
  refine hC hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK
    ((z : R.flow.SpaceTime).time) (((z : R.flow.SpaceTime).time : ℝ) + T) ε γ hε
    (by linarith) htd hγ ?_
  intro x'' hx1 hx2 η hη
  obtain ⟨δ, hδ, hdec⟩ := hA Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad r hr z hzr T hT0 hTr
    htd hU hdie x'' hx1 hx2 η hη
  refine ⟨min δ T, lt_min hδ hT0, fun t ht => ?_⟩
  have hδ' : min δ T ≤ δ := min_le_left _ _
  have hT' : min δ T ≤ T := min_le_right _ _
  have ht1 : t ∈ Ioo (((z : R.flow.SpaceTime).time : ℝ) + T - δ)
      (((z : R.flow.SpaceTime).time : ℝ) + T) := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨y, hy, w, hyw, hwγ⟩ := hγB t ⟨by linarith [ht.1], ht.2⟩
  rw [← hwγ]
  exact hdec t ht1 y hy w hyw

end RicciFlow.Bamler.Structure
