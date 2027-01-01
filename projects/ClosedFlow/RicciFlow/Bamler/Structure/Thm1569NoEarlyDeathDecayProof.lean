/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusNoEarlyDeathProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusDeathProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-! # Theorem 15.69, step (nd-A): the death of `P°` gives kernel decay on the worldline ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (g), l.4752–4760, proof
l.4830–4844, via Bamler II Theorem 9.24 (`lem1516g_finite` with the proved
`lem1516gRowGeometry`).

## Proof of `Thm1569NoEarlyDeathDecayStatement`

Let `t = 𝔱(z)` and `r' = r/2`, so `r' < r ≤ r̃(z)`. Take the height
`T⁺ = min (r'²) ((T - t)/2)`; then `T < T⁺` (as `t + T < 0`) and `t + T⁺ < 0`. On the window
`(t - r'² - 1, 0)` of a far tail of `φ ∘ ψ`, `lem1516g_finite` at radius `r'` and height `T⁺`
returns `T' ≤ T⁺`.

* `T' < T` is impossible: the death clause would kill the centre at `t + T' ∈ (t, t + T)`,
  where it survives by the unscathedness of `P°(z; r/2, -r²/4, T)`.
* `T' > T` is impossible: unscathedness would keep the centre alive at `t + T`, where it dies
  (the death hypothesis at the centre of `P°`).

So `T' = T < T⁺`, and the kernel clause on `B(z, r/4)`, `r/4 < r'`, at time `t + T`, passes to
`ℛ` of `R.flow` by `thm1569_supTendstoZero_restrict_ball`, the ball version of
`thm1560_supTendstoZero_restrict` (`sliceBall_restrictRegularPart_image`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Transport of ball decay from a window to the limit -/

/-- **Kernel decay on a worldline ball passes from an open time restriction to the flow.** If
`sup_{B(x, r')(s)} K(x''; ·) → 0` as `s ↗ T` in the restricted regular spacetime, with
`t(x) < T ∈ J`, then the same holds on the image ball `B(x, r')` in the regular spacetime of
`F` (`sliceBall_restrictRegularPart_image`, `survivesTo_restrictRegularPart_iff`,
`regularPartHeatKernel_restrict_eq`). The ball version of `thm1560_supTendstoZero_restrict`. -/
theorem thm1569_supTendstoZero_restrict_ball {I J : Set ℝ} {F : MetricFlow.{u} I}
    (hJI : J ⊆ I) (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : (F.restrict hJI).regularPart) {r' T : ℝ}
    (hxT : ((x : (F.restrict hJI).SpaceTime).time : ℝ) < T) (hTJ : T ∈ J)
    (x'' : (F.restrict hJI).SpaceTime)
    (h : ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).SupTendstoZero
      (((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).sliceBall x r') T
      (fun z => (F.restrict hJI).regularPartHeatKernel x'' z)) :
    (F.regularPartSpacetime hI hIn hc).SupTendstoZero
      ((F.regularPartSpacetime hI hIn hc).sliceBall
        ((restrictRegularPartHomeomorph hJI hJ hopen hleft) x).val r') T
      (fun z => F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI x'').val z) := by
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  have hxT' : 0 < T - ((x : (F.restrict hJI).SpaceTime).time : ℝ) := by linarith
  refine ⟨min δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ)), lt_min hδ hxT', ?_⟩
  intro s hs w hw z hz
  have h1 := min_le_left δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ))
  have h2 := min_le_right δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ))
  have hsJ : s ∈ J := hJ.out (x : (F.restrict hJI).SpaceTime).time.2 hTJ
    ⟨by linarith [hs.1], hs.2.le⟩
  let e := restrictRegularPartHomeomorph (F := F) hJI hJ hopen hleft
  have himg : (fun z => (e z).val) ''
      ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).sliceBall x r' =
      (F.regularPartSpacetime hI hIn hc).sliceBall (e x).val r' :=
    sliceBall_restrictRegularPart_image hJI hJ hopen hleft hI hIn hJn hc hcJ x r'
  rw [← himg] at hw
  obtain ⟨wJ, hwJ, rfl⟩ := hw
  have hzt : (((z : F.regularPart) : F.SpaceTime).time : ℝ) = s := hz.time_eq
  let zJ : (F.restrict hJI).regularPart :=
    e.symm (⟨z, show (((z : F.regularPart) : F.SpaceTime).time : ℝ) ∈ J from hzt ▸ hsJ⟩ :
      ↥{x : F.regularPart | (x.1.time : ℝ) ∈ J})
  have hez : (e zJ).val = z := congrArg Subtype.val (e.apply_symm_apply _)
  have hsurv : ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).SurvivesTo wJ s zJ :=
    (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ wJ zJ s).mpr
      (by rw [hez]; exact hz)
  have hlt := hh s ⟨by linarith [hs.1], hs.2⟩ wJ hwJ zJ hsurv
  have hK := regularPartHeatKernel_restrict_eq hJI hI hIl hJ hopen hleft x'' zJ.1
  have hzz : (F.restrictSpaceTimeEquiv hJI zJ.1).val =
      ((z : F.regularPart) : F.SpaceTime) := by
    rw [← restrictRegularPartHomeomorph_apply hJI hJ hopen hleft]
    exact congrArg Subtype.val hez
  change (F.restrict hJI).regularPartHeatKernel x'' zJ.1 < ε at hlt
  rw [hK, hzz] at hlt
  exact hlt

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Step (nd-A) -/

/-- **Step (nd-A) of (fw-nd), Theorem 15.69** (Bamler III, `Lem_tdrrm` (g), l.4752–4760, proof
l.4830–4844): if no point of an unscathed `P°(z; r/2, -r²/4, T)`, `r ≤ r̃(z)`, survives until
`t_d = 𝔱(z) + T < 0`, then `sup_{B(z, r/4)(t)} K(x''; ·) → 0` as `t ↗ t_d` for every `x''`
with `t_d < 𝔱(x'') < 0`. -/
theorem thm1569NoEarlyDeathDecay : Thm1569NoEarlyDeathDecayStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad r hr x hrL T hT0 hTr htd hUS hdie
    x'' hx''1 hx''2
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with ht_def
  set r' : ℝ := r / 2 with hr'_def
  have hr' : 0 < r' := by positivity
  have hr'r : r' < r := by linarith
  have hrL' : ENNReal.ofReal r' < Rad x.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr'r).trans_le hrL
  have hr2 : 0 < r' ^ 2 := pow_pos hr' 2
  set a : ℝ := t - r' ^ 2 - 1 with ha_def
  have hx0 : t < 0 := by linarith
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx0⟩
  -- the window as an open time restriction of `R.flow`
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  have hcJ := hSw.regularPartsCompatible' none
  -- the point `x` in the window, and a window family converging to it
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  have hTconv := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hTconv.eventually (eventually_gt_nhds hrL')
  let SJ := (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJ (hInw none) hcJ
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPart := ⟨X none, hxX⟩
  let e := restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJ hopen hleft
  have hex : (e xr).val = x := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply]
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = x.val
    rw [hX0]
    rfl
  have hxrt : ((xr.1.time : ℝ)) = t := hXt
  have hsurvJ :
      SJ.survivalTimes xr = S.survivalTimes x ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) := by
    have h : SJ.survivalTimes xr =
        S.survivalTimes (e xr).val ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :=
      survivalTimes_restrictRegularPart (F := R.flow) inter_subset_right hJ hopen hleft
        hI hIn (hInw none) hcompat hcJ xr
    rw [hex] at h
    exact h
  -- the centre survives on `(t - r'², t + T)` and dies at `t + T`
  have hIco : ∀ s : ℝ, t ≤ s → s < t + T → s ∈ S.survivalTimes x := fun s h1 h2 =>
    hUS.2 x (S.mem_sliceBall_self hr')
      ⟨⟨show t - r' ^ 2 < s by linarith, show s < t + T from h2⟩, hmem s (by linarith)⟩
  have hTS : t + T ∉ S.survivalTimes x := hdie x (mem_openParabolicNbhd_self hr' hr2 hT0)
  -- the finite-radius output at the height `T⁺`
  set Tp : ℝ := min (r' ^ 2) ((T - t) / 2) with hTp_def
  have hTpr : Tp ≤ r' ^ 2 := min_le_left _ _
  have hTpT : Tp ≤ (T - t) / 2 := min_le_right _ _
  have hTlTp : T < Tp := lt_min hTr (by linarith)
  have hTp : 0 < Tp := by linarith
  have hs4 : (t + T) / 4 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hJmem _ (by linarith) (by linarith)
  obtain ⟨T', hT', -, hU, hd⟩ := lem1516g_finite lem1516gRowGeometry hSw hInw one_pos
    (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a) ⟨0, fun _ => le_rfl⟩ X hXc hxX hr' hTp
    hTpr ⟨(t + T) / 4, hs4.1, by rw [hXt]; linarith⟩ hev
  -- `T' = T`
  have hT'eq : T' = T := by
    rcases lt_trichotomy T' T with hlt' | heq | hgt
    · exfalso
      obtain ⟨hdie', -⟩ := hd (by linarith) ⟨(t + T) / 4, hs4.1, by rw [hXt]; linarith⟩
      refine hdie' xr (mem_openParabolicNbhd_self hr' hr2 hT'.1) ?_
      change ((xr.1.time : ℝ)) + T' ∈ SJ.survivalTimes xr
      rw [hsurvJ, hxrt]
      exact ⟨hIco _ (by linarith [hT'.1]) (by linarith),
        hJmem _ (by linarith [hT'.1]) (by linarith)⟩
    · exact heq
    · exfalso
      have hTJ : t + T ∈ SJ.survivalTimes xr := hU.2 xr (SJ.mem_sliceBall_self hr')
        ⟨⟨by change (xr.1.time : ℝ) - r' ^ 2 < t + T; rw [hxrt]; linarith,
          by change t + T < (xr.1.time : ℝ) + T'; rw [hxrt]; linarith⟩,
          hJmem _ (by linarith) htd⟩
      rw [hsurvJ] at hTJ
      exact hTS hTJ.1
  obtain ⟨-, hvan⟩ := hd (by linarith) ⟨(t + T) / 4, hs4.1, by rw [hXt]; linarith⟩
  -- the kernel clause at `x''` on `B(x, r/4)`, transported to `ℛ`
  have hx''J : ((x''.time : ℝ)) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hJmem _ (by linarith) hx''2
  let x''w := (R.flow.restrictSpaceTimeEquiv (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).symm ⟨x'', hx''J⟩
  have hv := hvan (r / 4) (by linarith) x''w (by
    change ((X none).time : ℝ) + T' < (x''.time : ℝ)
    rw [hXt, hT'eq]; linarith)
  have hTeq : ((X none).time : ℝ) + T' = t + T := by rw [hXt, hT'eq]
  rw [hTeq] at hv
  have htr := thm1569_supTendstoZero_restrict_ball inter_subset_right hJ hopen hleft hI hIn hIl
    (hInw none) hcompat hcJ xr (by rw [hxrt]; linarith) (hJmem _ (by linarith) htd) x''w hv
  rw [hex] at htr
  exact htr

/-! ## Step (nd-C), split into two children -/

variable (E) in
/-- **Child (nd-C1) of (nd-C): the scaling identity along the two flow lines** (Bamler III,
(15.71), TeX l.5589, integrated as in l.5512–5519). In the setting of
`Thm1569NoEarlyDeathKernelStatement'`, with `γ` a flow line of `∂_𝔱 - ∇f` on `(σ - ε, t_d)`,
`σ < t_d < 0`: there are `x''` with `t_d < 𝔱(x'') < 0`, a regular `x̂`, `λ > 1` with
`σ - ε < λ t_d < 𝔱(x̂)`, `c > 0` and `δ₀ > 0` such that
`K(x̂; γ(λ t)) = c K(x''; γ(t))` for `t ∈ (t_d - δ₀, t_d)`.

*Why true.* Take `x'' ∈ ℛ_{t''}`, `t'' ∈ (t_d, 0)` (`ℛ_{t''}` has full `ν_{x₀;t''}`-measure,
so is nonempty). `X := τ(∂_𝔱 - ∇f)` (`τ = -𝔱`) scales `𝔱` by `e^{-s}` along its flow `Φ_s`, and
`Φ_s γ(t) = γ(e^{-s} t)`. Picard–Lindelöf in a chart at `x''` gives `Φ_s x''` for `s ∈ [s₀, 0]`,
`s₀ < 0` small, with `e^{-s₀} t_d > σ - ε`. (15.71) (`Thm1569KernelIdentity`) says
`d/ds K(Φ_s x''; Φ_s y) = (n/2) K(Φ_s x''; Φ_s y)` (chain rule in charts), so
`K(Φ_{s₀} x''; γ(e^{-s₀} t)) = e^{n s₀/2} K(x''; γ(t))`. Take `x̂ = Φ_{s₀} x''` (regular, at time
`e^{-s₀} t''`), `λ = e^{-s₀}`, `c = e^{n s₀/2}`, `δ₀` with `λ (t_d - δ₀) > σ - ε`.
Est. 200–260 lines (chart flow of `x''`, the chain rule, the linear ODE). -/
def Thm1569NoEarlyDeathScalingStatement' (n Δ : ℕ) : Prop :=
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
          ∃ x'' : R.flow.SpaceTime, td < x''.time ∧ (x''.time : ℝ) < 0 ∧
            ∃ xh ∈ R.flow.regularPart, ∃ l : ℝ, 1 < l ∧ σ - ε < l * td ∧
              l * td < (xh.time : ℝ) ∧ ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
                ∀ t ∈ Ioo (td - δ₀) td, R.flow.regularPartHeatKernel xh (γ (l * t)) =
                  c * R.flow.regularPartHeatKernel x'' (γ t)

variable (E) in
/-- **Child (nd-C2) of (nd-C): a positive lower bound for the kernel along a flow line near an
interior time** (strong maximum principle). In the setting of
`Thm1569NoEarlyDeathKernelStatement'`, with `γ` a flow line of `∂_𝔱 - ∇f` on `(σ - ε, t_d)`, a
regular `x̂` and `t₁ ∈ (σ - ε, t_d)` with `t₁ < 𝔱(x̂)`: `K(x̂; γ(t')) ≥ η > 0` for `t'` near `t₁`.

*Why true.* `γ(t₁) ∈ ℛ` at time `t₁ < 𝔱(x̂)`, so `K(x̂; γ(t₁)) > 0`
(`MetricFlowPair.regularPartHeatKernel_pos`, full support of the conjugate heat flow). `γ` is
continuous at `t₁` (its chart lift is differentiable, `Thm1569IsFlowLine`) and `K(x̂; ·)` is
continuous on `ℛ` below `𝔱(x̂)` (smooth in regular charts); take `η = K(x̂; γ(t₁))/2`.
Est. 60–100 lines. -/
def Thm1569NoEarlyDeathLowerBoundStatement' (n Δ : ℕ) : Prop :=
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
          ∀ xh ∈ R.flow.regularPart, ∀ t₁ ∈ Ioo (σ - ε) td, t₁ < (xh.time : ℝ) →
            ∃ η : ℝ, 0 < η ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
              ∀ t' ∈ Ioo (t₁ - δ₁) (t₁ + δ₁), η ≤ R.flow.regularPartHeatKernel xh (γ t')

/-- **(nd-C) over (nd-C1) and (nd-C2)** (Bamler III, l.5512–5519 with (15.71)). If
`K(x''; γ(t)) → 0` as `t ↗ t_d`, then `K(x̂; γ(λ t)) = c K(x''; γ(t)) → 0` as `λ t ↗ λ t_d`,
against the lower bound `K(x̂; γ(t')) ≥ η > 0` near the interior time `λ t_d`. -/
theorem thm1569NoEarlyDeathKernel'_of_children {n Δ : ℕ}
    (h1 : Thm1569NoEarlyDeathScalingStatement'.{u} E n Δ)
    (h2 : Thm1569NoEarlyDeathLowerBoundStatement'.{u} E n Δ) :
    Thm1569NoEarlyDeathKernelStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK σ td ε γ hε hσ htd hγ hdec
  obtain ⟨x'', hx1, hx2, xh, hxh, l, hl1, hl2, hl3, c, hc, δ₀, hδ₀, heq⟩ :=
    h1 hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK σ td ε γ hε hσ htd hγ
  have hl0 : 0 < l := by linarith
  have hltd : l * td < td := by nlinarith
  obtain ⟨η, hη, δ₁, hδ₁, hlow⟩ :=
    h2 hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK σ td ε γ hε hσ htd hγ xh hxh
      (l * td) ⟨hl2, hltd⟩ hl3
  obtain ⟨δ, hδ, hsmall⟩ := hdec x'' hx1 hx2 (η / c) (div_pos hη hc)
  set m : ℝ := min (min δ δ₀) (δ₁ / l) with hm_def
  have hm : 0 < m := lt_min (lt_min hδ hδ₀) (div_pos hδ₁ hl0)
  have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hmδ₀ : m ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hmδ₁ : l * m ≤ δ₁ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (min δ δ₀) (δ₁ / l)) hl0.le
    have he : l * (δ₁ / l) = δ₁ := by field_simp
    rw [← hm_def, he] at h
    exact h
  have hsm := hsmall (td - m / 2) ⟨by linarith, by linarith⟩
  have hlo := hlow (l * (td - m / 2)) ⟨by nlinarith, by nlinarith⟩
  rw [heq (td - m / 2) ⟨by linarith, by linarith⟩] at hlo
  have hlt : c * R.flow.regularPartHeatKernel x'' (γ (td - m / 2)) < η :=
    calc c * R.flow.regularPartHeatKernel x'' (γ (td - m / 2)) < c * (η / c) :=
          mul_lt_mul_of_pos_left hsm hc
      _ = η := by field_simp
  linarith

/-- **(nd-C2) proved**: `K(x̂; γ(t₁)) > 0` (`MetricFlowPair.regularPartHeatKernel_pos`), and
`t' ↦ K(x̂; γ(t'))` is continuous at `t₁` (`thm1569IsFlowLine_continuousAt`,
`continuousAt_regularPartHeatKernel`, `continuousAt_regularPartHeatKernel_of_dim_eq_zero`). -/
theorem thm1569NoEarlyDeathLowerBound' {n Δ : ℕ} :
    Thm1569NoEarlyDeathLowerBoundStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ _ W _ _ _ _ σ td ε γ _ _ _ hγ xh _ t₁ ht₁ ht₁x
  have hT : R.times = Iic 0 := hZ.2.1
  have hI : R.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hT] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  obtain ⟨hγt, hγr, -⟩ := hγ t₁ ht₁
  have hyx : ((γ t₁).time : ℝ) < xh.time := by rw [hγt]; exact ht₁x
  have hpos : 0 < R.flow.regularPartHeatKernel xh (γ t₁) :=
    R.regularPartHeatKernel_pos hI hIl hγr hyx
  have hcγ : ContinuousAt γ t₁ :=
    thm1569IsFlowLine_continuousAt hT hγ ht₁ (by linarith [ht₁.2])
  have hjoint : ContinuousAt
      (fun z : R.flow.SpaceTime × R.flow.SpaceTime => R.flow.regularPartHeatKernel z.1 z.2)
      (xh, γ t₁) := by
    obtain ⟨c, hcN, q, hq⟩ := hγr
    have hloc : R.flow.HasLocalDimension (γ t₁) c.dim := ⟨c, rfl, hcN, q, hq⟩
    rcases Nat.eq_zero_or_pos c.dim with h0 | hpos'
    · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl (h0 ▸ hloc) hyx
    · exact continuousAt_regularPartHeatKernel hI hIl hpos' hloc hyx
  have hc : ContinuousAt (fun t => R.flow.regularPartHeatKernel xh (γ t)) t₁ :=
    hjoint.comp (f := fun t => (xh, γ t)) (continuousAt_const.prodMk hcγ)
  have hev : ∀ᶠ t' in 𝓝 t₁, R.flow.regularPartHeatKernel xh (γ t₁) / 2 <
      R.flow.regularPartHeatKernel xh (γ t') :=
    hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨R.flow.regularPartHeatKernel xh (γ t₁) / 2, by positivity, δ₁, hδ₁,
    fun t' ht' => (hball ?_).le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht'.1, ht'.2]

/-- **(nd-C) over the single child (nd-C1)**. -/
theorem thm1569NoEarlyDeathKernel'_of_scaling {n Δ : ℕ}
    (h1 : Thm1569NoEarlyDeathScalingStatement'.{u} E n Δ) :
    Thm1569NoEarlyDeathKernelStatement'.{u} E n Δ :=
  thm1569NoEarlyDeathKernel'_of_children h1 thm1569NoEarlyDeathLowerBound'

end RicciFlow.Bamler.Structure
