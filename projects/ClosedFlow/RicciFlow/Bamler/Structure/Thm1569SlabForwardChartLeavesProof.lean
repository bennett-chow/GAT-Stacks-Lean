/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusForwardChartProof
import RicciFlow.Bamler.Structure.Thm1569SlabChartCurvatureBoundProof
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusChartBoundChildrenProof
import RicciFlow.Bamler.Structure.Thm1560SharpThm924Proof

/-! # Theorem 15.69, the leaves (fc-k) and (fc-g) of (fw-ch) (J703)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a), (g) (TeX l.4743–4760,
proof of (g) l.4830–4844 via Bamler II Theorem 9.24), (15.70) (l.5585–5586).

* (fc-k) `Thm1569SlabChartForwardCurvatureBoundStatement'` is proved
  (`thm1569SlabChartForwardCurvatureBound'`) over the proved step (fc-k-i)
  `Thm1569SlabRadiusFiniteRmDeathStatement'`: the curvature clause of Theorem 9.24 at a radius
  `r < r̃(x)` TOGETHER with its death clause (a copy of `thm1569SlabRadiusFiniteRmBound'` keeping
  the death output of `thm924`, transferred by `sharp924_death_of_restrict`). In the glue, the
  window keeps `z` alive up to `𝔱(z) + T₀`, so `T* ≥ δ₁ = min(T₀/2, r²/8)`.
* (fc-g) `Thm1569ChartPotentialForwardGradientBoundStatement'` is proved
  (`thm1569ChartPotentialForwardGradientBound'`): the proof of (a3) with the monotonicity step
  replaced by Grönwall for `h(σ) = f(q, σ) - W`, `h' = |∇f|² ≤ 2h/(-b)`.
* Hence (fw-ch) `thm1569SlabRadiusForwardChartOfWindow'` is closed, and (ER-fwd) rests on (fw-nd)
  only (`thm1569SlabRadiusForwardExistence'_of_noEarlyDeath'`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (fc-k-i): Theorem 9.24 with the curvature and the death clause -/

variable (E) in
/-- **Step (fc-k-i): the curvature AND death clauses of Theorem 9.24 at a radius `r < r̃(x)`**
(Bamler III, proof of `Lem_tdrrm` (g), l.4830–4844; Bamler II Theorem 9.24), read in `ℛ`. At a
regular `x` with `𝔱(x) < 0` and `0 < r < r̃(x)` there is `T > 0` with `|Rm| ≤ r⁻²` on
`P°(x; r, -r², T)` and, if `T < min(r², -𝔱(x))/2`, no point of `P°(x; r, -r², T)` survives until
`𝔱(x) + T`. Proved below (`thm1569SlabRadiusFiniteRmDeath'`). -/
def Thm1569SlabRadiusFiniteRmDeathStatement' : Prop :=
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
      ∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
        ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Rad x.val →
        ∃ T : ℝ, 0 < T ∧
          (thm1560Spacetime R.flow hI hIn hcompat).RmBoundedOn
            ((thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd x r (r ^ 2) T)
            (r ^ 2)⁻¹ ∧
          (T < min (r ^ 2) (-(thm1560Spacetime R.flow hI hIn hcompat).time x) / 2 →
            ∀ y ∈ (thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd x r (r ^ 2) T,
              (thm1560Spacetime R.flow hI hIn hcompat).time x + T ∉
                (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y)

open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.RicciFlowSpacetime in
/-- **(fc-k-i) proved**: the proof of `thm1569SlabRadiusFiniteRmBound'`, keeping the death
clause (a) of `thm924` at the height `m/2`, `m = min(r², -𝔱(x))`; the guard holds since
`𝔱(x) + T ≤ 𝔱(x)/2 < 0`, and the death passes to `ℛ` by `sharp924_death_of_restrict`. -/
theorem thm1569SlabRadiusFiniteRmDeath' : Thm1569SlabRadiusFiniteRmDeathStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx r hr hrL
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := S.time x with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set a : ℝ := t - r ^ 2 - 1 with ha_def
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx⟩
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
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
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  have hT := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hT.eventually (eventually_gt_nhds hrL)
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
  set m : ℝ := min (r ^ 2) (-t) with hm_def
  have hm : 0 < m := lt_min hr2 (by linarith)
  have hmr : m ≤ r ^ 2 := min_le_left _ _
  have hmt : m ≤ -t := min_le_right _ _
  obtain ⟨c, hc, hP⟩ := lem1516gRowGeometryRm' _ _ _ hSw hInw _ _ one_pos
    (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a) ⟨0, fun _ => le_rfl⟩ X hXc r (m / 2) hr
    (by linarith) (by linarith)
    ⟨t + 3 * m / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩ hev
  have hext : extend (P := limitRowWindow Z (φ ∘ ψ) R N a) (X none) (fun n => X (some n)) = X := by
    funext o
    cases o <;> rfl
  have hconv := hXc
  rw [← hext] at hconv
  obtain ⟨-, h', T', hT', -, -, hRmw, hd⟩ := thm924 hSw hSw.ordConnected_times hInw
    hSw.regularPartsCompatible' (X none) (fun n => X (some n)) hconv
    ⟨t + 3 * m / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩
    r (r ^ 2) (m / 2) (r ^ 2)⁻¹ c hr hr2 (by linarith) hc hP
  have hwin : ∀ s ∈ R.times, (xr.1.time : ℝ) - r ^ 2 < s →
      s < (xr.1.time : ℝ) + T' → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times := by
    intro s _ h1 h2
    rw [hxrt] at h1 h2
    exact hJmem s (by linarith) (by linarith [hT'.2])
  have hR := (rmBoundedOn_restrictRegularPart_iff inter_subset_right hJ hopen hleft hI hIn
    (hInw none) hcompat hcJ _ _).mp hRmw
  have himg := extendedOpenParabolicNbhd_restrictRegularPart_image_of_window inter_subset_right
    hJ hopen hleft hI hIn (hInw none) hcompat hcJ xr (ENNReal.ofReal r) T'
    (sharp924_window_ofReal inter_subset_right xr hr hwin)
  refine ⟨T', hT'.1, ?_, fun hlt' => ?_⟩
  · rw [← hex, ← S.extendedOpenParabolicNbhd_ofReal _ hr T', ← himg,
      extendedOpenParabolicNbhd_ofReal _ _ hr T']
    exact hR
  · obtain ⟨hdie, -⟩ := hd hlt'
      ⟨(t + T') / 2, (hJmem _ (by linarith [hT'.1]) (by linarith)).1, by
        rw [hXt]; linarith⟩
    have hdie' := sharp924_death_of_restrict inter_subset_right hJ hopen hleft hI hIn
      (hInw none) hcompat hcJ xr hr hwin
      (by rw [hxrt]; exact hJmem _ (by linarith [hT'.1]) (by linarith)) hdie
    rw [hex, hxrt] at hdie'
    exact hdie'

/-! ## (fc-k): glue -/

/-- **(fc-k) over (fc-k-i)**: `Λ = (3r/4)⁻²`. If `T < δ₁ = min(T₀/2, r²/8)`, then
`T < min((3r/4)², -𝔱(z))/2`, so `z ∈ P°(z; 3r/4, -(3r/4)², T)` dies at `𝔱(z) + T`; but the window
keeps `z` alive on `(𝔱(z) - r²/4, 𝔱(z) + T₀)`. So `T ≥ δ₁`, and the chart point `c(q, s)` lies in
`P°(z; 3r/4, -(3r/4)², T)` as in `thm1569SlabChartCurvatureBound'_of_children`. -/
theorem thm1569SlabChartForwardCurvatureBound'_of_children {n Δ : ℕ}
    (hA : Thm1569SlabRadiusFiniteRmDeathStatement'.{u} E) :
    Thm1569SlabChartForwardCurvatureBoundStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z hlim φ R C hZ _ hI hIn hcompat ψ Rad hRad r hr
  refine ⟨((3 * r / 4) ^ 2)⁻¹, fun z hzr T₀ hT₀ hzT hU c p _ hint hp s hs q hq => ?_⟩
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr' : 0 < 3 * r / 4 := by positivity
  have hxt : S.time z = t := rfl
  have ht0 : S.time z < 0 := by rw [hxt]; linarith
  have hr'L : ENNReal.ofReal (3 * r / 4) < Rad z.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hzr
  obtain ⟨T, hT0, hRm, hdeath⟩ := hA Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad z ht0
    (3 * r / 4) hr' hr'L
  set δ₁ : ℝ := min (T₀ / 2) (r ^ 2 / 8) with hδ₁
  have hδ₁T : δ₁ ≤ T₀ / 2 := min_le_left _ _
  have hδ₁r : δ₁ ≤ r ^ 2 / 8 := min_le_right _ _
  -- `T ≥ δ₁`: otherwise `z` dies at `𝔱(z) + T`
  have hTδ : δ₁ ≤ T := by
    by_contra hlt
    push Not at hlt
    have hm : δ₁ ≤ min ((3 * r / 4) ^ 2) (-S.time z) / 2 := by
      have h1 : 2 * δ₁ ≤ (3 * r / 4) ^ 2 := by nlinarith
      have h2 : 2 * δ₁ ≤ -S.time z := by rw [hxt]; linarith
      have := le_min h1 h2
      linarith
    have hz : z ∈ S.openParabolicNbhd z (3 * r / 4) ((3 * r / 4) ^ 2) T := by
      have hp2 : 0 < (3 * r / 4) ^ 2 := pow_pos hr' 2
      refine ⟨S.mem_parabolicNbhd.2 ⟨z, S.mem_sliceBall_self hr', S.time z,
        ⟨by linarith, by linarith⟩, S.survivesTo_self z⟩, ?_⟩
      rw [mem_ofPred_eq]
      exact ⟨by linarith, by linarith⟩
    refine hdeath (by linarith) z hz ?_
    refine hU.2 z (S.mem_sliceBall_self (by positivity)) ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [sq_nonneg (r / 2)]
    · linarith
    · have h0 : ∀ u : ℝ, u ≤ 0 → u ∈ R.times := fun u h => by rw [hZ.2.1]; exact h
      exact h0 _ (by rw [hxt]; linarith)
  -- the chart, restricted to its open times, is an atlas chart of `ℛ`
  set c' := c.toRegularPartChart with hc'_def
  have hφ : c' ∈ S.atlas := ⟨c, rfl⟩
  have hopen : ∀ u ∈ Ico t (t + δ₁), u ∈ c'.times := fun u hu =>
    ⟨interior_subset (hint hu),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint hu))⟩
  have hδ₁0 : 0 < δ₁ := by linarith [hs.1, hs.2]
  have htc : t ∈ c'.times := hopen t ⟨le_rfl, by linarith⟩
  have hsc : s ∈ c'.times := hopen s hs
  have hpx : c' (p, ⟨t, htc⟩) = z := Subtype.ext (hp htc.1)
  have hyt : S.time (c' (q, ⟨t, htc⟩)) = t := S.time_chart_apply _ _
  have hzt : S.time (c' (q, ⟨s, hsc⟩)) = s := S.time_chart_apply _ _
  refine hRm c' hφ (q, ⟨s, hsc⟩) ⟨?_, ?_⟩
  · rw [S.mem_parabolicNbhd]
    refine ⟨c' (q, ⟨t, htc⟩), ⟨hyt.trans hxt.symm, ?_⟩, s,
      ⟨by rw [hxt]; nlinarith [hs.1], by rw [hxt]; linarith [hs.2]⟩,
      RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ q htc hsc⟩
    calc S.sliceEDist (S.time z) z (c' (q, ⟨t, htc⟩))
        = S.sliceEDist t (c' (p, ⟨t, htc⟩)) (c' (q, ⟨t, htc⟩)) := by rw [hpx, hxt]
      _ ≤ riemannianEDistOf (c'.metric t) p q := S.sliceEDist_le hφ p q ⟨t, htc⟩ rfl
      _ < ENNReal.ofReal (r / 4) := hq
      _ ≤ ENNReal.ofReal (3 * r / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [mem_ofPred_eq, hzt, hxt]
    exact ⟨by nlinarith [hs.1], by linarith [hs.2]⟩

/-- **(fc-k) `Thm1569SlabChartForwardCurvatureBoundStatement'`, proved**. -/
theorem thm1569SlabChartForwardCurvatureBound' {n Δ : ℕ} :
    Thm1569SlabChartForwardCurvatureBoundStatement'.{u} E n Δ :=
  thm1569SlabChartForwardCurvatureBound'_of_children thm1569SlabRadiusFiniteRmDeath'

/-! ## (fc-g): the forward speed bound for `∇f` -/

/-- **(fc-g) `Thm1569ChartPotentialForwardGradientBoundStatement'`, proved**. The spatial step of
(a3) at time `t` (`riemannianSqrtPotentialLipschitz`) gives `f(q, t) - W ≤ S²`,
`S = √(F₀ - W)₊ + ρ/(2√(-b))`. Forward in time, `h(σ) = f(q, σ) - W ≥ 0` has
`h' = |∇f|² ≤ h/(-σ) ≤ 2h/(-b)` (`thm1569PotentialTimeDeriv`, `thm1569PotentialGradientSqBound'`,
`-σ ≥ -b/2`), so Grönwall gives `h(s) ≤ e·h(t) ≤ 3S²` and `|∇f|²_{g_s} ≤ 6S²/(-b)`;
`V = 3S/√(-b) + 1`. -/
theorem thm1569ChartPotentialForwardGradientBound' {n Δ : ℕ} :
    Thm1569ChartPotentialForwardGradientBoundStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc _hKI _hI _hIn _hcompat
    ρ δ₀ hρ hδ₀ a b F₀ hb hδb
  have hT : R.times = Iic 0 := hZ.2.1
  have hb0 : 0 < -b := by linarith
  have hsb : 0 < Real.sqrt (-b) := Real.sqrt_pos.2 hb0
  have hS0 : 0 ≤ Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) := by positivity
  refine ⟨3 * (Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b))) / Real.sqrt (-b) + 1,
    by positivity, ?_⟩
  intro c p t _hat htb hwin hF s hs q hq
  set S : ℝ := Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) with hSdef
  have ht0 : t < 0 := by linarith
  have htI : t ∈ interior c.times := hwin ⟨le_rfl, by linarith⟩
  have hsI : s ∈ interior c.times := hwin hs
  have hsb2 : -b / 2 ≤ -s := by linarith [hs.2]
  have hs0 : s < 0 := by linarith
  -- `τ|∇f|² ≤ f - W` at every negative interior chart time
  have hGS := fun (u : ℝ) (hu : u ∈ interior c.times) (hu0 : u < 0) (y : c.Carrier) =>
    thm1569PotentialGradientSqBound' (E := E) lem222ScalarNonneg hn hCS h3Δ Y Z hlim φ R C hZ hWS
      x₀ hx₀ W hCB hsol hsc c u hu hu0 y
  have hdim : c.dim = n :=
    (lem222_regularChart_dim_and_scalar_nonneg hlim hZ c (interior_subset hsI) hs0 p).1.trans hn
  -- spatial bound at time `t`
  have hftsm := thm1569_potential_slice_contMDiff hT n x₀ c htI (by rw [hx₀]; exact ht0)
  have hL' := riemannianSqrtPotentialLipschitz c.dim c.Carrier (c.metric t) _ hftsm (-t) W
    (by linarith) (fun y => hGS t htI ht0 y) q p
  rw [RicciFlow.Analysis.Heat.SmoothKernel.riemannianEDistOf_comm_local] at hL'
  have hFp := hF (interior_subset htI)
  have hst0 : 0 < Real.sqrt (-t) := Real.sqrt_pos.2 (by linarith)
  have hlt : 2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
      2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W)
        + ρ := by
    have h1 := hL'.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hq)
    rw [← ENNReal.ofReal_add (by positivity) hρ.le] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  have hFq0 := (mul_nonneg (by linarith : (0 : ℝ) ≤ -t)
    (metric_inner_self_nonneg _ _ _)).trans (hGS t htI ht0 q)
  have hsqp : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) ≤
      Real.sqrt (max (F₀ - W) 0) :=
    Real.sqrt_le_sqrt (le_max_of_le_left (by linarith))
  have hρt : ρ / (2 * Real.sqrt (-t)) ≤ ρ / (2 * Real.sqrt (-b)) :=
    div_le_div_of_nonneg_left hρ.le (by positivity) (by gcongr)
  have hsq : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) ≤ S := by
    have h2 : Real.sqrt
        (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
        Real.sqrt
          (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) +
          ρ / (2 * Real.sqrt (-t)) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hFqS : thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W ≤
      S ^ 2 := by
    rw [← Real.sq_sqrt (sub_nonneg.2 (sub_nonneg.1 hFq0))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  -- forward Grönwall for `h(σ) = f(q, σ) - W` on `[t, s]`
  have hIcc : ∀ u ∈ Icc t s, u ∈ interior c.times := fun u hu =>
    hwin ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩
  have hcvu : ∀ u (hu : u ∈ c.times), c.chartValue (thm1569Potential R.flow n x₀) u =
      fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨u, hu⟩)) := fun u hu =>
    funext fun y => c.chartValue_of_mem _ hu y
  have hD : ∀ u ∈ Icc t s, HasDerivAt
      (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q - W)
      ((c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)) u := by
    intro u hu
    rw [hcvu u (interior_subset (hIcc u hu))]
    exact (thm1569PotentialTimeDeriv n R hT x₀ hx₀ hsol c hdim u (hIcc u hu)
      (by linarith [hu.2]) q).sub_const W
  have hbound : ∀ u ∈ Icc t s,
      (c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q) ≤
      2 / (-b) * (c.chartValue (thm1569Potential R.flow n x₀) u q - W) := by
    intro u hu
    have huI := hIcc u hu
    have hu0 : u < 0 := by linarith [hu.2]
    have hub : -b / 2 ≤ -u := by linarith [hu.2]
    rw [hcvu u (interior_subset huI)]
    beta_reduce
    have hG := hGS u huI hu0 q
    have hG0 := metric_inner_self_nonneg (c.metric u) q (gradientFun (c.metric u)
      (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨u, interior_subset huI⟩))) q)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_right hub hG0]
  have hgr := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q - W)
    (f' := fun u => (c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q))
    (δ := c.chartValue (thm1569Potential R.flow n x₀) t q - W) (K := 2 / (-b)) (ε := 0)
    (fun u hu => (hD u hu).continuousAt.continuousWithinAt) ?_ le_rfl
    (fun u hu => by rw [add_zero]; exact hbound u (Ico_subset_Icc_self hu))
    s (right_mem_Icc.2 hs.1)
  swap
  · intro u hu r hr
    simpa only [slope_def_module, smul_eq_mul] using
      (hD u (Ico_subset_Icc_self hu)).hasDerivWithinAt.liminf_right_slope_le hr
  rw [gronwallBound_ε0] at hgr
  have hexp : Real.exp (2 / (-b) * (s - t)) ≤ 3 := by
    have h1 : 2 / (-b) * (s - t) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hb0]
      linarith [hs.2]
    calc Real.exp (2 / (-b) * (s - t)) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [c.chartValue_of_mem _ (interior_subset htI)] at hgr
  have ht0' : 0 ≤ thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W :=
    hFq0
  have hhs : c.chartValue (thm1569Potential R.flow n x₀) s q - W ≤ 3 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hexp ht0'
    linarith
  -- the gradient at time `s`
  rw [hcvu s (interior_subset hsI)] at hhs ⊢
  beta_reduce at hhs
  have hGs := hGS s hsI hs0 q
  have hG0 := metric_inner_self_nonneg (c.metric s) q (gradientFun (c.metric s)
    (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
  have hbG : -b * (c.metric s).inner q
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      ≤ 9 * S ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsb2 hG0, sq_nonneg S]
  have hSn : 0 ≤ 3 * S / Real.sqrt (-b) := by positivity
  calc _ ≤ 9 * S ^ 2 / (-b) := by
        rw [le_div_iff₀ hb0]
        linarith
    _ = (3 * S / Real.sqrt (-b)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hb0.le]
        ring
    _ ≤ (3 * S / Real.sqrt (-b) + 1) ^ 2 := by nlinarith

/-! ## Closures -/

/-- **(fw-ch) `Thm1569SlabRadiusForwardChartOfWindowStatement'`, proved**, over the proved (fc-k)
and (fc-g). -/
theorem thm1569SlabRadiusForwardChartOfWindow' {n Δ : ℕ} :
    Thm1569SlabRadiusForwardChartOfWindowStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardChartOfWindow'_of_children thm1569SlabChartForwardCurvatureBound'
    thm1569ChartPotentialForwardGradientBound'

/-- **(ER-fwd) over (fw-nd) alone**: (fw-b), (fc-k) and (fc-g) are proved. -/
theorem thm1569SlabRadiusForwardExistence'_of_noEarlyDeath' {n Δ : ℕ}
    (hnd : Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardExistence'_of_fwChildren hnd thm1569SlabChartForwardCurvatureBound'
    thm1569ChartPotentialForwardGradientBound'

end RicciFlow.Bamler.Structure
