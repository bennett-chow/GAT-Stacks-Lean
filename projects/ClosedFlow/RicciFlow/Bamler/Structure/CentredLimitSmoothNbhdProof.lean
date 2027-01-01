/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalStatement
import RicciFlow.Bamler.Structure.CentredLimitHalfRadiusSmoothNbhdProof

/-! # General 7a-5a, Theorem 9.58 at every radius `r' < r` in `R|J`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7142; Bamler II `SYNConvParabNbhd`
(Theorem 9.58 = journal Theorem 9.24, `thm924`).

`centredLimitSmoothNbhd` proves `CentredLimitSmoothNbhdStatement`
(`CentredLimitForwardSurvivalStatement.lean`) for every radius `r > 0`, base time `t₀` and upper
end `b`, `t₀ < b ≤ t₀ + r²`, on `J = (t₀ - r², b)`. It is the proof of
`centredLimitHalfRadiusSmoothNbhd` with the parameters freed:

1. the window family of the row points on the window `(a, 0)`, `a = t₀ - r² - 1`
   (`limitRowAlongWindowFamilyAt`, the proof of `limitRowAlongWindowFamily'` at a free lower end);
2. the window row radius at shifted time `t₀` is `≥ r_Rm(xᵢ, zᵢ + 1/2 + t₀) ≥ r`
   (`CentredPastRows.curvatureRadius_le_limitRow_shift`,
   `LimitRow.curvatureRadius_le_pstarSolution`);
3. `thm924` over `lem1516gRowGeometry` (`lem1516g_finite_regular`) at radius `r'` and upper time
   `Tp = min(r'², b - t₀)`, transferred window → `R` → `R|J`;
4. `R.times = Iic 0` forces `b ≤ 0`. When `t₀ + Tp < 0`, step 3 applies at `Tp` directly. Otherwise
   `b = 0` and `Tp = -t₀`; step 3 applies at every `Tp' < -t₀`, and either some application
   returns a death time `< Tp'`, or all return `Tp'` and the unscathed neighbourhoods exhaust
   `P°(x; r', -r'², -t₀)` (`isOpenUnscathed_of_forall_lt`).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif` (beyond `thm924`'s private `UnifRStar`), Nash
transfer, `ℛ = ℛ*`, `Box210NullEvery`, `CentredPastRadiusFloor`, `WindowCurvatureBound`,
`Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Unscathedness is closed under increasing unions in the upper time -/

/-- If `P°(x; D, -T⁻, T')` is unscathed for every `T' ∈ (T₁, T)`, then so is
`P°(x; D, -T⁻, T)`: the survival window `(t - T⁻, t + T)` is the union of the smaller ones. -/
theorem isOpenUnscathed_of_forall_lt {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜) {D Tm T₁ T : ℝ} (hT : T₁ < T)
    (h : ∀ T' ∈ Ioo T₁ T, 𝓢.IsOpenUnscathed x D Tm T') : 𝓢.IsOpenUnscathed x D Tm T := by
  refine ⟨(h ((T₁ + T) / 2) ⟨by linarith, by linarith⟩).1, fun y hy s hs => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
  have hm : T₁ < max ((T₁ + T) / 2) ((s - 𝓢.time x + T) / 2) :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM : max ((T₁ + T) / 2) ((s - 𝓢.time x + T) / 2) < T :=
    max_lt (by linarith) (by linarith)
  have hs3 : s < 𝓢.time x + max ((T₁ + T) / 2) ((s - 𝓢.time x + T) / 2) := by
    have := le_max_right ((T₁ + T) / 2) ((s - 𝓢.time x + T) / 2)
    linarith
  exact (h _ ⟨hm, hM⟩).2 y hy ⟨⟨hs1, hs3⟩, hsI⟩

/-! ## The window family at a free lower end -/

/-- **The window family of converging row points on a window `(a, 0)`**, `a < t(p)` (the proof of
`limitRowAlongWindowFamily'`, whose window is `(t(p) - 1, 0)`). -/
theorem limitRowAlongWindowFamilyAt [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (κ j))).M) (p : R.flow.SpaceTime) (a : ℝ)
    (ha : a < (p.time : ℝ)) (hp0 : (p.time : ℝ) < 0)
    (hconv : LimitRowAlongPointsConverge C κ τ x p) :
    ∃ M : ℕ, (∀ j, (Z (φ (κ (j + M)))).shiftStart < a) ∧
      Setting (limitRowWindow Z (φ ∘ κ) R M a)
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) ∧
      ∃ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime,
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = p ∧
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time)
          (fun o => (X o).point) (∅ ∩ Ioo a 0) ∧
        ∀ k, ((X (some k)).time : ℝ) = τ (k + M) ∧
          ((X (some k)).point.val : (Z (φ (κ (k + M)))).M) = x (k + M) := by
  obtain ⟨xs, hxs, hc⟩ := hconv
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  have hxt : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hc.1
  have hτ : Tendsto τ atTop (𝓝 (p.time : ℝ)) := hxt.congr fun n => (hxs n).1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hτ.eventually (Ioo_mem_nhds (by linarith : a < (p.time : ℝ)) hp0))
  obtain ⟨hlt, hS⟩ := hN (max N N₂) (le_max_left _ _)
  refine ⟨max N N₂, hlt, hS, ?_⟩
  set M := max N N₂ with hM
  have hσ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  have h1 := hc.comp_strictMono hσ
  have htW : ∀ o : Option ℕ, (((MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time : ℝ)) ∈
      Ioo a 0 := by
    intro o
    cases o with
    | none =>
      change (p.time : ℝ) ∈ Ioo a 0
      exact ⟨ha, hp0⟩
    | some k =>
      change ((xs (k + M)).time : ℝ) ∈ Ioo a 0
      rw [(hxs (k + M)).1]
      exact hN₂ _ (le_trans (le_max_right N N₂) (Nat.le_add_left _ _))
  have h2 := restrictCorrespondence_pointConvergesWithin_of_mem
    (fun o => limitRowFamily Z φ R ((o.map (· + M)).map κ)) _ (Ioo a 0) _ htW _ ∅ h1
  let G : Option ℕ → Option ℕ := fun o => Option.map κ (Option.map (· + M) o)
  let Xb : ∀ o, ((limitRowFamily Z φ R (G o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    ⟨⟨((MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time : ℝ),
      ⟨⟨(limitRowFamily Z φ R (G o)).subset (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time.2, htW o⟩,
        (MetricFlow.SmoothConvergence.extend
          (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).time.2⟩⟩,
      (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs (o.map (· + M))).point⟩
  have h3 : (restrictIndexedCorrespondence (fun o => limitRowFamily Z φ R (G o)) (C.reindex G)
      (Ioo a 0)).PointConvergesWithin (fun o => (Xb o).time) (fun o => (Xb o).point)
      (∅ ∩ Ioo a 0) := h2
  let X₁ : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => Xb none
    | some k => Xb (some k)
  have hX₁ : HEq X₁ Xb := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h4 := lrsv_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ) (Option.map (· + M)) G rfl
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hX₁ h3
  exact ⟨X₁, rfl, h4, fun k => (hxs (k + M))⟩

/-! ## The row radius at a general shifted time -/

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  [NeZero (Module.finrank ℝ E)]

/-- **The row radius dominates the source radius at row time `zᵢ + 1/2 + t₀`** (shifted time
`t₀`; `curvatureRadius_le_limitRow` is `t₀ = -1/2`). -/
theorem curvatureRadius_le_limitRow_shift (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) (q : (X i).data.M) (t₀ : ℝ) :
    curvatureRadius (X i).data.S q ((z i).time + 1 / 2 + t₀) ≤
      curvatureRadius (h.limitRow Y hent i).S q ((h.limitRow Y hent i).T + t₀) := by
  have hT0 : (h.limitRow Y hent i).T + -(1 / 2) = (z i).time := by
    rw [← sub_eq_add_neg]
    exact add_sub_cancel_right _ _
  have hT : (h.limitRow Y hent i).T + t₀ = (z i).time + 1 / 2 + t₀ := by linarith
  rw [hT]
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro s hs
  exact (X i).domain.regular_subset (h.slab i hs)

end CentredPastRows

/-! ## The theorem -/

/-- **General 7a-5a, proved** (Bamler III line 7142; Bamler II Theorem 9.58): Theorem 9.58 at
every radius `r' < r` in `R|J`, `J = (t₀ - r², b)`. -/
theorem centredLimitSmoothNbhd : CentredLimitSmoothNbhdStatement.{u} E := by
  intro _ _ r t₀ b hr htb hbr A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ
    hcompat
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hxt : (x.time : ℝ) = t₀ := centredLimitPointsConverge_time hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- `R.times = Iic 0` forces `b ≤ 0`
  have hb0 : b ≤ 0 := by
    refine not_lt.mp fun hb => ?_
    have h1 : t₀ - r ^ 2 < max (b / 2) ((t₀ + b) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : max (b / 2) ((t₀ + b) / 2) < b := max_lt (by linarith) (by linarith)
    have h3 := hJ ⟨h1, h2⟩
    rw [hR] at h3
    have h4 : 0 < max (b / 2) ((t₀ + b) / 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact absurd (show max (b / 2) ((t₀ + b) / 2) ≤ 0 from h3) (not_le.mpr h4)
  have ht0 : t₀ < 0 := lt_of_lt_of_le htb hb0
  have hp0 : (x.time : ℝ) < 0 := by rw [hxt]; exact ht0
  have ha : t₀ - r ^ 2 - 1 < (x.time : ℝ) := by rw [hxt]; linarith
  have hp : LimitRowAlongPointsConverge C σ (fun _ => t₀) xs x := hx
  obtain ⟨M, -, hSw, Xw, hX0, hXc, hXk⟩ := limitRowAlongWindowFamilyAt Y (h.limitRow Y hent)
    htol φ R C hlim σ hσ (fun _ => t₀) xs x (t₀ - r ^ 2 - 1) ha hp0 hp
  have hXt : ((Xw none).time : ℝ) = t₀ :=
    (congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hX0).trans hxt
  have hInw : ∀ o,
      (limitRowWindow (h.limitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1) o).times.Nontrivial :=
    fun o => hSw.nontrivial_times o ⟨(Xw o).time, (Xw o).time.2⟩
  -- the row radius along the window family
  have hev : ∀ r' : ℝ, r' < r → ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1) k).radius
        (Xw (some k)) := by
    intro r' hr'
    refine Eventually.of_forall fun k => ?_
    have h1 := (hrad (k + M)).trans
      (h.curvatureRadius_le_limitRow_shift Y hent _ (xs (k + M)) t₀)
    have h2 := h1.trans ((h.limitRow Y hent (φ (σ (k + M)))).curvatureRadius_le_pstarSolution
      (xs (k + M)) t₀)
    have e1 : ((Xw (some k)).time : ℝ) = t₀ := (hXk k).1
    have e2 : ((Xw (some k)).point.val : (h.limitRow Y hent (φ (σ (k + M)))).M) = xs (k + M) :=
      (hXk k).2
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr') ?_
    change ENNReal.ofReal r ≤ curvatureRadius
      (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution (Xw (some k)).point.val
      ((Xw (some k)).time : ℝ)
    exact le_of_le_of_eq h2 (congrArg₂ (fun (q : (h.limitRow Y hent (φ (σ (k + M)))).M)
      (t : ℝ) => curvatureRadius (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution q t)
      e2 e1).symm
  -- the window as an open time restriction of `R`
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, by norm_num [mem_Iic], 0, by norm_num [mem_Iic], by norm_num⟩
  have hc : ∀ c d : R.flow.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hJw : ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, t₀ - r ^ 2 - 1 < s → s < 0 →
      s ∈ (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | t₀ - r ^ 2 - 1 < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : t₀ - r ^ 2 - 1 < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJw t
      ⟨⟨((t₀ - r ^ 2 - 1) + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show ((t₀ - r ^ 2 - 1) + t) / 2 < (t : ℝ) by linarith⟩
  have hcJw := hSw.regularPartsCompatible' none
  -- the open window `J` as an open time restriction of `R`
  have hopenJ : IsOpen (Subtype.val ⁻¹' Ioo (t₀ - r ^ 2) b : Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleftJ : ∀ t : Ioo (t₀ - r ^ 2) b, IsLeftAccumulationTime (Ioo (t₀ - r ^ 2) b) t := by
    intro t
    have h1 : t₀ - r ^ 2 < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨((t₀ - r ^ 2) + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show ((t₀ - r ^ 2) + t) / 2 < (t : ℝ) by linarith
  -- a later window time
  have hsTop : ∀ T : ℝ, 0 < T → t₀ + T < 0 →
      ∃ s ∈ Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0, ((Xw none).time : ℝ) + T < s := by
    intro T hT0 hT
    refine ⟨(t₀ + T) / 2, (hJmem _ (by linarith) (by linarith)).1, ?_⟩
    rw [hXt]
    linarith
  -- regularity of `x`, from Theorem 9.24 at radius `r/2`
  obtain ⟨hreg0, -⟩ := lem1516g_finite_regular hSw hInw one_pos
    (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1))
    ⟨0, fun _ => le_rfl⟩ Xw hXc
    (r := r / 2) (Tp := min ((r / 2) ^ 2) (-t₀ / 2)) (by positivity)
    (lt_min (by positivity) (by linarith)) (min_le_left _ _)
    (hsTop _ (lt_min (by positivity) (by linarith))
      (by linarith [min_le_right ((r / 2) ^ 2) (-t₀ / 2)]))
    (hev _ (by linarith))
  have hxreg : x ∈ R.flow.regularPart := by
    have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJw hopen hleft
      (Xw none)).mp hreg0
    rw [← hX0]
    exact h
  have hxJ : (x.time : ℝ) ∈ Ioo (t₀ - r ^ 2) b := by rw [hxt]; exact ⟨by linarith, htb⟩
  let x₀ : (R.flow.restrict hJ).SpaceTime := (R.flow.restrictSpaceTimeEquiv hJ).symm ⟨x, hxJ⟩
  have hx₀ : (R.flow.restrictSpaceTimeEquiv hJ x₀).val = x := by
    simp only [x₀, Equiv.apply_symm_apply]
  have hx₀reg : x₀ ∈ (R.flow.restrict hJ).regularPart :=
    (isRegularPoint_restrict_iff (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ x₀).mpr
      (hx₀ ▸ hxreg)
  refine ⟨⟨x₀, hx₀reg⟩, hx₀, ?_⟩
  intro r' hr' hr'r
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat with hSJ
  set S := R.flow.regularPartSpacetime hI hIn hc with hS
  have hr'2 : r' ^ 2 < r ^ 2 := by nlinarith
  have hx'time : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) = t₀ := by
    change ((x₀.time : ℝ)) = t₀
    exact hxt
  -- Theorem 9.24 at radius `r'` and upper time `Tp`, transferred to `R|J`
  have core : ∀ Tp : ℝ, 0 < Tp → Tp ≤ r' ^ 2 → t₀ + Tp ≤ b → t₀ + Tp < 0 →
      ∃ T' ∈ Ioc (0 : ℝ) Tp, SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T' ∧
        (T' < Tp → ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart) :
          (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T' ∉
            SJ.survivalTimes ⟨x₀, hx₀reg⟩) := by
    intro Tp hTp hTpr hTpb hTp0
    obtain ⟨hreg, T', hT', hU, hdie⟩ := lem1516g_finite_regular hSw hInw one_pos
      (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1))
      ⟨0, fun _ => le_rfl⟩ Xw hXc
      hr' hTp hTpr (hsTop _ hTp hTp0) (hev _ hr'r)
    let xr : (R.flow.restrict (inter_subset_right :
      (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times ⊆ R.times)).regularPart :=
      ⟨Xw none, hreg⟩
    have hxrt : ((xr.1.time : ℝ)) = t₀ := hXt
    have hx'eq : (restrictRegularPartHomeomorph (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ
        ⟨x₀, hx₀reg⟩).val = (restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJw
        hopen hleft xr).val := by
      apply Subtype.ext
      rw [restrictRegularPartHomeomorph_apply, restrictRegularPartHomeomorph_apply]
      exact hx₀.trans hX0.symm
    have hwinJ : ∀ t ∈ R.times, ENNReal.ofReal
        ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) - t) <
          ENNReal.ofReal r' ^ (2 : ℕ) →
        t < (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' →
        t ∈ Ioo (t₀ - r ^ 2) b := by
      intro t _ hm hp'
      rw [← ENNReal.ofReal_pow hr'.le] at hm
      have hm' := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr' 2)).mp hm
      rw [hx'time] at hm' hp'
      exact ⟨by linarith, by linarith [hT'.2]⟩
    refine ⟨T', hT', ?_, ?_⟩
    · -- unscathedness: window → `R` → `R|J`
      have hUR := sharp924_isOpenUnscathed_of_restrict inter_subset_right hJw hopen hleft hI hIn
        (hInw none) hc hcJw xr hr' (fun t _ h1 h2 => by
          rw [hxrt] at h1 h2
          exact hJmem t (by linarith) (by linarith [hT'.2])) hU
      rw [← hx'eq] at hUR
      have h1 := (S.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mpr hUR
      have h2 := (isExtendedOpenUnscathed_restrictRegularPart_iff hJ ordConnected_Ioo hopenJ
        hleftJ hI hIn (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hc hcompat ⟨x₀, hx₀reg⟩
        (ENNReal.ofReal r') T' hwinJ).mpr h1
      exact (SJ.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mp h2
    · -- death: `R|J` → `R` → window
      intro hlt hsurv
      have hts : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' =
          ((Xw none).time : ℝ) + T' := by
        rw [hx'time]
        change t₀ + T' = ((xr.1.time : ℝ)) + T'
        rw [hxrt]
      rw [survivalTimes_restrictRegularPart hJ ordConnected_Ioo hopenJ hleftJ hI hIn
        (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hc hcompat, hx'eq, hts] at hsurv
      have hmemW : xr ∈ ((R.flow.restrict (inter_subset_right :
          (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJw
            (hInw none) hcJw).openParabolicNbhd xr r' (r' ^ 2) T' :=
        ⟨sliceBall_subset_parabolicNbhd _ (pow_pos hr' 2).le hT'.1.le
          (mem_sliceBall_self _ hr'), ⟨by linarith [pow_pos hr' 2], by linarith [hT'.1]⟩⟩
      refine hdie hlt ⟨t₀ + Tp, ?_, ?_⟩ xr hmemW ?_
      · exact (hJmem _ (by linarith) hTp0).1
      · change ((xr.1.time : ℝ)) + T' < t₀ + Tp
        rw [hxrt]
        linarith
      · have hst := survivalTimes_restrictRegularPart inter_subset_right hJw hopen hleft hI hIn
          (hInw none) hc hcJw xr
        refine (Set.ext_iff.mp hst _).mpr ⟨hsurv.1, ?_⟩
        change ((xr.1.time : ℝ)) + T' ∈ (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times
        rw [hxrt]
        exact hJmem _ (by linarith [hT'.1]) (by linarith)
  -- the choice of `T'`
  by_cases hq : t₀ + min (r' ^ 2) (b - t₀) < 0
  · obtain ⟨T', hT', hU, hdie⟩ := core (min (r' ^ 2) (b - t₀))
      (lt_min (pow_pos hr' 2) (by linarith)) (min_le_left _ _)
      (by linarith [min_le_right (r' ^ 2) (b - t₀)]) hq
    refine ⟨T', hT'.1, hT'.2.trans (min_le_left _ _),
      by linarith [hT'.2, min_le_right (r' ^ 2) (b - t₀)], hU, fun h1 h2 => hdie ?_⟩
    exact lt_min h1 (by linarith)
  · replace hq := not_lt.mp hq
    have hq1 : -t₀ ≤ r' ^ 2 := by linarith [min_le_left (r' ^ 2) (b - t₀)]
    have hq2 : 0 ≤ b := by linarith [min_le_right (r' ^ 2) (b - t₀)]
    by_cases hd : ∃ T' : ℝ, 0 < T' ∧ T' < -t₀ ∧
        SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T' ∧
        ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart) :
          (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T' ∉ SJ.survivalTimes ⟨x₀, hx₀reg⟩
    · obtain ⟨T', h0, h1, hU, hdie⟩ := hd
      exact ⟨T', h0, by linarith, by linarith, hU, fun _ _ => hdie⟩
    · have hall : ∀ T ∈ Ioo (0 : ℝ) (-t₀), SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T := by
        intro T hT
        obtain ⟨T', hT', hU, hdie⟩ := core T hT.1 (by linarith [hT.2]) (by linarith [hT.2])
          (by linarith [hT.2])
        rcases lt_or_eq_of_le hT'.2 with hlt | heq
        · exact (hd ⟨T', hT'.1, by linarith [hT.2], hU, hdie hlt⟩).elim
        · rw [heq] at hU
          exact hU
      refine ⟨-t₀, by linarith, hq1, by linarith,
        isOpenUnscathed_of_forall_lt _ _ (by linarith) hall, fun _ h2 => ?_⟩
      exact absurd h2 (not_lt.mpr (by linarith))

end RicciFlow.Bamler.Structure
