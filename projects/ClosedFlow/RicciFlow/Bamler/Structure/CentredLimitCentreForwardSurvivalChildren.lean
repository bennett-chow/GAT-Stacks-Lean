/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvival
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDistChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalRowFloor
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalLowerPass

/-! # The centre forward survival over the survivor transport and Theorem 9.58 (b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7118 and 7139–7142; Bamler II
(`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58 (l.6202–6215, clause (b)) and
`Thm_smooth_convergence` = Theorem 9.31.

`centredLimitCentreForwardSurvival_of_children` proves the frozen
`CentredLimitCentreForwardSurvivalStatement` (`CentredLimitCentreForwardSurvival.lean`) over
- `CentredLimitForwardDeathDensityStatement` (P1's child (ii), a binder): if `x'` does not
  survive to `s < b`, some survivor `x'(t)`, `t ∈ [-1/2, s)`, has `v^∞(x'(t)) < ε`;
- `LimitRowSurvivorTransportStatement` (new, generic): row points converging within `C` to a
  regular point `x'` of `R|J` at time `t₀` converge at every later time `t₁` to which `x'`
  survives to the survivor `x'(t₁)` (Theorem 9.31 along the worldline);

and the proved leaves
- (a) `CentredPastRows.limitRow_centre_kernel_floor`: `K(pᵢ, zᵢ + 1/2; pᵢ, zᵢ + 1/2 + t) ≥ c`
  for `t ∈ [-1/2, 0)` (`terminalDensity_diagonal_lower`);
- (b) `limitRowRegularDensityLowerPass`: the floor passes to `v^∞` at regular limit points
  (`limitRowWindowDensityPass`).

The glue: at the survivor `x'(t)` of the death child, the centres converge (transport), `x'(t)`
is regular in `R` with time `t < 0`, so `v^∞(x'(t)) ≥ c` by (a) and (b), against `< c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child: convergence is transported along a survival worldline** (Bamler II Theorem 9.31:
smooth convergence on `ℛ`, time-preserving maps with `ψ_k^* ∂_t → ∂_t`). For an `𝔽`-limit of
limit rows, row points `x n` (along `κ`, at shifted time `t₀ ≥ shiftStart`) converging within
`C` to a regular point `x'` of the open-window restriction `R|J`, `J = (a, b)`, and a later time
`t₁ ≥ t₀` to which `x'` survives in the regular part of `R|J`, with survivor `zz`: the same row
points at shifted time `t₁` converge within `C` to `zz`.

*Why true (route).* The survival worldline `[t₀, t₁] → ℛ(R|J)` is compact and is covered by
finitely many regular charts of `R|J` (`IsWorldlineOn`), lifted to `R`
(`liftTimeRestrictionOfLeftAccumulation`, `J` open); on each piece the proved
`limitRowWorldlineForwardTransport` (`CentredBaseKernelChartTimeShiftForward.lean`) carries the
convergence forward, the interior condition holding because `J` is open and the pieces overlap.
Size: 250–400.

*Refute verdict.* Not vacuous (static flat rows). Survival in the regular part is what keeps the
worldline in `ℛ`: without it the forward statement fails (a regular worldline can die forwards,
Bamler II Example after Theorem 9.58). `shiftStart ≤ t₀` makes the row points exist; `t₁ < b`
and `J ⊆ R.times = Iic 0` keep `t₁ ≤ 0`. -/
def LimitRowSurvivorTransportStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ n, (Z (φ (κ n))).M) (a b t₀ t₁ : ℝ) (hab : a < b)
        (hJ : Ioo a b ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' zz : (R.flow.restrict hJ).regularPart),
        (∀ n, (Z (φ (κ n))).shiftStart ≤ t₀) → t₀ ≤ t₁ →
        CentredLimitPointsConverge C κ (fun _ => t₀) x
          (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val →
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo (Ioo_nontrivial_of_lt hab)
          hcompat).SurvivesTo x' t₁ zz →
        CentredLimitPointsConverge C κ (fun _ => t₁) x
          (R.flow.restrictSpaceTimeEquiv hJ (zz : (R.flow.restrict hJ).SpaceTime)).val

/-- An open window inside `Iic 0` ends at a nonpositive time. -/
theorem le_zero_of_Ioo_subset_Iic {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ Iic 0) : b ≤ 0 := by
  by_contra hb
  have hm : max a 0 < b := max_lt hab (not_le.1 hb)
  have hmem := h (show max a 0 + (b - max a 0) / 2 ∈ Ioo a b from
    ⟨by linarith [le_max_left a 0], by linarith⟩)
  have h0 : (0 : ℝ) < max a 0 + (b - max a 0) / 2 := by linarith [le_max_right a 0]
  exact absurd (mem_Iic.1 hmem) (not_le.2 h0)

/-- A regular point of the open-window restriction `R|(a, b)` is a regular point of `R`. -/
theorem mem_regularPart_of_restrict_Ioo {I : Set ℝ} (F : MetricFlow.{u} I) {a b : ℝ}
    (hJ : Ioo a b ⊆ I) (x : (F.restrict hJ).regularPart) :
    (F.restrictSpaceTimeEquiv hJ (x : (F.restrict hJ).SpaceTime)).val ∈ F.regularPart := by
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo a b : Set I) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ t : Ioo a b, MetricFlow.IsLeftAccumulationTime (Ioo a b) t := by
    intro t
    have h1 : a < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨(a + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (MetricFlow.isRegularPoint_restrict_iff hJ ordConnected_Ioo hopen hleft _).mp x.2

/-- **The centre forward survival over its two open children** (see the module docstring). -/
theorem centredLimitCentreForwardSurvival_of_children
    (hdd : CentredLimitForwardDeathDensityStatement.{u} E)
    (htr : LimitRowSurvivorTransportStatement.{u} E) :
    CentredLimitCentreForwardSurvivalStatement.{u} E := by
  intro _ hdim r b hr hr1 htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ x hx hJ
    hcompat x' hx' s hs hsb
  by_contra hns
  have hR : R.times = Iic 0 := hlim.2.1
  have hb0 : b ≤ 0 := le_zero_of_Ioo_subset_Iic (forwardWindow_lt hr htb) (hR ▸ hJ)
  obtain ⟨c, hc, hfl⟩ := h.limitRow_centre_kernel_floor Y hent
  have hrad : ∀ n, ENNReal.ofReal r ≤ curvatureRadius (X (φ (κ n))).data.S (p (φ (κ n)))
      ((z (φ (κ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (κ n))).time + 1 / 2 + -1 / 2 = (z (φ (κ n))).time := by ring
    rw [e1]
    exact (ENNReal.ofReal_le_ofReal hr1).trans (h.radius (φ (κ n)))
  obtain ⟨t, ht, zz, hzz, hlt⟩ := hdd hdim r (-1 / 2) b hr htb hb A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim κ hκ (fun n => p (φ (κ n))) hrad x hx hJ hcompat x' hx' s hs hsb hns c hc
  have hx'' : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val := by
    rw [hx']
    exact hx
  have hconv := htr Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim κ hκ
    (fun n => p (φ (κ n))) (-1 / 2 - r ^ 2) b (-1 / 2) t (forwardWindow_lt hr htb) hJ hcompat
    x' zz (fun n => by
      rw [h.limitRow_shiftStart Y hent]
      have := (h.pos (φ (κ n)))
      have : 0 < (δ (φ (κ n)))⁻¹ := inv_pos.2 this
      linarith) ht.1 hx'' hzz
  have ht0 : t < 0 := by linarith [ht.2]
  have hfloor := limitRowRegularDensityLowerPass (h.limitRow_tolerance_tendsto Y hent) hlim hκ
    (mem_regularPart_of_restrict_Ioo R.flow hJ zz) (centredLimitPointsConverge_time hconv) ht0
    hconv c (Eventually.of_forall fun k => hfl (φ (κ k)) t ⟨ht.1, ht0⟩)
  exact absurd hfloor (not_le.2 hlt)

end RicciFlow.Bamler.Structure
