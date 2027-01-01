/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDist
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvival

/-! # Child 1 of the centre chart (survival of a ball about `x∞`) over Lane C's two statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim
(lines 7112–7120); Bamler II `SYNConvParabNbhd` (Theorem 9.58). Units as in
`CentredLimitCentreChartProof.lean`: the centres `(pᵢ, zᵢ)` sit at shifted time `-1/2`.

`centredLimitCentreUnscathed_of_survival` proves the frozen `CentredLimitCentreUnscathedStatement`
from Lane C's general 7a-5a `CentredLimitSmoothNbhdStatement` and Lane C's
`CentredLimitCentreForwardSurvivalStatement` (through its binding
`centredLimitCentreForwardSurvival_centreWindow`), both at `r = 1`, `t₀ = -1/2`, `b = 0`, so that
the window `(t₀ - r², b)` is `J = (-3/2, 0)`. The radius hypothesis `r_Rm(pᵢ, zᵢ) ≥ 1` is the field
`CentredPastRows.radius` (row time `zᵢ + 1/2 + t₀ = zᵢ`).

1. For `r' ∈ (0, 1)` the smooth neighbourhood statement gives `T' ∈ (0, r'²]`, `-1/2 + T' ≤ 0`,
   with `P°(x'; r', -r'², T')` unscathed in `R|J`, and death of `x'` at `-1/2 + T'` if
   `T' < r'²` and `-1/2 + T' < 0`. The centre survives to every `s ∈ [-1/2, 0)`, so for
   `r'² > 1/2` death is excluded and `T' ≥ 1/2` (`centreFullHeights`).
2. For `s ∈ J`, the radius `r' = (1 + max(-1/2 - s, 7/8))/2 ∈ (3/4, 1)` has `r'² > -1/2 - s`,
   so every point of `B(x', 3/4)` survives to `s`: `P(x'; 3/4, -10, 10)` is unscathed in `R|J`
   (`isUnscathed_of_centreFullHeights`).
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

/-! ## Generic steps (no rows) -/

/-- **Full forward heights at the centre.** In a spacetime, let `x` have time `-1/2`, and for
every `r' ∈ (0, 1)` let some `T' ∈ (0, r'²]` with `-1/2 + T' ≤ 0` have `P°(x; r', -r'², T')`
unscathed, with death of `x` at `t(x) + T'` when `T' < r'²` and `-1/2 + T' < 0`. If `x` survives
to every `s ∈ [-1/2, 0)`, then for `r'² > 1/2` the neighbourhood `P°(x; r', -r'², 1/2)` is
unscathed. -/
theorem centreFullHeights {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) {x : 𝓜}
    (hfin : ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ -1 / 2 + T' ≤ 0 ∧
      𝓢.IsOpenUnscathed x r' (r' ^ 2) T' ∧
      (T' < r' ^ 2 → -1 / 2 + T' < 0 → 𝓢.time x + T' ∉ 𝓢.survivalTimes x))
    (hsurv : ∀ s : ℝ, -1 / 2 ≤ s → s < 0 → s ∈ 𝓢.survivalTimes x)
    (ht : 𝓢.time x = -1 / 2) :
    ∀ r' : ℝ, 0 < r' → r' < 1 → 1 / 2 < r' ^ 2 → 𝓢.IsOpenUnscathed x r' (r' ^ 2) (1 / 2) := by
  intro r' hr' hr1 hr2
  obtain ⟨T', hT', -, -, hU, hd⟩ := hfin r' hr' hr1
  rcases lt_or_ge T' (1 / 2) with hlt | hle
  · exact absurd (hsurv _ (by rw [ht]; linarith) (by rw [ht]; linarith))
      (hd (by linarith) (by linarith))
  · exact hU.mono_right hle

/-- **The unscathed ball about the centre on the open window.** In a spacetime over
`I ⊆ (-3/2, 0)`, if `x` has time `-1/2` and `P°(x; r', -r'², 1/2)` is unscathed for every
`r' ∈ (0, 1)` with `r'² > 1/2`, then `P(x; 3/4, -10, 10)` is unscathed. -/
theorem isUnscathed_of_centreFullHeights {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) (hI : I ⊆ Ioo (-3 / 2) 0) {x : 𝓜}
    (hfull : ∀ r' : ℝ, 0 < r' → r' < 1 → 1 / 2 < r' ^ 2 →
      𝓢.IsOpenUnscathed x r' (r' ^ 2) (1 / 2))
    (ht : 𝓢.time x = -1 / 2) :
    𝓢.IsUnscathed x (3 / 4) 10 10 := by
  refine ⟨(hfull (7 / 8) (by norm_num) (by norm_num) (by norm_num)).1 (3 / 4) (by norm_num), ?_⟩
  intro q hq s hs
  have hsJ := hI hs.2
  have h1 : (-3 / 2 : ℝ) < s := hsJ.1
  have h2 : s < 0 := hsJ.2
  have hv1 : -1 / 2 - s ≤ max (-1 / 2 - s) (7 / 8) := le_max_left _ _
  have hv2 : (7 / 8 : ℝ) ≤ max (-1 / 2 - s) (7 / 8) := le_max_right _ _
  have hv3 : max (-1 / 2 - s) (7 / 8) < (1 : ℝ) := max_lt (by linarith) (by norm_num)
  set v : ℝ := max (-1 / 2 - s) (7 / 8) with hv
  have hsq : v < ((1 + v) / 2) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 hv3)]
  have hH := hfull ((1 + v) / 2) (by linarith) (by linarith) (by linarith)
  refine hH.2 q (𝓢.sliceBall_mono x (by linarith) hq) ⟨?_, hs.2⟩
  rw [ht]
  constructor <;> linarith

/-! ## The assembly -/

/-- **The backward half at the open window** (Lane C's smooth neighbourhood statement at `r = 1`,
`t₀ = -1/2`, `b = 0`, whose window `(-1/2 - 1², 0)` is moved to `J = (-3/2, 0)` by substituting a
variable): `x∞` is a regular point `x'` of `R|J`, with the Theorem 9.58 heights at every
`r' ∈ (0, 1)`. -/
theorem centredLimitCentre_smoothNbhd_window
    (hback : CentredLimitSmoothNbhdStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (xinf : R.flow.SpaceTime)
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) xinf)
    (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart) :
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = xinf ∧
      ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ -1 / 2 + T' ≤ 0 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → -1 / 2 + T' < 0 →
          ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
              hcompat).survivalTimes x') := by
  have hrad : ∀ n, ENNReal.ofReal 1 ≤ curvatureRadius (X (φ (κ n))).data.S (p (φ (κ n)))
      ((z (φ (κ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (κ n))).time + 1 / 2 + -1 / 2 = (z (φ (κ n))).time := by ring
    rw [e1]
    exact h.radius (φ (κ n))
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - 1 ^ 2,
      ∀ (hJa : Ioo a 0 ⊆ R.times)
        (hca : ∀ c d : (R.flow.restrict hJa).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart),
      ∃ x' : (R.flow.restrict hJa).regularPart,
        (R.flow.restrictSpaceTimeEquiv hJa (x' : (R.flow.restrict hJa).SpaceTime)).val = xinf ∧
        ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ -1 / 2 + T' ≤ 0 ∧
          ((R.flow.restrict hJa).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hca).IsOpenUnscathed
              x' r' (r' ^ 2) T' ∧
          (T' < r' ^ 2 → -1 / 2 + T' < 0 →
            ((((x' : (R.flow.restrict hJa).SpaceTime).time : ℝ)) + T') ∉
              ((R.flow.restrict hJa).regularPartSpacetime ordConnected_Ioo
                (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hca).survivalTimes
                  x') := by
    intro a ha hJa hca
    subst ha
    exact hback hdim 1 (-1 / 2) 0 one_pos (by norm_num) (by norm_num)
      A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ (fun n => p (φ (κ n))) hrad xinf hx
      hJa hca
  exact key (-3 / 2) (by norm_num) hJ hcompat

/-- **The time of the regular point over `x∞` is `-1/2`.** -/
theorem centredLimitCentre_restrict_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {xs : ∀ n, (Z (φ (κ n))).M} {xinf : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs xinf)
    {J : Set ℝ} (hJ : J ⊆ R.times) {x' : (R.flow.restrict hJ).SpaceTime}
    (hx'eq : (R.flow.restrictSpaceTimeEquiv hJ x').val = xinf) :
    ((x'.time : ℝ)) = -1 / 2 := by
  have h1 : (((R.flow.restrictSpaceTimeEquiv hJ x').val.time : ℝ)) = (xinf.time : ℝ) :=
    congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hx'eq
  exact h1.trans (centredLimitPointsConverge_time hx)

/-- **Child 1 of the centre chart over Lane C's statements** (Bamler III lines 7112–7120;
Bamler II Theorem 9.58). The smooth neighbourhood statement gives the regular point `x'` of
`R|J`, `J = (-3/2, 0)`, over `x∞` with its Theorem 9.58 heights; the forward survival of the
centre excludes death on `[-1/2, 0)`; then `P(x'; 3/4, -10, 10)` is unscathed in `R|J`. -/
theorem centredLimitCentreUnscathed_of_survival
    (hback : CentredLimitSmoothNbhdStatement.{u} E)
    (hfwd : CentredLimitCentreForwardSurvivalStatement.{u} E) :
    CentredLimitCentreUnscathedStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat
  obtain ⟨x', hx'eq, hfin⟩ := centredLimitCentre_smoothNbhd_window hback hdim A X e y w T₀ L z
    p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat
  have hsurv := centredLimitCentreForwardSurvival_centreWindow hfwd hdim h hent hlim hκ hx hJ
    hcompat x' hx'eq
  have htime := centredLimitCentre_restrict_time hx hJ hx'eq
  have hfull := centreFullHeights _ hfin hsurv htime
  have hU := isUnscathed_of_centreFullHeights _ subset_rfl hfull htime
  exact ⟨x', 3 / 4, by norm_num, hx'eq, hU⟩

end RicciFlow.Bamler.Structure
