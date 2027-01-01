/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPotentialIdentitiesProof
import RicciFlow.Bamler.Structure.Thm1569RowNashAnchorProof
import RicciFlow.Bamler.Structure.Thm1569ScalarLimitPassageProof
import RicciFlow.Bamler.Structure.Thm1569RowBracketIntegrableProof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceDensityJacobianProof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceJacobianMapProof
import RicciFlow.Bamler.Structure.Thm1569ChartSlicePotentialC2Proof
import RicciFlow.Bamler.Structure.PerelmanBracketChartImmersionJetProof
import RicciFlow.Bamler.Structure.PerelmanJetReplacementProof

/-! # (Gb-1) leaves: circularity audit and the row bracket defect (J674)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_weak_bckwds_pseudo` (l.7165–7181),
hypothesis (ii) (`(xᵢ, 0)` is `(εᵢ, 1)`-selfsimilar), `Def_almost_self_similar`
(`eq_almost_self_similar_2`).

* (1a-i) `WeakBckwdsRowBracketDefectStatement` (J660), PROVED here
  (`weakBckwdsRowBracketDefect`) from `WeakBckwdsRowHyps.selfsimilar`
  (`IsAlmostSelfsimilar.scalar_error` at `t = Tᵢ - τ₀`) and `tolerance_tendsto`.
* (Sc-2) `Thm1569ScalarLimitPassageStatement`: NOT circular. Its whole chain is closed over the
  three generic leaves (w3a), (w3b-loc), (n2a) (`thm1569ScalarLimitPassage_of_genericLeaves`);
  no CSR, spine box, `hDevWA`, Theorem 15.69 or box 2.18 binder occurs.
* The pole Nash convergence: the frozen `Thm1569PoleNashConvergenceStatement` (every scale) is
  assembled only over the every-scale nullity `Thm1569PoleTopSingularNullStatement`, proved only
  over CSR`(n, 3)` or the spine leaves (`thm1569PoleNashConvergence_of_csrThree`,
  `…_of_spineLeaves`), so it is CIRCULAR for `hDevWA`. (Gb-1a) uses it only at `τ = 1`, and only
  needs convergence of the slab entropies `𝒩ᵢ(1)` along `κ₀`. New route: (PN′)
  `WeakBckwdsDevSlabPoleNashConvergenceStatement` (slab, scale `1`) is closed over (PN-a)
  `Thm1569PoleNashSomeScaleStatement` (generic, one good scale, from the `Δ = 1` almost-every
  scale nullity, l.5261) and the proved row oscillation at `r = 1`
  (`thm1569RowNashOscillation_of_anchor thm1569RowNashAnchor`, rows
  `(max εᵢ tolᵢ, 1)`-selfsimilar by `WeakBckwdsRowHyps.limitRow_isAlmostSelfsimilar`).
* `weakBckwdsDevSlabPotentialBracket_of_nonCircularLeaves`: (Gb-1) over (PN-a), (w3a),
  (w3b-loc), (n2a).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## (1a-i) -/

/-- **(1a-i) `WeakBckwdsRowBracketDefectStatement`, proved.** Once `εᵢ ≤ min τ₀ τ₀⁻¹` and
`[Tᵢ - τ₀, Tᵢ]` is a row time interval, `t = Tᵢ - τ₀` lies in the band
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` of `IsAlmostSelfsimilar.scalar_error`, whose Bochner form
(`selfsimilarScalarError_eq_ofReal_integral`) is the row slice defect against
`𝒩_{pᵢ,Tᵢ}(1)`; so the defect lies in `[0, εᵢ]`. -/
theorem weakBckwdsRowBracketDefect : WeakBckwdsRowBracketDefectStatement.{u} E := by
  intro _ n Y X D ε y U ψ h hD τ₀ hτ₀
  have htol := h.limitRow_tolerance_tendsto hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tolerance_tendsto
    (Eventually.of_forall fun i => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [thm1569_eventually_slab htol hτ₀,
    h.tolerance_tendsto.eventually (ge_mem_nhds hτ₀),
    h.tolerance_tendsto.eventually (ge_mem_nhds (inv_pos.2 hτ₀))] with i hk hε1 hε2
  have hεpos := h.tolerance_pos i
  have hlt : (h.limitRow hD i).T - τ₀ < (h.limitRow hD i).T := sub_lt_self _ hτ₀
  have hK := (h.limitRow hD i).kernel _ _ hlt hk
  have hband : (X i).time - τ₀ ∈ Icc (splittingStart (X i).time (ε i) 1)
      (splittingEnd (X i).time (ε i) 1) := by
    have h3 : τ₀ ≤ (ε i)⁻¹ := by
      rw [le_inv_comm₀ hτ₀ hεpos]
      exact hε2
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith
  have hse : selfsimilarScalarError (h.limitRow hD i).S.base.metric (h.limitRow hD i).K
      (h.limitRow hD i).T 1 (h.limitRow hD i).p ((h.limitRow hD i).T - τ₀) ≤
      ENNReal.ofReal (ε i) := (h.selfsimilar i).scalar_error _ hband
  rw [selfsimilarScalarError_eq_ofReal_integral hK le_rfl hlt le_rfl] at hse
  have hle := (ENNReal.ofReal_le_ofReal_iff hεpos.le).1 hse
  have e1 : (X i).time - ((X i).time - τ₀) = τ₀ := sub_sub_cancel _ _
  have e2 : (X i).time - (1 : ℝ) ^ 2 = (X i).time - 1 := by norm_num
  rw [e1, e2] at hle
  exact hle

/-! ## (Sc-2): the chain rests only on the generic leaves (w3a), (w3b-loc), (n2a) -/

variable (E) in
/-- **(Sc-2) `Thm1569ScalarLimitPassageStatement` over the three generic leaves** (w3a)
`RiemannianChartJacobianContinuousOnStatement`, (w3b-loc)
`RiemannianChartJacobianImageLocalStatement` and (n2a) `LaplacianLocalPullAtStatement` (at the
two universe levels used by (c1)). Every other node of the chain is a proved theorem:
(Sc-2) ⇐ (Sc-2a1) ⇐ (Sc-2a1-i) [+ (Sc-2a1-ii) proved] ⇐ (Sc-i-w) + (Sc-i-c) with the glued
maps of the proved `limitRowSmoothConvergenceAlong'`; (Sc-i-w) ⇐ (w3) [+ (w1), (w2) proved]
⇐ (w3a) + (w3b-loc); (Sc-i-c) ⇐ (c12) + (c3) [proved from (w1)]; (c12) ⇐ (c0), (c2) proved and
(c1) ⇐ (n2a). No CSR, spine box, `hDevWA` or Theorem 15.69 binder occurs. -/
theorem thm1569ScalarLimitPassage_of_genericLeaves
    (hw3a : RiemannianChartJacobianContinuousOnStatement.{uE, u, u} E)
    (hw3b : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E)
    (hn2aN : LaplacianLocalPullAtStatement.{0, 0, u, 0})
    (hn2aM : LaplacianLocalPullAtStatement.{0, 0, u, uE}) :
    Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_pullback (thm1569ScalarChartPullback_of_thm931
    (thm1569ScalarChartThm931_of_children
      (thm1569ChartSliceWeights_of_jacobianMap
        (thm1569ChartSliceJacobianMap_of_local E hw3a hw3b))
      (thm1569ChartSliceBracket_of_children
        (perelmanBracketChartC2Tendsto_of_children perelmanBracketChartLocalImmersion
          (perelmanBracketJetNaturality_of_n2a hn2aN)
          (perelmanBracketJetNaturality_of_n2a hn2aM) perelmanBracketChartJetTendsto)
        (thm1569ChartSlicePotentialC2_of_densityLimit E (thm1569ChartSliceDensityLimit E)))))

/-! ## (1): the pole Nash convergence, non-circular slab route -/

variable (E) in
/-- **(PN-a) The pole entropies converge at SOME scale** (generic `LimitRow` slab setting).
Along an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances `→ 0` and the window assumptions,
with `x₀` the point of `R` at time `0`, there is `τ > 0` with
`𝒩_{p_{φ i}, T_{φ i}}(τ) → 𝒩_{x₀}(τ)`.

*Source:* `Thm_NN_in_limit` (a) (l.5251, proof l.5276–5302) at the pole, under
`eq_dnu_SS_0_condition`, which "if `Δ ≥ 1` holds for almost every `r`" (l.5261,
`Thm_SS_dimension_bound_limit` (b), l.4996); `Δ = 1` is the `ε`-regularity theorem.
*Why true (non-circular).* As `thm1569PoleNashConvergence_of_children` (closed-top window
`(a, 0]`, proved setting `thm1569PoleTopSetting`, proved restriction
`thm1569PoleTopRestrictNash`, proved core `nashTransferEntropyConvergence'`), but the null
condition `ν_{x₀;-τ}(𝒮_{-τ}) = 0` is needed at ONE scale only: by the proved
`thm1528NullSliceAEOne` (Theorem 15.28(b), `Δ = 1`, with the proved
`canonicalSplittingRegularity_one`) and `thm1528RadiusSingular_of_chartRealization`
(as in `box216_singularSlice_null_of_nullEvery`, which is the same argument at every time),
`𝒮_t` is null for almost every `t < 0`; pick such a `t = -τ`. Implied by the frozen
`Thm1569PoleNashConvergenceStatement` (`τ = 1`), whose assembled proofs need CSR`(n, 3)`
(every-scale nullity, `thm1569PoleTopSingularNull_of_csrThree`), circular for `hDevWA`.
*Model:* Gaussian rows, every `τ`, both sides `0`.
*Size:* 150–250 (a.e. version of `Thm1569PoleTopSingularNullStatement` 80–120, glue as
`thm1569PoleNashConvergence_of_children` at the chosen `τ` 60–100). -/
def Thm1569PoleNashSomeScaleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∃ τ : ℝ, 0 < τ ∧
        Tendsto (fun i => pointedNashEntropy (Z (φ i)).S.base.metric (Z (φ i)).K
            ((Z (φ i)).T - τ) (Z (φ i)).T (Z (φ i)).p)
          atTop (𝓝 (limitPointedNash R.flow (Module.finrank ℝ E) x₀ τ))

/-- (PN-a) is implied by the frozen every-scale pole Nash convergence (`τ = 1`). -/
theorem thm1569PoleNashSomeScale_of_poleNash
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E) :
    Thm1569PoleNashSomeScaleStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀
  exact ⟨1, one_pos, hpole Y Z hlim φ R C hZ hW x₀ hx₀ 1 one_pos⟩

variable (E) in
/-- **(PN′) The slab pole entropies at scale `1` converge along `κ₀`** (primed slab sibling of
`Thm1569PoleNashConvergenceStatement`, only what (Gb-1a) uses). In the setting of
`WeakBckwdsDevSlabRowBracketL1Statement`, `𝒩_{pᵢ,Tᵢ}(1)` of the slab rows converges along `κ₀`.
Closed below over (PN-a) and the proved row oscillation
(`weakBckwdsDevSlabPoleNashConvergence_of_someScale`). -/
def WeakBckwdsDevSlabPoleNashConvergenceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∃ W : ℝ, Tendsto (fun k =>
      pointedNashEntropy (weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).K
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T - 1)
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).p) atTop (𝓝 W)

/-- **The limit rows are `(max εᵢ tolᵢ, 1)`-selfsimilar at their poles**: hypothesis (ii) with
the band shrunk (`IsAlmostSelfsimilar.mono`) into the kernel slab
`[kernelStart, time] = [T - tol⁻¹, T]`; the metric of the restricted solution is the same. -/
theorem WeakBckwdsRowHyps.limitRow_isAlmostSelfsimilar {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) :
    IsAlmostSelfsimilar (h.limitRow hD i).S (h.limitRow hD i).K (h.limitRow hD i).T
      (max (ε i) (h.limitRow hD i).tolerance) 1 (h.limitRow hD i).p := by
  have hs := (h.selfsimilar i).mono (le_max_left (ε i) (h.limitRow hD i).tolerance)
    (max_lt (h.selfsimilar i).epsilon_lt_one (h.limitRow hD i).tolerance_mem.2)
  refine ⟨hs.epsilon_pos, hs.epsilon_lt_one, hs.radius_pos, ?_, hs.tensor_error,
    hs.scalar_error, hs.scalar_lower⟩
  intro s hs'
  have htolpos : 0 < (h.limitRow hD i).tolerance := (h.limitRow hD i).tolerance_mem.1
  have hinv : (max (ε i) (h.limitRow hD i).tolerance)⁻¹ ≤ (h.limitRow hD i).tolerance⁻¹ :=
    inv_anti₀ htolpos (le_max_right _ _)
  have e : (h.limitRow hD i).tolerance⁻¹ = (X i).time - (X i).kernelStart := inv_inv _
  rw [e] at hinv
  change s ∈ Icc (X i).kernelStart (X i).time
  change s ∈ Icc ((X i).time - (max (ε i) (h.limitRow hD i).tolerance)⁻¹ * 1 ^ 2)
    (X i).time at hs'
  rw [one_pow, mul_one] at hs'
  exact ⟨by linarith [hs'.1], hs'.2⟩

/-- **(PN′) over (PN-a)**: at the good scale `τ` the slab pole entropies converge along `κ₀`
to `𝒩_o(τ)`, and the proved row oscillation (`thm1569RowNashOscillation_of_anchor` with the
proved `thm1569RowNashAnchor`, rows `(max εᵢ tolᵢ, 1)`-selfsimilar) gives
`𝒩ᵢ(τ) - 𝒩ᵢ(1) → 0`; so `𝒩ᵢ(1) → 𝒩_o(τ)`. -/
theorem weakBckwdsDevSlabPoleNashConvergence_of_someScale
    (hPN : Thm1569PoleNashSomeScaleStatement.{u} E) :
    WeakBckwdsDevSlabPoleNashConvergenceStatement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim o ho
  have h' := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    h'.limitRow_tolerance_tendsto hD
  obtain ⟨τ, hτ, hconv⟩ := hPN Y (weakBckwdsDevSlabRows h L hξ hD) htol κ₀ Rl Cr hlim
    (thm1569WindowSetting_of_slabLimit htol hlim) o ho
  have hε : Tendsto (fun i => max (ε ((L.subsequence ∘ ξ) i))
      (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) := by
    have := h'.tolerance_tendsto.max htol
    rwa [max_self] at this
  have hosc := thm1569RowNashOscillation_of_anchor thm1569RowNashAnchor Y
    (weakBckwdsDevSlabRows h L hξ hD) 1 one_pos _ hε
    (fun i => h'.limitRow_isAlmostSelfsimilar hD i) τ hτ
  refine ⟨limitPointedNash Rl.flow (Module.finrank ℝ E) o τ, ?_⟩
  have h2 := hconv.sub (hosc.comp hlim.1.tendsto_atTop)
  rw [sub_zero] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, one_pow]
  ring

/-- **(Gb-1a) over (1a-i) [proved] and the slab pole convergence (PN′)**: the anchor moves by
`thm1569RowScalarDefectL1_tendsto_of_anchor`. Replaces J660's
`weakBckwdsDevSlabRowBracketL1_of_children`, whose `Thm1569PoleNashConvergenceStatement` binder
is assembled only over CSR`(n, 3)` / the spine (circular for `hDevWA`). -/
theorem weakBckwdsDevSlabRowBracketL1_of_slabPole
    (hpole : WeakBckwdsDevSlabPoleNashConvergenceStatement.{u} E) :
    WeakBckwdsDevSlabRowBracketL1Statement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho
  have h' := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    h'.limitRow_tolerance_tendsto hD
  obtain ⟨W, hW⟩ := hpole n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho
  refine ⟨W, fun τ₀ hτ₀ => ?_⟩
  exact thm1569RowScalarDefectL1_tendsto_of_anchor (htol.comp hlim.1.tendsto_atTop) hτ₀ hW
    ((weakBckwdsRowBracketDefect n Y _ _ _ _ _ _ h' hD τ₀ hτ₀).comp hlim.1.tendsto_atTop)

/-! ## (Gb-1) assembled over non-circular leaves -/

/-- **(Gb-1) `WeakBckwdsDevSlabPotentialBracketStatement` over (PN-a) and the three generic
(Sc-2) leaves** (w3a), (w3b-loc), (n2a). (1a-i) is proved (`weakBckwdsRowBracketDefect`). No
CSR, spine box, `hDevWA`, Theorem 15.69 or box 2.18 binder. -/
theorem weakBckwdsDevSlabPotentialBracket_of_nonCircularLeaves
    (hPN : Thm1569PoleNashSomeScaleStatement.{u} E)
    (hw3a : RiemannianChartJacobianContinuousOnStatement.{uE, u, u} E)
    (hw3b : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E)
    (hn2aN : LaplacianLocalPullAtStatement.{0, 0, u, 0})
    (hn2aM : LaplacianLocalPullAtStatement.{0, 0, u, uE}) :
    WeakBckwdsDevSlabPotentialBracketStatement.{u} E :=
  weakBckwdsDevSlabPotentialBracket_of_children
    (weakBckwdsDevSlabRowBracketL1_of_slabPole
      (weakBckwdsDevSlabPoleNashConvergence_of_someScale hPN))
    (thm1569ScalarLimitPassage_of_genericLeaves E hw3a hw3b hn2aN hn2aM)

end RicciFlow.Bamler.Structure
