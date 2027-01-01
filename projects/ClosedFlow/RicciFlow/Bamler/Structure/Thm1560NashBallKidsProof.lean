/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560NashBallVolumeProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusClauses

/-! # The children of the Nash ball-volume floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a), l.4743, and (h),
l.4862–4864.

* `thm1560WindowRadiusFrequent` (**proved**): `Thm1560WindowRadiusFrequentStatement`. A family
  `aₖ → z` within `C` is, on a far tail `M` and the window `(𝔱z - 1, 0)`, a window family of
  `(φ, M)` (`restrictCorrespondence_pointConvergesWithin_of_mem`); read along `ψ` on a far tail
  of `φ ∘ ψ` with its `Setting` (`thm1560_window_family_subseq`) it is a window family of
  `φ ∘ ψ`, so its slab radii tend to `r̃(z) > θ` (`Thm1560IsSlabWindowRadius`), and they are the
  radii of `a` along the strictly increasing `ψ (· + M')`.
* `limitRowPointConverges_subseq` (**proved**): `aₖ → z` within `C` gives `a_{σ k} → z` within
  the subsequence correspondence `thm1528SubseqCorrespondence Z φ R C σ`.
* child `Thm1560RowBallVolumeLimitEventualStatement`: `Thm1560RowBallVolumeLimitStatement` with
  the frequent row hypothesis replaced by an eventual one (for every subsequence `φ`).
* `thm1560RowBallVolumeLimit_of_eventual` (**proved**): `Thm1560RowBallVolumeLimitStatement`
  over that child, by passing to the subsequence `σ` on which both row hypotheses hold.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1560WindowRadiusFrequentStatement`** (Bamler III, `Lem_tdrrm` (a), l.4743). -/
theorem thm1560WindowRadiusFrequent : Thm1560WindowRadiusFrequentStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad z hz0 θ hθ a ha
  have hψ : StrictMono ψ := hRad.1
  set w : ℝ := (z.time : ℝ) - 1 with hwdef
  have hev : ∀ᶠ k in atTop, ((a k).time : ℝ) ∈ Ioo w 0 :=
    ha.tendsto_time.eventually (Ioo_mem_nhds (by linarith) hz0)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XA := limitRowFamilyPoint z a with hXA
  have htA : ∀ o : Option ℕ, ((XA (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (z.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, hz0⟩
    | some k =>
      change ((a (k + M)).time : ℝ) ∈ Ioo w 0
      exact hM (k + M) (by omega)
  have hwA := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).time) htA
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).point) ∅ (ha.comp_strictMono hκ)
  let WA : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XA (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XA (o.map (fun k => k + M))).time.2, htA o⟩,
        (XA (o.map (fun k => k + M))).time.2⟩⟩, (XA (o.map (fun k => k + M))).point⟩
  have hWA : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (WA o).time) (fun o => (WA o).point) (∅ ∩ Ioo w 0) := hwA
  obtain ⟨N, hN⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hψ) w
  obtain ⟨hlt', hS'⟩ := hN (max N M) (le_max_left _ _)
  have hge : ∀ k, M ≤ ψ (k + max N M) := fun k =>
    (le_max_right N M).trans ((Nat.le_add_left _ _).trans (hψ.id_le _))
  let g : ℕ → ℕ := fun k => ψ (k + max N M) - M
  have hg : StrictMono g := fun i j hij => by
    have h1 := hψ (Nat.add_lt_add_right hij (max N M))
    have h2 := hge i
    have h3 := hge j
    simp only [g]
    omega
  have hidx : ∀ k, ψ (k + max N M) = g k + M := fun k => by
    have h := hge k
    simp only [g]
    omega
  obtain ⟨X', hX'0, hX'c, hX'r⟩ := thm1560_window_family_subseq C hg hidx WA hWA
  have hXR : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val = z := by
    rw [hX'0]
    rfl
  have hT := hRad.2 z w (max N M) hlt' hS' X' hXR hX'c
  have hevT := hT.eventually (lt_mem_nhds hθ)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hevT
  refine frequently_atTop.2 fun n => ⟨ψ (max K n + max N M), ?_, ?_⟩
  · exact (le_max_right K n).trans ((Nat.le_add_right _ _).trans (hψ.id_le _))
  · have h := hK (max K n) (le_max_left _ _)
    rw [hidx]
    rw [hX'r] at h
    exact h

/-! ## Passing to the subsequence for the ball volumes -/

/-- Point convergence transports along heterogeneously equal families, correspondences and
points. -/
theorem pointConvergesWithin_heq_transport {A J : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A} (hC : HEq C₁ C₂)
    {X₁ : ∀ o, (P₁ o).flow.SpaceTime} {X₂ : ∀ o, (P₂ o).flow.SpaceTime} (hX : HEq X₁ X₂)
    (h : C₂.PointConvergesWithin (fun o => (X₂ o).time) (fun o => (X₂ o).point) J) :
    C₁.PointConvergesWithin (fun o => (X₁ o).time) (fun o => (X₁ o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hX
  exact h

/-- **Converging row points along a subsequence.** If `aₖ → z` within `C` and `σ` is strictly
increasing, then `a_{σ k} → z` within `thm1528SubseqCorrespondence Z φ R C σ`. -/
theorem limitRowPointConverges_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {z : R.flow.SpaceTime} {a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime}
    (ha : LimitRowPointConverges C z a) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    LimitRowPointConverges (thm1528SubseqCorrespondence Z φ R C σ) z (fun k => a (σ k)) := by
  have h := ha.comp_strictMono hσ
  refine pointConvergesWithin_heq_transport (thm1528_subseq_domains_eq Z φ σ)
    (thm1528_subseq_family_heq Z φ σ R) (thm1528SubseqCorrespondence_heq Z φ R C σ)
    (X₂ := fun o => limitRowFamilyPoint z a (o.map σ)) ?_ h
  refine Function.hfunext rfl fun o o' ho => ?_
  obtain rfl := eq_of_heq ho
  cases o <;> rfl

variable (E) in
/-- **Child: row ball volumes pass to the limit on `ℛ`, eventual form** (Bamler III,
l.4862–4864, with `Lem_tdrrm` (g) and Bamler II, Theorem 9.31). For `q ∈ ℛ_t`, `t < 0`, row
points `aₖ → q` within `C`, `0 < ρ ≤ θ/4` and `α`: if eventually `r_Rm(aₖ) > θ` and
`|B_{g_{𝔱aₖ}}(aₖ, ρ)| ≥ α`, then `|B(q, θ/2)| ≥ α/2` in `ℛ_t`.

*Why true.* If `α ≤ 0` the conclusion is trivial. Otherwise, for large `k`, `|Rm| ≤ θ⁻²` on
the two-sided `P(aₖ; θ)` of the slab; every limit of points `yₖ ∈ B(aₖ, 2ρ)` has a radius floor
`θ - 2ρ > 0`, hence lies in `ℛ* = ℛ` (`Cl_rrm_RRstar_conv` (a), `Cor_RRstar_RR`), and such
limits form, with `q`, a compact part of `ℛ_t` inside `B(q, 3ρ) ⊆ B(q, θ/2)` (`Lem_tdrrm` (g)).
The smooth convergence on `ℛ` (Theorem 9.31: time-preserving maps `ψₖ` from an exhaustion of
`ℛ` into the rows, `ψₖ(y) → y` within `C`, `ψₖ^* gₖ → g` in `C^∞_loc`) therefore eventually
maps an open part of `B(q, θ/2)` onto a set containing the ball `B(aₖ', ρ)` at time `t`, where
`aₖ'` is `aₖ` flowed to time `t` (as `𝔱aₖ → t` and `d(ψₖ(q), aₖ') → 0`); the curvature bound
makes the metrics at `t` and `𝔱aₖ` uniformly close on `B(aₖ, 2ρ)`, so the row volumes at the
two times differ by a factor `→ 1`. Hence `|B(q, θ/2)| ≥ (1 - o(1)) α ≥ α/2`. The proof uses no
continuity of kernels in time. -/
def Thm1560RowBallVolumeLimitEventualStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ α : ℝ), 0 < ρ → ρ ≤ θ / 4 →
        (∀ᶠ k in atTop, ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time ∧
          ENNReal.ofReal α ≤ sliceVolume (Z (φ k)).shiftMetric (a k).time
            (riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ)) →
        ENNReal.ofReal (α / 2) ≤ (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q (θ / 2))

/-- **`Thm1560RowBallVolumeLimitStatement` over its eventual form**: pass to a strictly
increasing `σ` along which both row hypotheses hold (`extraction_of_frequently_atTop`); the
subsequence `φ ∘ σ` with `thm1528SubseqCorrespondence Z φ R C σ` is again a limit-row slab limit
(`isLimitRowSlabLimit_subseq`) along which `a ∘ σ → q` (`limitRowPointConverges_subseq`), and the
limit side is unchanged. -/
theorem thm1560RowBallVolumeLimit_of_eventual
    (hev : Thm1560RowBallVolumeLimitEventualStatement.{u} E) :
    Thm1560RowBallVolumeLimitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ α hρ hρθ hfreq
  obtain ⟨σ, hσ, hσP⟩ := extraction_of_frequently_atTop hfreq
  exact hev Y Z hlim (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ)
    (isLimitRowSlabLimit_subseq hZ hσ) hI hIn hcompat t ht θ hθ q hq (fun k => a (σ k))
    (limitRowPointConverges_subseq ha hσ) ρ α hρ hρθ (Eventually.of_forall fun k => hσP k)

end RicciFlow.Bamler.Structure
