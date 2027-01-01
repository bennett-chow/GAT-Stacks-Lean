/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnCoverProof
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole

/-! # Child (W3a): Proposition 15.26 on a window limit for rows ending at their pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935), in the setting of Subsection `subsec_setup_limit`
(l.4471–4480) with `I_i = (-T_i, 0]` and `I_∞ = (-S, 0]`.

`limitRowSlabLimitOnPoleSublevelCover_of_originalData` proves the frozen child (W3a)
`LimitRowSlabLimitOnPoleSublevelCoverStatement E n Δ` of `LimitRowSlabLimitOnCoverProof.lean`
over one child, (W3a-D) `LimitRowSlabLimitOnPoleOriginalDataStatement`: the window limit is the
limit of an original sequence in the sense of the proved lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`, with
the given radius `r̃` as the limit of the source radii. The glue applies that lemma at
`q = ((Y, 1), (A, T), η)`, `η = min ε √((S - T)/2)`, so that `-T - η² > -S`; for `r ≤ 1` the
exponent `-(n + 2 - Δ) - η` is replaced by `-(n + 2 - Δ) - ε`.

## Why the full-slab transport is not ported verbatim

The full-slab proof (`thm1528FullSublevelCoverPole`) feeds the lemma with the translated slabs
`[shiftStart, 0]` as sources. The lemma's radius premise asks that the source radii converge to
`r̃ z` at EVERY limit point `z` (time `< 0`), along every converging source sequence. On a slab
the two-sided radius is only `≥` the row radius, and they agree after truncation at `ρ` with
`ρ² ≤ t - shiftStart` (`LimitRow.pole_min_curvatureRadius_le`). With `shiftStart → -∞` this
gives the limit at every `z`. On a window, `shiftStart = -tolerance⁻¹ < -S` need not tend to
`-∞`, and at a point `z` with `r̃ z ≥ √(t(z) + S)` the slab radii are bounded below by the row
radii but not above: their limit need not exist. The replacement "the radii agree on
`{r̃ ≤ r}` once `r² < S - T`" settles only the sublevel comparison, not the lemma's premise.

The child (W3a-D) therefore uses the FULL rows as sources (domain `D_i - T_i`, still with
greatest time `0` by the pole premise), whose radius is the row radius exactly
(`curvatureRadius_parabolicSolution`, `curvatureRadius_modelChanged`), so that the premise is
`IsThm1528RadiusOn` itself.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*` or `Lem_tdrrm`(g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (W3a-D): a window limit of rows ending at their pole is an original-sequence
limit**, with the full translated rows as sources. Let the rows end at their pole time, have
window length `ε_k⁻¹ > S`, and let `(φ, R, C)` be an `𝔽`-limit over `(-S, 0]` with a radius
`r̃` on every window `(a, 0)`, `-S < a`; let `0` be the greatest time of `R` with a point `p∞`.
Then there are sources `(D_i, g_i, K_i)` on `ModelChanged E M_{φ i}` (Ricci flows with heat
kernels on order-connected domains with regular interior, greatest time `0`, the pole `p_{φ i}`,
`-1 ∈ D_i` and `𝒩_{p, 0}(1) ≥ -Y`), and a correspondence `C'` of the sources and `R` over
`(-S, 0]` in which the pole kernels converge to `ν_{p∞}` on every compact `[a, b] ⊆ (-S, 0]`
(eventually inside `D_i`), and in which the source curvature radii at source points converging
to `z` (time `< 0`) converge to `r̃ z`.
In TeX: the data of the setting l.4471–4480 for the sequence
$(M_{\varphi i}, (g_{\varphi i, T_{\varphi i} + t})_{t \in D_{\varphi i} - T_{\varphi i}})$,
with $\tilde r_{\operatorname{Rm}}$ the limit of $r_{\operatorname{Rm}}$ (Lemma 15.16(a)).
*Source:* subsection `subsec_setup_limit`, l.4471–4480; Lemma 15.16(a), l.4741–4748.
*Why true:* take `D_i = D_{φ i} - T_{φ i}` and the translated row read in `ℝ^{dim E}`
(`parabolicSolution _ T 1`, `modelChangedSolution`); entropy as in `LimitRow.pole_entropy`.
The radius is the row radius exactly (`curvatureRadius_parabolicSolution` on the whole
domain, `curvatureRadius_modelChanged`). On `(shiftStart, 0)` the source flow is flow isometric
to the slab pair, carrying the pole kernel to `slabConjugate` (as `LimitRow.poleAEFlowIsometry`,
`poleAEFlowIsometry_map`); the slab minus `(shiftStart, 0)` is null. Transport `C` along these
isometries (`transportAEFlowIsometry`, whose distance comparison
`volume_diff_commonTimes_transport` uses only the null set on the slab side, so the larger
source domain is harmless). Distances: `IsLimitRowSlabLimitOn`'s convergence. Radii: a source
sequence converging to `z` has times eventually in `(-S, 0) ⊆ (shiftStart, 0)`; its images
converge within `C` (`thm1528Pole_pointConvergesWithin_of_transport`, with eventual
containment `Icc a b ⊆ (-S, 0) ⊆ [shiftStart, 0]` in place of equal time sets), hence within the
window `(a', 0)`, `-S < a' < t(z)`, of a tail; `IsThm1528RadiusOn` gives the limit.
*Size:* 300–450: full-row source (~120), right-null transport (~150, copy of
`CorrespondenceAEIsometry` without `null_left`), assembly (~150, port of
`thm1528FullSublevelCoverPole`'s `hdist`/`hR`). Split along those three. -/
def LimitRowSlabLimitOnPoleOriginalDataStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y),
    (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    ∀ S : ℝ, (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞,
      (∀ (a : ℝ) (M : ℕ), -S < a →
        Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
        IsThm1528RadiusOn Z φ R C M a rad) →
    ∀ (hTinf : IsGreatest R.times 0) (pinf : R.flow.Slice ⟨0, hTinf.1⟩),
    ∃ (D : ℕ → RealTimeInterval)
      (Sol : ∀ i, SolutionOn (I := 𝓡 (Module.finrank ℝ E))
        (M := ModelChanged E (Z (φ i)).M) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_hreg : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (Sol i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (ModelChanged E (Z (φ i)).M))
      (hK : ∀ i, IsEvolvingHeatKernelOn (Sol i).base.metric (D i).carrier (K i))
      (hT : ∀ i, IsGreatest (D i).carrier 0),
      (∀ i, (0 : ℝ) - 1 ∈ (D i).carrier) ∧
      (∀ i, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (Sol i).base.metric (K i)
        (0 - 1) 0 ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)) ∧
      ∃ C' : MetricFlow.Correspondence.{0, 0}
          (fun o => match o with
            | none => R.flow
            | some i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i) :
            ∀ o : Option ℕ, MetricFlow.{0} (o.elim R.times (fun i => (D i).carrier)))
          R.times,
        (∀ a b : ℝ, Icc a b ⊆ R.times →
          (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
          Tendsto (fun i => (C'.restrictTime
            (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)).fDistanceWithin
            (some i) none
            ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
              (hT i) ((Z (φ i)).p : ModelChanged E (Z (φ i)).M))
            (R.flow.conjugateHeatKernelOfGreatest hTinf pinf) ∅) atTop (𝓝 0)) ∧
        ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, ModelChanged E (Z (φ i)).M),
            C'.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (Sol i) (x i) (t i)) atTop (𝓝 (rad z))

/-! ## (W3a) over (W3a-D) -/

/-- **(W3a) Proposition 15.26 on a window limit for rows ending at their pole**, over (W3a-D):
apply `exists_continuous_eventual_originalRadius_sublevel_cover` at
`q = ((Y, 1), (A, T), η)`, `η = min ε √((S - T) / 2)`; the margin `-T - η² ∈ (-S, 0]` holds as
`η² ≤ (S - T)/2`, and `r^{-k-η} ≤ r^{-k-ε}` for `r ≤ r₀ < 1`. -/
theorem limitRowSlabLimitOnPoleSublevelCover_of_originalData (n Δ : ℕ)
    (hdata : LimitRowSlabLimitOnPoleOriginalDataStatement E) :
    LimitRowSlabLimitOnPoleSublevelCoverStatement E n Δ := by
  intro _ hn hΔ hΔn Y Z hTZ S hS φ R C hZ rad hrad A Tm hTmS x₀ hx₀ hbase ε hε
  subst hn
  obtain ⟨r₀, C₀, hcover⟩ := hΔ.exists_continuous_eventual_originalRadius_sublevel_cover
  have hST : 0 < S - (Tm : ℝ) := by linarith
  set η : ℝ := min ε (Real.sqrt ((S - Tm) / 2)) with hηdef
  have hη : 0 < η := lt_min hε (Real.sqrt_pos.mpr (by linarith))
  have hηε : η ≤ ε := min_le_left _ _
  have hη2 : η ^ 2 ≤ (S - Tm) / 2 := by
    have h1 : η ≤ Real.sqrt ((S - Tm) / 2) := min_le_right _ _
    calc η ^ 2 ≤ Real.sqrt ((S - Tm) / 2) ^ 2 := by gcongr
      _ = (S - Tm) / 2 := Real.sq_sqrt (by linarith)
  let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((Y, ⟨1, mem_Ioi.mpr one_pos⟩), (A, Tm), ⟨η, hη⟩)
  obtain ⟨hr₀, hC₀, hq⟩ := hcover q
  refine ⟨r₀ q, C₀ q, hr₀.1, ?_⟩
  intro r hr
  obtain ⟨-, hRt, -, hRb, hsing, -, -, -⟩ := id hZ
  obtain ⟨_, hsub⟩ := hsing
  obtain ⟨⟨t₀, ht₀⟩, p₀⟩ := x₀
  change t₀ = 0 at hx₀
  subst hx₀
  have hTinf : IsGreatest R.times 0 := ⟨ht₀, fun t ht => by rw [hRt] at ht; exact ht.2⟩
  have hI : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Ioc
  have hHinf : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hRb (Ioc (-S) 0) subset_rfl).concentrated
  obtain ⟨D, Sol, hi, hreg, hf, K, hK, hT, hanchor, hN, C', hdist, hR⟩ :=
    hdata Z hTZ S hS φ R C hZ rad hrad hTinf p₀
  have key := @hq (fun i => ModelChanged E (Z (φ i)).M) _ _ _ _ _ _ D Sol hi hreg hf K hK 0 hT
    (fun i => ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)) (Eventually.of_forall hanchor)
    (Eventually.of_forall hN) R.times R.flow hTinf p₀ hI hHinf
    (thm1528_poleKernel_support R hTinf hsub p₀)
  have hpast : (0 : ℝ) - (Tm : ℝ) - ((⟨η, hη⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈ R.times := by
    rw [hRt]
    change (0 : ℝ) - Tm - η ^ 2 ∈ Ioc (-S) 0
    have := Tm.coe_nonneg
    constructor
    · linarith
    · nlinarith [sq_nonneg η]
  have hk : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℤ) = (Module.finrank ℝ E : ℤ) + 2 - Δ := by
    omega
  obtain ⟨c, -, hcard, hcov⟩ := key C' hdist rad hR hpast r hr _ hk hbase
  refine ⟨c, hcard.trans ?_, hcov⟩
  have hkR : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) + 2 - Δ := by
    rw [Nat.cast_sub hΔn]
    push_cast
    ring
  have hr0 : 0 < (r : ℝ) := hr.1
  have hr1 : (r : ℝ) ≤ 1 := hr.2.trans hr₀.2.le
  have hC0 : 0 ≤ C₀ q := (zero_lt_one.trans hC₀).le
  rw [show -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε =
    -((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) - ε by rw [hkR]; ring]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_) hC0
  have hq2 : (((q.2.2 : Ioi (0 : ℝ))) : ℝ) = η := rfl
  linarith

end RicciFlow.Bamler.Structure
