/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowTiedCompactnessChildren
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassLocal
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import RicciFlow.Order.StrictMonoDiagonal

/-! # (G′), the tied windowed compactness, over Theorem 9.31(c) for moving points and capture

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (i) and lines 7127–7131;
Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`limitRowWindowTiedCompactness'_of_children` proves (G′)
`LimitRowWindowTiedCompactnessStatement'` (`CentredPastWindowTiedLimitChildrenPrime.lean`) over
the two children (G′-mv) `LimitRowGlueMovingPointStatement` and
(G′-conv) `LimitRowGlueCaptureStatement`
(`LimitRowWindowTiedCompactnessChildren.lean`). On the window `(a, b)`:

1. the window setting at `a` (`IsLimitRowSlabLimit.exists_setting_restrict`) and the glued maps
   `Dg` along the whole sequence (`limitRowSpacetimeWholeSequence'`);
2. the reads `rₘ(x) = y_{φ m}(Tₘ + t(x), Dg.map m x)` are `C⁰`-bounded on compacta (`lrwtk_C0`,
   from the space-time bound and (G′-mv)) and locally equicontinuous (`lrwtk_equicont`);
3. the regular part is second countable at left-accumulation times
   (`secondCountableTopology_regularPart_inter_isLeftAccumulationTime`; every time of `R` is one,
   `isLeftAccumulationTime_of_pair`), so the regular window points have a dense sequence `Dₖ`;
   bounded reads at `Dₖ` and a diagonal (`exists_strictMono_diagonal`) give `ξ` with the reads at
   every `Dₖ` convergent along `κ ∘ ξ`; equicontinuity makes the reads Cauchy at every regular
   window point; `y∞` is the limit;
4. the tie: a row sequence converging within `C` to `x` along `κ ∘ ξ ∘ θ` is eventually
   `Dg.map x'ₙ` with `x'ₙ → x` (G′-conv), so its values are close to the reads at `x`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The read `y_{φ m, j}(Tₘ + t(x), Dg.map m x)` of row coordinates along the glued maps. -/
def lrwtkRead [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (m : ℕ) (x : R.flow.SpaceTime) (j : Fin k) : ℝ :=
  y (φ m) j ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)

/-- **(G′) over (G′-mv) and (G′-conv).** See the module docstring. -/
theorem limitRowWindowTiedCompactness'_of_children
    (hmov : LimitRowGlueMovingPointStatement.{u} E)
    (hcap : LimitRowGlueCaptureStatement.{u} E) (k : ℕ) :
    LimitRowWindowTiedCompactnessStatement'.{u} E k := by
  intro _ Y Z y htol φ R C hlim a b hab hb0 hsm hheat hbd κ hκ
  have ha : a < 0 := hab.trans_le hb0
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hlim a N hlt hS hI hIn
    hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y Z htol φ R C hlim a N hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hAstar : ∀ {x : R.flow.SpaceTime}, x ∈ R.flow.regularPart → (x.time : ℝ) ∈ Ioo a b →
      x ∈ limitRowStar Z φ R C N a hI hIn hcompat := fun hx hxt =>
    mem_limitRowStar_of_mem_regularPart htol hlim hS hI hIn hcompat hx
      ⟨hxt.1, hxt.2.trans_le hb0⟩
  -- the reads: bound and equicontinuity
  have hsm' : ∀ j, ∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y (φ m) j)) (Icc ((Z (φ m)).T + a) ((Z (φ m)).T + b) ×ˢ univ) :=
    fun j => (hlim.1.tendsto_atTop.eventually hsm).mono fun m hm => hm j
  have hheat' : ∀ j, ∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) ((Z (φ m)).T + b), ∀ x,
      HasDerivWithinAt (fun s => y (φ m) j s x)
        (sliceLaplacian (Z (φ m)).S.base.metric s (y (φ m) j s) x)
        (Icc ((Z (φ m)).T + a) ((Z (φ m)).T + b)) s :=
    fun j => (hlim.1.tendsto_atTop.eventually hheat).mono fun m hm => hm j
  have hC0 : ∀ j, ∀ S : Set R.flow.SpaceTime, IsCompact S →
      S ⊆ limitRowStar Z φ R C N a hI hIn hcompat → (∀ x ∈ S, (x.time : ℝ) ∈ Ioo a b) →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |y (φ m) j ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb :=
    fun j S hSc hSs hSt => lrwtk_C0 hmov htol hlim ha hb0 hlt hS Dg y hbd j S hSc hSs hSt
  have heq : ∀ j, ∀ {x : R.flow.SpaceTime}, x ∈ R.flow.regularPart →
      (x.time : ℝ) ∈ Ioo a b → ∀ ε : ℝ, 0 < ε → ∃ O ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y₁ ∈ O,
        |lrwtkRead Dg y m y₁ j - lrwtkRead Dg y m x j| < ε :=
    fun j _ hx hxt _ hε => lrwtk_equicont htol hlim hb0 hlt hS Dg (fun m => y (φ m) j)
      (hsm' j) (hheat' j) (hC0 j) (hAstar hx hxt) hxt hε
  -- the dense family of regular window points
  have hsc : SecondCountableTopology ↥(R.flow.regularPart ∩
      {x : R.flow.SpaceTime | IsLeftAccumulationTime R.times (x.time : ℝ)}) :=
    secondCountableTopology_regularPart_inter_isLeftAccumulationTime R.flow
  by_cases hne : Nonempty ↥{p : ↥(R.flow.regularPart ∩
      {x : R.flow.SpaceTime | IsLeftAccumulationTime R.times (x.time : ℝ)}) |
      (((p : R.flow.SpaceTime)).time : ℝ) ∈ Ioo a b}
  swap
  · refine ⟨id, strictMono_id, fun _ _ => 0, fun θ _ x hx hxt => ?_⟩
    exact (hne ⟨⟨⟨x, hx, isLeftAccumulationTime_of_pair R x.time⟩, hxt⟩⟩).elim
  set dS := TopologicalSpace.denseSeq ↥{p : ↥(R.flow.regularPart ∩
      {x : R.flow.SpaceTime | IsLeftAccumulationTime R.times (x.time : ℝ)}) |
      (((p : R.flow.SpaceTime)).time : ℝ) ∈ Ioo a b} with hdSdef
  have hdS := TopologicalSpace.denseRange_denseSeq ↥{p : ↥(R.flow.regularPart ∩
      {x : R.flow.SpaceTime | IsLeftAccumulationTime R.times (x.time : ℝ)}) |
      (((p : R.flow.SpaceTime)).time : ℝ) ∈ Ioo a b}
  have hDreg : ∀ i, ((dS i : R.flow.SpaceTime)) ∈ R.flow.regularPart := fun i => (dS i).1.2.1
  have hDt : ∀ i, (((dS i : R.flow.SpaceTime)).time : ℝ) ∈ Ioo a b := fun i => (dS i).2
  have hdense : ∀ {x : R.flow.SpaceTime}, x ∈ R.flow.regularPart → (x.time : ℝ) ∈ Ioo a b →
      ∀ O ∈ 𝓝 x, ∃ i, ((dS i : R.flow.SpaceTime)) ∈ O := by
    intro x hx hxt O hO
    have hc : Continuous fun p : ↥{p : ↥(R.flow.regularPart ∩
        {x : R.flow.SpaceTime | IsLeftAccumulationTime R.times (x.time : ℝ)}) |
        (((p : R.flow.SpaceTime)).time : ℝ) ∈ Ioo a b} => ((p : R.flow.SpaceTime)) :=
      continuous_subtype_val.comp continuous_subtype_val
    obtain ⟨_, hz, i, rfl⟩ := mem_closure_iff_nhds.1
      (hdS ⟨⟨x, hx, isLeftAccumulationTime_of_pair R x.time⟩, hxt⟩) _
      (hc.continuousAt.preimage_mem_nhds hO)
    exact ⟨i, hz⟩
  -- the diagonal over the dense family
  let P : ℕ → (ℕ → ℕ) → Prop := fun i g => ∀ j, ∃ v : ℝ,
    Tendsto (fun n => lrwtkRead Dg y (κ (g n)) (dS i : R.flow.SpaceTime) j) atTop (𝓝 v)
  have hstep : ∀ i (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (g ∘ ψ) := by
    intro i g hg
    have hb : ∀ j, ∃ Cb : ℝ, ∀ᶠ m in atTop,
        |lrwtkRead Dg y m (dS i : R.flow.SpaceTime) j| ≤ Cb := fun j => by
      obtain ⟨Cb, hCb⟩ := hC0 j {(dS i : R.flow.SpaceTime)} isCompact_singleton
        (singleton_subset_iff.2 (hAstar (hDreg i) (hDt i))) (by rintro _ rfl; exact hDt i)
      exact ⟨Cb, hCb.mono fun m hm => hm _ rfl⟩
    choose Cb hCb using hb
    have hs : IsCompact (Set.pi univ fun j => Icc (-Cb j) (Cb j)) :=
      isCompact_univ_pi fun j => isCompact_Icc
    have hfr : ∃ᶠ n in atTop, (fun j => lrwtkRead Dg y (κ (g n)) (dS i : R.flow.SpaceTime) j) ∈
        Set.pi univ fun j => Icc (-Cb j) (Cb j) :=
      (((hκ.comp hg).tendsto_atTop.eventually (eventually_all.2 hCb)).mono
        fun n hn j _ => abs_le.1 (hn j)).frequently
    obtain ⟨v, -, ψ, hψ, hv⟩ := hs.tendsto_subseq' hfr
    exact ⟨ψ, hψ, fun j => ⟨v j, tendsto_pi_nhds.1 hv j⟩⟩
  have hsub : ∀ i (f : ℕ → ℕ), StrictMono f → P i f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P i (f ∘ ψ) := by
    intro i f _ hP ψ hψ j
    obtain ⟨v, hv⟩ := hP j
    exact ⟨v, hv.comp hψ.tendsto_atTop⟩
  obtain ⟨dd, hdd, hPd⟩ := _root_.exists_strictMono_diagonal hstep hsub
  have hconvD : ∀ i j, ∃ v : ℝ,
      Tendsto (fun n => lrwtkRead Dg y (κ (dd n)) (dS i : R.flow.SpaceTime) j) atTop (𝓝 v) := by
    intro i j
    obtain ⟨v, hv⟩ := hPd i j
    exact ⟨v, (tendsto_add_atTop_iff_nat
      (f := fun n => lrwtkRead Dg y (κ (dd n)) (dS i : R.flow.SpaceTime) j) i).1 hv⟩
  -- the reads converge at every regular window point
  have hconvA : ∀ {x : R.flow.SpaceTime}, x ∈ R.flow.regularPart → (x.time : ℝ) ∈ Ioo a b →
      ∀ j, ∃ v : ℝ, Tendsto (fun n => lrwtkRead Dg y (κ (dd n)) x j) atTop (𝓝 v) := by
    intro x hx hxt j
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨O, hO, hOev⟩ := heq j hx hxt (ε / 3) (by positivity)
    obtain ⟨i, hi⟩ := hdense hx hxt O hO
    obtain ⟨v, hv⟩ := hconvD i j
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hv.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((hκ.comp hdd).tendsto_atTop.eventually hOev)
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have h1 : |lrwtkRead Dg y (κ (dd m)) (dS i : R.flow.SpaceTime) j -
        lrwtkRead Dg y (κ (dd m)) x j| < ε / 3 := hN2 m (le_of_max_le_right hm) _ hi
    have h2 : |lrwtkRead Dg y (κ (dd n)) (dS i : R.flow.SpaceTime) j -
        lrwtkRead Dg y (κ (dd n)) x j| < ε / 3 := hN2 n (le_of_max_le_right hn) _ hi
    have h3 : |lrwtkRead Dg y (κ (dd m)) (dS i : R.flow.SpaceTime) j -
        lrwtkRead Dg y (κ (dd n)) (dS i : R.flow.SpaceTime) j| < ε / 3 := by
      have := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
      rwa [Real.dist_eq] at this
    rw [Real.dist_eq]
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨yinf, hyinf⟩ : ∃ yinf : Fin k → R.flow.SpaceTime → ℝ, ∀ {x : R.flow.SpaceTime},
      x ∈ R.flow.regularPart → (x.time : ℝ) ∈ Ioo a b → ∀ j,
        Tendsto (fun n => lrwtkRead Dg y (κ (dd n)) x j) atTop (𝓝 (yinf j x)) :=
    ⟨fun j x => limUnder atTop fun n => lrwtkRead Dg y (κ (dd n)) x j,
      fun hx hxt j => tendsto_nhds_limUnder (hconvA hx hxt j)⟩
  -- the tie
  refine ⟨dd, hdd, yinf, fun θ hθ x hx hxt => ?_⟩
  intro xs hxs l
  have hσ : StrictMono fun n => κ (dd (θ n)) := hκ.comp (hdd.comp hθ)
  obtain ⟨x', hx'c, hx'ev⟩ := hcap Y Z htol φ R C hlim a N ha hlt hS hI hIn hcompat Dg
    (fun n => κ (dd (θ n))) hσ x (hAstar hx hxt) (fun _ => (x.time : ℝ)) tendsto_const_nhds
    xs hxs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨O, hO, hOev⟩ := heq l hx hxt (ε / 2) (half_pos hε)
  have h3 : Tendsto (fun n => lrwtkRead Dg y (κ (dd (θ n))) x l) atTop (𝓝 (yinf l x)) :=
    (hyinf hx hxt l).comp hθ.tendsto_atTop
  filter_upwards [hx'c hO, hσ.tendsto_atTop.eventually hOev, hx'ev,
    Metric.tendsto_nhds.1 h3 (ε / 2) (half_pos hε)] with n hn1 hn2 hn3 hn4
  have hv : y (φ (κ (dd (θ n)))) l ((Z (φ (κ (dd (θ n))))).T + (x.time : ℝ)) (xs n) =
      lrwtkRead Dg y (κ (dd (θ n))) (x' n) l := by
    rw [lrwtkRead, hn3.1, hn3.2]
  have h2 : |lrwtkRead Dg y (κ (dd (θ n))) (x' n) l - lrwtkRead Dg y (κ (dd (θ n))) x l| <
      ε / 2 := hn2 _ hn1
  have h4 : |lrwtkRead Dg y (κ (dd (θ n))) x l - yinf l x| < ε / 2 := by
    rwa [Real.dist_eq] at hn4
  rw [Real.dist_eq, hv]
  rw [abs_lt] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

end RicciFlow.Bamler.Structure
