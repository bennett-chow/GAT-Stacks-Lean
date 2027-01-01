/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastSplittingActionAssembly
import RicciFlow.Bamler.Structure.CentredLimitPastRicciFlatGenProof
import RicciFlow.Bamler.Structure.LimitRowRegularReachProof
import RicciFlow.Bamler.Structure.Thm1550KernelIdentityClosed

/-! # (S2′) tied lines: general `n` and `n = 4` over two new children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345, (v) proof 5390–5434) and lines 7123–7131
(`SYNChangeBaseConv`, `eq_RR_RR_star_R_n_2`); Bamler II, arXiv:2008.09298v2, Theorem 6.40.

## General `n` (first)

* (b-lines-Gen) `LimitRowTiedLinesOfTieStatementGen E n k`: the port (`Fin 2 ↦ Fin k`,
  `4 ↦ n`) of (b-lines) `LimitRowTiedLinesOfTieStatement`; CHILD. The `n = 4` (b-lines) is its
  instance (`limitRowTiedLinesOfTie_of_gen`).
* `limitRowTiedSplittingLinesGen_of_lines`: (b-Gen) `LimitRowTiedSplittingLinesStatementGen`
  over (b-lines-Gen) and the existing dimension-free node (b-bd)
  `LimitRowSplittingCoordBoundStatement E k` (OPEN: its draft `LimitRowSplittingCoordBoundProof`
  is untracked and does not build), with the proved (G′) `limitRowWindowTiedCompactness' k`;
  port of `limitRowTiedSplittingLines_of_children'`.
* (a′-Gen) `CentredPastBaseChangeTransportStatementGen'`: the port of (a′)
  `CentredPastBaseChangeTransportStatement'` to the Gen rows (`pastLimitRow` pole `sᵢ + 1/2`,
  `baseRow` pole `sᵢ`); CHILD.
* `CentredSplitRowsGen.baseRow_strongSplit`: the base rows carry the strong splitting maps (port of
  `CentredPastRows.baseRow_split`).
* `centredPastTiedLinesGen'_of_children`: (S2′-Gen) over hComp-Gen (the existing node
  `Thm1550CompletenessStatement E n 2 (n - 2)`), (a′-Gen) and (b-Gen), with the proved
  reach `limitRowRegularReach`; port of `centredPastTiedLines'_of_children'`.
  `centredPastTiedLinesGen'_of_lines`: the same with (b-Gen) over hbd and (b-lines-Gen).
* `centredLimitWindowGradientLinesGen'_of_baseChangeLines`: (α2a′-Gen) over W-Gen and the same.

## `n = 4`

* `centredPastTiedLines'_of_baseChangeLines`: (S2′) over (a′), (b-lines) and hbd at `k = 2`,
  the leaves (G′) and (c) of `centredPastTiedLines'_of_children''` being proved.
* `centredLimitSpacetimeSplitting_of_baseChangeLines`, `centredLimitWindowGradientLines'_of_
  baseChangeLines`: the frozen `CentredLimitSpacetimeSplittingStatement` and (α2a′) over hComp,
  hbd, (a′) and (b-lines) (hKer is proved: `thm1550KernelIdentity`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## General `n`: the lines of a tied limit -/

variable (E) in
/-- **Child (b-lines-Gen): lines of a tied limit, `k` coordinates, dimension `n`** (Bamler III
Theorem 15.50 (ii), (v), TeX lines 5331–5434, at `Δ = 2`; port of (b-lines)
`LimitRowTiedLinesOfTieStatement`, `Fin 2 ↦ Fin k`, `4 ↦ n`; the proved premise (iv)
`thm1550KernelIdentity` is dropped). For strong splitting maps `yᵢ` of limit rows with
tolerance `→ 0`, an `𝔽`-limit `(φ, R, C)`, and `y∞` tied along `ζ ∘ ξ ∘ ρ`, for **every** `ρ`, at
every regular point of negative time: through every regular point of negative time passes a
`1`-Lipschitz curve in the regular part of its slice along which `y∞_l` increases at unit rate.

*Why true.* Theorem 15.50 (i)–(iii) along a further subsequence of `ζ ∘ ξ` gives a smooth limit
`y'∞` on `ℛ_{<0}` with orthonormal gradients and vanishing Hessian; the ties along every `ρ` pin
`y∞ = y'∞` at every regular point of negative time (each is reached along a tail,
`limitRowRegularReach`); (iv) is `thm1550KernelIdentity` and (v) is the premise hComp at `Δ = 2`
(whose splitting-regularity input `CanonicalSplittingRegularity n 2` is proved), giving the
complete gradient lines. `n` and `k` enter only as dimension and number of maps.
*Paper check.* `k = 0`: `l : Fin 0`, vacuous. `k = 1`: the single field `∇y∞`. `n = 4, k = 2`:
(b-lines) (`limitRowTiedLinesOfTie_of_gen`). Not vacuous: flat `ℝⁿ` rows with linear maps.
*Size.* As (b-lines): the Theorem 15.50 (i)–(iii) limit and the pinning, 300–500. -/
def LimitRowTiedLinesOfTieStatementGen (n k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E n 2 k →
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ ζ : ℕ → ℕ, StrictMono ζ →
      ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
        (∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ xs : ∀ n, (Z (φ (ζ (ξ (ρ n))))).M,
          CentredLimitPointsConverge C (ζ ∘ ξ ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
            Tendsto (fun n => y (φ (ζ (ξ (ρ n)))) a ((Z (φ (ζ (ξ (ρ n))))).T + x.time) (xs n))
              atTop (𝓝 (yinf a x))) →
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ l : Fin k,
          ∃ γ : ℝ → R.flow.Slice x.time, γ 0 = x.point ∧
            (∀ σ, (⟨x.time, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) ∧
            LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨x.time, γ σ⟩ = yinf l x + σ

/-- **The `n = 4` (b-lines) is the instance `n = 4`, `k = 2` of (b-lines-Gen).** -/
theorem limitRowTiedLinesOfTie_of_gen (h : LimitRowTiedLinesOfTieStatementGen.{u} E 4 2) :
    LimitRowTiedLinesOfTieStatement.{u} E := by
  intro _ hComp _ hdim
  exact h hComp hdim

variable (E) in
/-- **(b-Gen): tied splitting lines, `k` coordinates, dimension `n`** (port of (b)
`LimitRowTiedSplittingLinesStatement`). Proved below over (b-lines-Gen). -/
def LimitRowTiedSplittingLinesStatementGen (n k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E n 2 k →
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ ζ : ℕ → ℕ, StrictMono ζ →
      ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        (∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ xs : ∀ n, (Z (φ (ζ (ξ (ρ n))))).M,
          CentredLimitPointsConverge C (ζ ∘ ξ ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
            Tendsto (fun n => y (φ (ζ (ξ (ρ n)))) a ((Z (φ (ζ (ξ (ρ n))))).T + x.time) (xs n))
              atTop (𝓝 (yinf a x))) ∧
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ l : Fin k,
          ∃ γ : ℝ → R.flow.Slice x.time, γ 0 = x.point ∧
            (∀ σ, (⟨x.time, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) ∧
            LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨x.time, γ σ⟩ = yinf l x + σ

/-- **(b-Gen) over (b-lines-Gen)** (port of `limitRowTiedSplittingLines_of_children'`, with the
dimension-free (G′) `limitRowWindowTiedCompactness' k` discharged, over the existing (b-bd).
(G′) on the windows `(-(m + 2), -(m + 2)⁻¹)`, a diagonal over `m`, `y∞(x)` read on
a window containing `t(x)`, then (b-lines-Gen). -/
theorem limitRowTiedSplittingLinesGen_of_lines {n k : ℕ}
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E k)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n k) :
    LimitRowTiedSplittingLinesStatementGen.{u} E n k := by
  intro _ hComp hdim Y Z y htol hsplit φ R C hlim ζ hζ
  have hG := limitRowWindowTiedCompactness' (E := E) k
  set aw : ℕ → ℝ := fun m => -((m : ℝ) + 2) with haw
  set bw : ℕ → ℝ := fun m => -((m : ℝ) + 2)⁻¹ with hbw
  have hm2 : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 2 := fun m => by positivity
  have hab : ∀ m, aw m < bw m := fun m => by
    have h1 : ((m : ℝ) + 2)⁻¹ < (m : ℝ) + 2 := by
      have : ((m : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
      linarith [m.cast_nonneg (α := ℝ)]
    simp only [haw, hbw]
    linarith
  have hb0 : ∀ m, bw m ≤ 0 := fun m => by
    simp only [hbw, neg_nonpos]
    exact (inv_pos.2 (hm2 m)).le
  have hev : ∀ m, ∀ᶠ i in atTop, Icc ((Z i).T + aw m) ((Z i).T + bw m) ⊆
      Icc (splittingStart (Z i).T (Z i).tolerance 1) (splittingEnd (Z i).T (Z i).tolerance 1) := by
    intro m
    filter_upwards [(tendsto_order.1 htol).2 _ (inv_pos.2 (hm2 m))] with i hi
    have hε := (Z i).tolerance_mem.1
    have h1 : (m : ℝ) + 2 < (Z i).tolerance⁻¹ := (lt_inv_comm₀ hε (hm2 m)).1 hi
    refine Icc_subset_Icc ?_ ?_
    · simp only [splittingStart, one_pow, mul_one, haw]
      linarith
    · simp only [splittingEnd, one_pow, mul_one, hbw]
      linarith
  have hsm : ∀ m, ∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i j)) (Icc ((Z i).T + aw m) ((Z i).T + bw m) ×ˢ univ) := fun m => by
    filter_upwards [hev m] with i hi j
    exact ((hsplit i).smooth j).mono (prod_mono hi subset_rfl)
  have hheat : ∀ m, ∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((Z i).T + aw m) ((Z i).T + bw m), ∀ x,
      HasDerivWithinAt (fun s => y i j s x) (sliceLaplacian (Z i).S.base.metric s (y i j s) x)
        (Icc ((Z i).T + aw m) ((Z i).T + bw m)) s := fun m => by
    filter_upwards [hev m] with i hi j s hs x
    exact ((hsplit i).heat j s (hi hs) x).mono hi
  let P : ℕ → (ℕ → ℕ) → Prop := fun m f => ∃ yk : Fin k → R.flow.SpaceTime → ℝ,
    ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo (aw m) (bw m) →
      LimitRowPointTieAt C y (fun n => ζ (f (θ n))) (x.time : ℝ) (fun l => yk l x) x
  have hstep : ∀ m (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (g ∘ ψ) := by
    intro m g hg
    obtain ⟨ξ, hξ, yk, ht⟩ := hG Y Z y htol φ R C hlim (aw m) (bw m) (hab m) (hb0 m) (hsm m)
      (hheat m) (fun x hx hxw => hbd Y Z y htol hsplit φ R C hlim x hx
        (hxw.2.trans_le (hb0 m))) (ζ ∘ g) (hζ.comp hg)
    exact ⟨ξ, hξ, yk, fun θ hθ x hx hxw => ht θ hθ x hx hxw⟩
  have hsub : ∀ m (f : ℕ → ℕ), StrictMono f → P m f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P m (f ∘ ψ) := by
    rintro m f - ⟨yk, ht⟩ ψ hψ
    exact ⟨yk, fun θ hθ x hx hxw => ht (ψ ∘ θ) (hψ.comp hθ) x hx hxw⟩
  obtain ⟨d, hd, hP⟩ := _root_.exists_strictMono_diagonal hstep hsub
  choose yk hyk using hP
  have hwin : ∀ t : ℝ, ∃ m : ℕ, t < 0 → t ∈ Ioo (aw m) (bw m) := by
    intro t
    by_cases ht : t < 0
    · obtain ⟨m, hm⟩ := exists_nat_gt (max (-t) (-t)⁻¹)
      have h1 : -t < (m : ℝ) + 2 := by linarith [le_max_left (-t) (-t)⁻¹]
      have h2 : (-t)⁻¹ < (m : ℝ) + 2 := by linarith [le_max_right (-t) (-t)⁻¹]
      have h3 : ((m : ℝ) + 2)⁻¹ < -t := inv_lt_of_inv_lt₀ (by linarith) h2
      exact ⟨m, fun _ => ⟨by simp only [haw]; linarith, by simp only [hbw]; linarith⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose mw hmw using hwin
  set yinf : Fin k → R.flow.SpaceTime → ℝ := fun l x => yk (mw (x.time : ℝ)) l x with hyinf
  have htie : ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
      ∀ xs : ∀ n, (Z (φ (ζ (d (ρ n))))).M,
      CentredLimitPointsConverge C (ζ ∘ d ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
        Tendsto (fun n => y (φ (ζ (d (ρ n)))) a ((Z (φ (ζ (d (ρ n))))).T + x.time) (xs n))
          atTop (𝓝 (yinf a x)) := by
    intro x hx hx0 ρ hρ xs hc a
    obtain ⟨m, hm⟩ : ∃ m, m = mw (x.time : ℝ) := ⟨_, rfl⟩
    have hmx : (x.time : ℝ) ∈ Ioo (aw m) (bw m) := hm ▸ hmw _ hx0
    have hsh : StrictMono fun n : ℕ => n + m := fun _ _ h => Nat.add_lt_add_right h m
    have hc' := hc.comp hsh
    have hge : ∀ n, m ≤ ρ (n + m) := fun n =>
      (Nat.le_add_left m n).trans (hρ.id_le (n + m))
    set θ : ℕ → ℕ := fun n => ρ (n + m) - m with hθ
    have hθm : StrictMono θ := fun i j hij => by
      simp only [hθ]
      exact Nat.sub_lt_sub_right (hge i) (hρ (Nat.add_lt_add_right hij m))
    have heq : ∀ n, ((ζ ∘ d ∘ ρ) ∘ fun n => n + m) n = ζ ((fun j => d (j + m)) (θ n)) :=
      fun n => by simp only [Function.comp_apply, hθ, Nat.sub_add_cancel (hge n)]
    obtain ⟨xs', hc'', hf⟩ := hc'.congr_index heq
    have ht := hyk m θ hθm x hx hmx xs' hc'' a
    have ht' : Tendsto (fun n => y (φ (ζ (d (ρ (n + m))))) a
        ((Z (φ (ζ (d (ρ (n + m)))))).T + x.time) (xs (n + m))) atTop (𝓝 (yk m a x)) :=
      ht.congr fun n => (hf (fun i q => y i a ((Z i).T + x.time) q) n).symm
    have hy : yinf a x = yk m a x := by simp only [hyinf, hm]
    rw [hy]
    exact (tendsto_add_atTop_iff_nat m).1 ht'
  exact ⟨d, hd, yinf, htie, hlines hComp hdim Y Z y htol hsplit φ R C hlim ζ hζ d hd yinf htie⟩

/-! ## General `n`: the base rows and the base change -/

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

/-- **The Gen base rows carry the strong splitting maps of `h.split`** at their pole `(pᵢ, sᵢ)`
(port of `CentredPastRows.baseRow_split`): on the band every time is before the pole, so the
regular-slab kernel's conjugate measures agree with the supplied ones. -/
theorem baseRow_strongSplit [NeZero (Module.finrank ℝ E)]
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) (hent : h.BaseEntropy Y) (i : ℕ) :
    IsStrongSplittingMap (h.baseRow Y hent i).S.base.metric (h.baseRow Y hent i).K
      (h.baseRow Y hent i).T (h.baseRow Y hent i).tolerance 1 (h.baseRow Y hent i).p
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))) := by
  have hs := h.split i
  have hTX : s i ≤ (X i).time := by linarith [h.pole_after i]
  have hmeas : ∀ t ∈ Icc (splittingStart (s i) (δ i) 1) (splittingEnd (s i) (δ i) 1),
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (s i) (p i) t =
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (s i) (p i) t := by
    intro t ht
    have hlt : t < s i := by
      have h2 := ht.2
      simp only [splittingEnd, one_pow, mul_one] at h2
      linarith [h.tol_pos i]
    exact (X i).atRegularPole_conjugateKernelMeasure_eq _ (s i) (h.baseLt i)
      (h.baseSlab i) (h.kernel_start i) hTX ht.1 hlt (p i)
  refine ⟨hs.smooth, hs.heat, fun a b => ?_, fun a t ht => ?_⟩
  · change splittingGramError (X i).data.S.base.metric (h.basePole i).kernel (s i) (δ i) 1
      (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))) a b ≤
      ENNReal.ofReal (δ i)
    have heq : splittingGramError (X i).data.S.base.metric (h.basePole i).kernel (s i)
        (δ i) 1 (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i)
          (p i))) a b =
        splittingGramError (X i).data.S.base.metric (X i).kernel (s i) (δ i) 1 (p i)
          (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))) a b := by
      unfold splittingGramError
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp only [hmeas t ht]
    rw [heq]
    exact hs.gram a b
  · change (∫ x, splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))
      a t x ∂conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (s i)
        (p i) t) = 0
    rw [hmeas t ht]
    exact hs.mean a t ht

end CentredSplitRowsGen

variable (E) in
/-- **Child (a′-Gen): a constructive change of basepoint for the Gen limit rows** (Bamler III
lines 7123–7125, `SYNChangeBaseConv`; Bamler II Theorem 6.40, `Thm_change_basepoints`; port of
(a′) `CentredPastBaseChangeTransportStatement'`, rows `CentredPastRows ↦ CentredSplitRowsGen`).
Let `(φ, R, C)` be an `𝔽`-limit of the rows `h.pastLimitRow` (pole `(pᵢ, sᵢ + 1/2)`). Along
every subsequence `σ` there are a further `κ`, an entropy bound `Y'` for the base rows
`h.baseRow` (pole `(pᵢ, sᵢ)`), **some** `𝔽`-limit `(φ ∘ σ ∘ κ, R', C')` of the base rows, and slice
isometries `ι_t : R_t ≃ᵢ R'_{t'}`, `t' = t + 1/2`, `t < -1/2`, preserving regular parts, such that
row points converging within `C` along `σ ∘ κ ∘ ρ` to a regular `x` converge within `C'` along `ρ`
to `ι x` (same row points, same row time `sᵢ + 1/2 + t = sᵢ + t'`), for every `ρ`.

*Why true.* As (a′): build `R'`, `C'` from `C` (centre point limit, change of basepoint
`fLimitChangeBasepoint`, shift by `1/2` and the base-row slab identification); compatibility
holds by construction, `ι` from uniqueness of the limit at each time of the open window. The
argument reads the rows only through their slabs, kernels and poles; `n` enters nowhere.
*Paper check.* Not vacuous: flat `ℝⁿ` rows, `R' = R`, `C' = C` shifted, `ι = id`, `κ = id`.
*`n = 4` counterpart.* (a′), split in `CentredPastBaseChangeTransportChildren.lean:401`.
*Size.* As (a′): 300–450 (port of the (a′) children). -/
def CentredPastBaseChangeTransportStatementGen' (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (Y' : ℝ) (hent' : h.BaseEntropy Y')
      (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') (φ ∘ σ ∘ κ) R' o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit (h.baseRow Y' hent') (φ ∘ σ ∘ κ) R' C' ∧
      ∃ ι : ∀ (t : R.times) (t' : R'.times), (t' : ℝ) = t + 1 / 2 → (t : ℝ) < -1 / 2 →
          R.flow.Slice t ≃ᵢ R'.flow.Slice t',
        (∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
            (⟨t', ι t t' ht hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart) ∧
        ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ xs : ∀ m, (X (φ (σ (κ (ρ m))))).data.M,
            CentredLimitPointsConverge C (σ ∘ κ ∘ ρ) (fun _ => (t : ℝ)) xs ⟨t, x⟩ →
            CentredLimitPointsConverge C' ρ (fun _ => (t' : ℝ)) xs ⟨t', ι t t' ht hlt x⟩

/-! ## General `n`: the closer -/

/-- **(S2′-Gen) over hComp-Gen, (a′-Gen) and (b-Gen)** (port of
`centredPastTiedLines'_of_children'`). (a′-Gen) along `κ₁` gives `κ`, `Y'`, a base limit
`(φ ∘ κ₁ ∘ κ, R', C')` and `ι`; (b-Gen) along the identity gives the tied limit `y'` of the
base rows with its lines. At `x ∈ ℛ_{<-1/2}` with tail
`M`, a reach (`limitRowRegularReach`) along `κ₁ ∘ (· + M)` restricted to
`κ₁ ∘ κ ∘ ξb ∘ (· + M)` converges within `C` to `x` and within `C'` to `ι x`, so
`y∞(x) = y'(ι x)`; lines of `y'` pulled back by `ι⁻¹` are the claimed lines. -/
theorem centredPastTiedLinesGen'_of_children {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hb : LimitRowTiedSplittingLinesStatementGen.{u} E n (n - 2)) :
    CentredPastTiedLinesStatementGen'.{u} E n := by
  intro _ _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ₁ hκ₁ yinf htie _ _
  obtain ⟨κ, hκ, Y', hent', R', C', hlim', ι, hιreg, hιconv⟩ :=
    ha' hdim hn A X y s p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξb, hξb, y', hy'tie, hy'lines⟩ := hb hComp hdim Y' (h.baseRow Y' hent')
    (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
    (h.baseRow_tolerance_tendsto Y' hent') (fun i => h.baseRow_strongSplit Y' hent' i)
    (φ ∘ κ₁ ∘ κ) R' C' hlim' id strictMono_id
  have hR' : R'.times = Iic 0 := hlim'.2.1
  have hid : ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2)
      (hlt : (t : ℝ) < -1 / 2) (x : R.flow.Slice t),
      (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → ∀ a,
        yinf a ⟨t, x⟩ = y' a ⟨t', ι t t' ht hlt x⟩ := by
    intro t t' ht hlt x hx a
    obtain ⟨M, hlive, hM⟩ := htie ⟨t, x⟩ ⟨hx, hlt⟩
    have hMm : StrictMono (· + M : ℕ → ℕ) := fun _ _ hmn => Nat.add_lt_add_right hmn M
    obtain ⟨xs₀, hxs₀⟩ := limitRowRegularReach Y (h.pastLimitRow Y hent) φ R C hlim
      (κ₁ ∘ (· + M)) (hκ₁.comp hMm) ⟨t, x⟩ hx (by change (t : ℝ) < 0; linarith) hlive
    have hθ : StrictMono (κ ∘ ξb) := hκ.comp hξb
    have hθge : ∀ m, M ≤ κ (ξb (m + M)) :=
      fun m => (Nat.le_add_left M m).trans (hθ.id_le (m + M))
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ, ∀ m, ψ m + M = κ (ξb (m + M)) :=
      ⟨fun m => κ (ξb (m + M)) - M, fun m => Nat.sub_add_cancel (hθge m)⟩
    have hψ : StrictMono ψ := by
      intro m m' hmm
      have h1 : κ (ξb (m + M)) < κ (ξb (m' + M)) := hθ (Nat.add_lt_add_right hmm M)
      have h2 := hψdef m
      have h3 := hψdef m'
      omega
    have hψeq : (κ₁ ∘ (· + M)) ∘ ψ = κ₁ ∘ κ ∘ ξb ∘ (· + M) := by
      funext m
      change κ₁ (ψ m + M) = κ₁ (κ (ξb (m + M)))
      rw [hψdef]
    have hQ : ∀ ρ' : ℕ → ℕ, (κ₁ ∘ (· + M)) ∘ ψ = ρ' → ∃ xs : ∀ m, (X (φ (ρ' m))).data.M,
        CentredLimitPointsConverge C ρ' (fun _ => (t : ℝ)) xs ⟨t, x⟩ ∧
        Tendsto (fun m => centredPoleCoordsGen B y s p (φ (ρ' m)) a
          (s (φ (ρ' m)) + 1 / 2 + t) (xs m)) atTop (𝓝 (yinf a ⟨t, x⟩)) := by
      rintro ρ' rfl
      refine ⟨fun m => xs₀ (ψ m), ?_, (hM xs₀ hxs₀ a).comp hψ.tendsto_atTop⟩
      obtain ⟨xs₁, hxs₁, hcv⟩ := hxs₀
      exact ⟨fun j => xs₁ (ψ j), fun j => hxs₁ (ψ j),
        MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hψ hcv⟩
    obtain ⟨xs, hxs, hT₁⟩ := hQ _ hψeq
    have hcv' := hιconv t t' ht hlt x hx (ξb ∘ (· + M)) (hξb.comp hMm) xs hxs
    have hT₂ := hy'tie ⟨t', ι t t' ht hlt x⟩ ((hιreg t t' ht hlt x).1 hx)
      (by change (t' : ℝ) < 0; rw [ht]; linarith) (· + M) hMm xs hcv' a
    refine tendsto_nhds_unique (hT₁.congr fun m => ?_) hT₂
    have htime : ∀ j : ℕ, s j + 1 / 2 + (t : ℝ) = s j + (t' : ℝ) :=
      fun j => by rw [ht]; ring
    change centredPoleCoordsGen B y s p _ a (s _ + 1 / 2 + (t : ℝ)) (xs m) = _
    rw [htime]
    rfl
  intro t ht x hx l
  have hlt : (t : ℝ) < -1 / 2 := ht
  let t' : R'.times := ⟨(t : ℝ) + 1 / 2, by rw [hR']; exact mem_Iic.2 (by linarith)⟩
  have htt : (t' : ℝ) = t + 1 / 2 := rfl
  have hx' : (⟨t', ι t t' htt hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart :=
    (hιreg t t' htt hlt x).1 hx
  obtain ⟨γ', hγ0, hγreg, hγlip, hγcal⟩ :=
    hy'lines ⟨t', ι t t' htt hlt x⟩ hx' (by change (t : ℝ) + 1 / 2 < 0; linarith) l
  have hreg : ∀ σ, (⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart := fun σ =>
    (hιreg t t' htt hlt _).2 (by rw [IsometryEquiv.apply_symm_apply]; exact hγreg σ)
  refine ⟨fun σ => (ι t t' htt hlt).symm (γ' σ), ?_, hreg, ?_, fun σ => ?_⟩
  · change (ι t t' htt hlt).symm (γ' 0) = x
    rw [hγ0]
    exact IsometryEquiv.symm_apply_apply _ x
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [IsometryEquiv.dist_eq]
    exact hγlip.dist_le_mul a b
  · change yinf l ⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ = yinf l ⟨t, x⟩ + σ
    rw [hid t t' htt hlt _ (hreg σ) l, hid t t' htt hlt x hx l, IsometryEquiv.apply_symm_apply]
    exact hγcal σ

/-- **(S2′-Gen) over hComp-Gen, hbd, (a′-Gen) and (b-lines-Gen).** -/
theorem centredPastTiedLinesGen'_of_lines {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredPastTiedLinesStatementGen'.{u} E n :=
  centredPastTiedLinesGen'_of_children hComp ha' (limitRowTiedSplittingLinesGen_of_lines hbd hlines)

/-- **(α2a′-Gen) over (W-Gen), hComp-Gen, hbd, (a′-Gen) and (b-lines-Gen)**: (S2′-Gen) by
`centredPastTiedLinesGen'_of_lines`, then `centredLimitWindowGradientLinesGen'_of_tiedLines`
(J208, with (S3′-Gen) proved). -/
theorem centredLimitWindowGradientLinesGen'_of_baseChangeLines {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n)
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_tiedLines hW
    (centredPastTiedLinesGen'_of_lines hComp hbd ha' hlines)

/-! ## `n = 4` -/

/-- **(S2′) over (a′), (b-lines) and hbd**: `centredPastTiedLines'_of_children''` with the
proved (G′) `limitRowWindowTiedCompactness' 2` and (c) `limitRowRegularReach`. -/
theorem centredPastTiedLines'_of_baseChangeLines
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredPastTiedLinesStatement'.{u} E :=
  centredPastTiedLines'_of_children'' ha' (limitRowWindowTiedCompactness' 2) hbd hlines
    limitRowRegularReach

/-- **The frozen `n = 4` spacetime splitting over hComp, hbd, (a′) and (b-lines)** (hKer is proved,
`thm1550KernelIdentity`; (S1′), (S3′) proved). -/
theorem centredLimitSpacetimeSplitting_of_baseChangeLines
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredLimitSpacetimeSplittingStatement.{u} E :=
  centredLimitSpacetimeSplitting_of_tiedLines' hComp thm1550KernelIdentity
    (centredPastTiedLines'_of_baseChangeLines hbd ha' hlines)

/-- **(α2a′) at `n = 4` over hComp, hbd, (a′) and (b-lines).** -/
theorem centredLimitWindowGradientLines'_of_baseChangeLines
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    CentredLimitWindowGradientLinesStatement'.{u} E :=
  centredLimitWindowGradientLines'_of_tiedLines hComp thm1550KernelIdentity
    (centredPastTiedLines'_of_baseChangeLines hbd ha' hlines)

/-- **(α2a′) at `n = 4` over hComp, hbd, (a′) and (b-lines-Gen) at `n = 4`, `k = 2`.** -/
theorem centredLimitWindowGradientLines'_of_baseChangeLinesGen
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E 4 2) :
    CentredLimitWindowGradientLinesStatement'.{u} E :=
  centredLimitWindowGradientLines'_of_baseChangeLines hComp hbd ha'
    (limitRowTiedLinesOfTie_of_gen hlines)

end RicciFlow.Bamler.Structure
