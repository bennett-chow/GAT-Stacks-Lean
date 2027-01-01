/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSplittingCoordBoundGenProof
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoProved

/-! # (b-lines-Gen) `LimitRowTiedLinesOfTieStatementGen n k` over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345; proof of (i)–(iii) 5346–5360, (v)
5390–5434) and the setup of Section 15 (the maps `ψᵢ` with `Kⁱ ∘ (ψᵢ, ψᵢ) → K`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31 (glued maps, point convergence (c)).

`limitRowTiedLinesOfTieGen_of_children` proves (b-lines-Gen) for every `n`, `k` over

* (W) `LimitRowKernelTiedWindowMapsStatement` (dimension- and `k`-free): around every regular
  point of negative time, a window `Ioo a 0` with its `Setting`, and glued maps `D` with the
  source's kernel tie whose reads `D.map κₙ z` converge to `z` within `C` (at the constant time
  `t(z)`) along every subsequence of rows living on the window;
* (L-Gen) `LimitRowThm1550SubseqLimitStatementGen k`: Theorem 15.50 (i)–(iii) through any glued
  maps `D`, along a further subsequence of any given `κ`, with the pointwise reads.

The glue: (W) at `x`; (L-Gen) along `ζ ∘ ξ ∘ (· + M)`; (iv) is the proved
`thm1550KernelIdentity`; (v) is hComp at `Δ = 2` (with the proved
`canonicalSplittingRegularity_two_proved n`); the ties along every `ρ` pin the given `y∞` to the
smooth limit on `ℛ_{(a,0)}` (uniqueness of limits of the `D`-reads, which converge within `C`);
the lines of the smooth limit lie in `ℛ_{t(x)} ⊆ ℛ_{(a,0)}`, so they are lines of `y∞`.

Corollaries: the `n = 4` (b-lines) `limitRowTiedLinesOfTie_of_children`, (S2′-Gen)
`centredPastTiedLinesGen'_of_comp_children`, (S2′) `centredPastTiedLines'_of_tiedChildren` and
the frozen `CentredLimitSpacetimeSplittingStatement`
(`centredLimitSpacetimeSplitting_of_tiedChildren`).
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
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **Child (W): kernel-tied window maps with point convergence** (Bamler II Theorem 9.31 (a),
(c); Bamler III Section 15 setup, the maps `ψᵢ` with `Kⁱ ∘ (ψᵢ, ψᵢ) → K` on `ℛ* × ℛ*`;
`Cor_RRstar_RR`). Around every regular point `x` of negative time there are a window
`Ioo a 0 ∋ t(x)` with rows living on it from `M` on, its `Setting`, and glued maps `D` with the
kernel tie, whose reads `D.map κₙ z` at the constant time `t(z)` converge to `z` within `C`
along every subsequence `κ ≥ M`, at every `z ∈ ℛ_{(a,0)}`.

*Why true.* Take `a < t(x)`, `a < 0`; `εᵢ → 0` gives `M`. The window inherits the setting of
the slab limit (fully defined, `H_n`-concentrated rows, convergence within `C` on compact time
intervals; the limit times `Ioo a 0` have no maximum). The glued maps of Theorem 9.31 along the
whole sequence (`LimitRowSpacetimeWholeSequenceStatement'`, built from `C` itself) satisfy 9.31(c)
at points of `ℛ* ⊇ ℛ_{(a,0)}` (`limitRowRegularStar`), hence along every subsequence; the source
chooses its `ψᵢ` with the two-point kernel convergence (`LimitRowSpacetimeMaps'.kernel_pairs`).
*Paper check.* Flat `ℝⁿ` rows: `D.map i = id`, the kernels are the Euclidean heat kernels.
*Size.* 250–400 (assembly of the 9.31 maps with the kernel-pair clause and the window setting). -/
def LimitRowKernelTiedWindowMapsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 →
      ∃ a : ℝ, a < x.time ∧ ∃ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) ∧
        Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) ∧
        ∃ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
          (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
          (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
          (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
          D.Thm1550KernelTie ∧
          ∀ κ : ℕ → ℕ, StrictMono κ → (∀ n, M ≤ κ n) → ∀ z ∈ thm1550Reg R.flow a,
            CentredLimitPointsConverge C κ (fun _ => (z.time : ℝ)) (fun n => D.map (κ n) z) z

variable (E) in
/-- **Child (L-Gen): Theorem 15.50 (i)–(iii) along a further subsequence** (TeX 5346–5360, with
`Prop_properties_splitting_map` and 12.21). For any glued maps `D` of a window and any
subsequence `κ`, a further subsequence `κ ∘ ρ` and `y∞` with local smooth convergence through
`D` (`Thm1550Converges`), (i) Gram, (ii) Hessian, (iii) time invariance on `ℛ_{(a,0)}`, and the
pointwise reads `yⁱ(D.map κ(ρ n) z) → y∞(z)` at every `z ∈ ℛ_{(a,0)}`.

*Why true.* `Thm1550CompactnessStatement` (Arzelà–Ascoli in space-time from the local derivative
estimates of `□ yⁱ = 0` and the `L²` bounds 12.21), run on the subsequence `κ` (the estimates are
uniform in `i`); (i), (ii) are the slice children (`strongSplittingSliceGram`, the slice
Hessian; `∫ |∇²yⁱ|² dν → 0`), (iii) is `∂_t y∞ = Δ y∞ = tr ∇²y∞ = 0`; the pointwise read is
the `C⁰` part of the convergence in a chart about `z` whose slice lies in `ℛ_{(a,0)}`.
*Paper check.* `k = 0` trivial. Flat `ℝⁿ`, linear `yⁱ`: `y∞` linear. Not vacuous.
*Size.* 400+ (the space-time compactness is the bulk; split next). -/
def LimitRowThm1550SubseqLimitStatementGen (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (κ : ℕ → ℕ), StrictMono κ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        Thm1550Converges D y (κ ∘ ρ) yinf ∧ Thm1550Gram R.flow a yinf ∧
        Thm1550Hessian R.flow a yinf ∧ Thm1550TimeInvariant R.flow a yinf ∧
        ∀ z ∈ thm1550Reg R.flow a, ∀ l : Fin k,
          Tendsto (fun n => y (φ (κ (ρ n))) l ((Z (φ (κ (ρ n)))).T + z.time)
            (D.map (κ (ρ n)) z)) atTop (𝓝 (yinf l z))

/-! ## The closer -/

/-- **(b-lines-Gen) over (W) and (L-Gen)**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_children {n k : ℕ}
    (hW : LimitRowKernelTiedWindowMapsStatement.{u} E)
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k := by
  intro _ hComp hdim Y Z y htol hsplit φ R C hlim ζ hζ ξ hξ yinf htie x hx hxt l
  obtain ⟨a, hax, M, hlt, hS, hI, hIn, hcompat, D, hktie, hpt⟩ :=
    hW Y Z htol φ R C hlim x hx hxt
  have hκ₀ : StrictMono fun n => ζ (ξ (n + M)) := fun _ _ hmn =>
    hζ (hξ (Nat.add_lt_add_right hmn M))
  obtain ⟨ρ, hρ, yinf', hconv, hgram, hhess, htime, hread⟩ :=
    hL Y Z y htol hsplit φ R C hlim a M hlt hS hI hIn hcompat D _ hκ₀
  have hker := thm1550KernelIdentity (E := E) (k := k) Y Z y htol hsplit φ R C hlim a M hlt hS
    hI hIn hcompat D _ (hκ₀.comp hρ) yinf' hconv hgram hhess htime hktie
  have hcomp := hComp hdim (canonicalSplittingRegularity_two_proved.{u} n) le_rfl Y Z y htol
    hsplit φ R C hlim a M hlt hS hI hIn hcompat D _ (hκ₀.comp hρ) yinf' hconv hgram hhess htime
    hktie hker
  have hρ' : StrictMono fun n => ρ n + M := fun _ _ hmn => Nat.add_lt_add_right (hρ hmn) M
  have hM : ∀ n, M ≤ (ζ ∘ ξ ∘ fun n => ρ n + M) n := fun n =>
    (Nat.le_add_left M (ρ n)).trans ((hξ.id_le _).trans (hζ.id_le _))
  have hpin : ∀ z ∈ thm1550Reg R.flow a, ∀ l : Fin k, yinf' l z = yinf l z := by
    intro z hz l
    have hc := hpt _ (hζ.comp (hξ.comp hρ')) hM z hz
    exact tendsto_nhds_unique (hread z hz l) (htie z hz.1 hz.2.2 _ hρ' _ hc l)
  have hxa : x ∈ thm1550Reg R.flow a := ⟨hx, hax, hxt⟩
  obtain ⟨γ, h0, hreg, hlip, hlin⟩ := hcomp x hxa l
  refine ⟨γ, h0, hreg, hlip, fun σ => ?_⟩
  have hzσ : (⟨x.time, γ σ⟩ : R.flow.SpaceTime) ∈ thm1550Reg R.flow a := ⟨hreg σ, hax, hxt⟩
  rw [← hpin _ hzσ l, ← hpin x hxa l]
  exact hlin σ

/-! ## Corollaries -/

/-- **(b-lines) at `n = 4` over (W) and (L-Gen) at `k = 2`.** -/
theorem limitRowTiedLinesOfTie_of_children
    (hW : LimitRowKernelTiedWindowMapsStatement.{u} E)
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_gen (limitRowTiedLinesOfTieGen_of_children hW hL)

/-- **(S2′-Gen) over hComp-Gen, (a′-Gen), (W) and (L-Gen).** -/
theorem centredPastTiedLinesGen'_of_comp_children {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hW : LimitRowKernelTiedWindowMapsStatement.{u} E)
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E (n - 2)) :
    CentredPastTiedLinesStatementGen'.{u} E n :=
  centredPastTiedLinesGen'_of_comp_lines hComp ha' (limitRowTiedLinesOfTieGen_of_children hW hL)

/-- **(S2′) at `n = 4` over (a′), (W) and (L-Gen) at `k = 2`.** -/
theorem centredPastTiedLines'_of_tiedChildren
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hW : LimitRowKernelTiedWindowMapsStatement.{u} E)
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E 2) :
    CentredPastTiedLinesStatement'.{u} E :=
  centredPastTiedLines'_of_lines ha' (limitRowTiedLinesOfTie_of_children hW hL)

/-- **The frozen `n = 4` spacetime splitting over hComp, (a′), (W) and (L-Gen) at `k = 2`.** -/
theorem centredLimitSpacetimeSplitting_of_tiedChildren
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hW : LimitRowKernelTiedWindowMapsStatement.{u} E)
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E 2) :
    CentredLimitSpacetimeSplittingStatement.{u} E :=
  centredLimitSpacetimeSplitting_of_lines hComp ha' (limitRowTiedLinesOfTie_of_children hW hL)

end RicciFlow.Bamler.Structure
