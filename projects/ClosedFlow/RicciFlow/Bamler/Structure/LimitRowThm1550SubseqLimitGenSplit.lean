/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowKernelTiedWindowMapsProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier

/-! # (L-Gen) `LimitRowThm1550SubseqLimitStatementGen k` split by conjunct

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345; proof of (i)–(iii) 5346–5360).

(L-Gen) asks, for any glued maps `D` of a window and any subsequence `κ`, for a further
subsequence `κ ∘ ρ` and `y∞` with (L-c) `Thm1550Converges D y (κ ∘ ρ) y∞`, (i) Gram, (ii) Hessian,
(iii) time invariance on `ℛ_{(a,0)}`, and (L-p) the pointwise reads. Here:

* (L-g) Gram: **proved** for every `k` from (L-c), `ℛ ⊆ ℛ*` (`limitRowRegularStar`) and the slice
  child `strongSplittingSliceGram` (`thm1550Gram_of_converges`).
* (L-g) Hessian: **proved** for `2 ≤ dim E` (`strongSplittingSliceHessian_of_two_le`); for
  `dim E = 1` from Gram and the generic child (L-h1) `UnitGradientHessianDimOneStatement`
  (`thm1550Hessian_of_converges`).
* (L-p) pointwise reads: **proved** from (L-c) (`thm1550Read_of_converges`): the chart of a
  regular point has its whole slice in `ℛ_{(a,0)}`, and `C^∞` convergence on compacta gives
  convergence at the chart image of the point.
* (L-t) time invariance: the existing child `Thm1550TimeInvariantStatement k` (Thm1550Full).
* (L-c) compactness along a further subsequence of `κ`: the new child
  `LimitRowThm1550SubseqCompactnessStatement k`.

Glue: `limitRowThm1550SubseqLimitGen_of_children` (L-Gen ⇐ L-c + L-h1 + L-t); corollaries
(b-lines-Gen) `limitRowTiedLinesOfTieGen_of_thm1550Children` and the `n = 4` (b-lines)
`limitRowTiedLinesOfTie_of_thm1550Children`. No hypothesis here is `hstar`, B1 or
`NashRowOriginalRadius*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open children -/

variable (E) in
/-- **Child (L-c): Theorem 15.50 space-time compactness along a further subsequence** (TeX
5346–5348: "standard local derivative estimates and `Prop_properties_splitting_map`"). For any
glued maps `D` of a window and any subsequence `κ`, a further subsequence `κ ∘ ρ` and `y∞` with
local smooth convergence `yⁱ → y∞` on `ℛ_{(a,0)}` through `D` (`Thm1550Converges`).

*Why true.* As `Thm1550CompactnessStatement k` (Thm1550Full), whose proof only uses estimates that
are uniform in the row index: the moment bounds 12.21 (`eq_yi_2m_bound`) and the kernel floor of
`D` bound `yⁱ` in `L²` on compacta of `ℛ*`; interior parabolic estimates for `□ yⁱ = 0` and the
fields `ψ^* g → g`, `ψ^* ∂_t → ∂_t` of `D` give `C^m` bounds of the chart reads on space-time
compacta; Arzelà–Ascoli with a diagonal over a countable compact exhaustion of `ℛ_{(a,0)}`
(`Cor_RRstar_RR`), run on the rows `φ ∘ κ`, gives `ρ`.
*Paper check.* `k = 0`: `ρ = id`, the conclusion is vacuous in `l`. Flat `ℝⁿ` rows, linear `yⁱ`,
`D.map = id`: `y∞` linear, convergence is equality. Not vacuous: the hypotheses hold for flat rows.
*Size.* 400+ (port of the slice compactness `LimitFromStrongSplittingCompactness` to space-time
chart reads; split next: (c1) `C⁰` bound on compacta, (c2) chart `C^m` bounds, (c3) diagonal). -/
def LimitRowThm1550SubseqCompactnessStatement (k : ℕ) : Prop :=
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
        Thm1550Converges D y (κ ∘ ρ) yinf

/-- **Child (L-h1): unit gradient forces zero Hessian in dimension one** (generic Riemannian
geometry; used for (ii) when `dim E = 1`, where `strongSplittingSliceHessian_of_two_le` does not
apply).

*Why true.* In a local coordinate `x`, `g = h dx²`, `|∇f|² = f'²/h = 1`, so `f'² = h`,
`2 f' f'' = h'`, and `∇²f = f'' - Γ f'` with `Γ = h'/(2h)`: `f'' = h'/(2 f') = Γ f'` since
`f'² = h`. Invariantly: `0 = ∇|∇f|² = 2 ∇²f(·, ∇f)` and `∇f ≠ 0` spans `T_zN`.
*Paper check.* `N = ℝ`, `g = dx²`, `f = x + c`: `∇²f = 0`. Not vacuous (`f = x`).
*Size.* 80–150 (one chart computation with `chartHessianTensor`; `d = 1` so all sums are single
terms). -/
def UnitGradientHessianDimOneStatement : Prop :=
  ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ), d = 1 →
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    (∀ z, g.inner z (gradientFun g f z) (gradientFun g f z) = 1) →
    ∀ z, hessTensorAt g f z = 0

/-! ## The proved conjuncts -/

section Conjuncts

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {k : ℕ}
  {y : ∀ i, Fin k → ℝ → (Z i).M → ℝ} {ξ : ℕ → ℕ} {yinf : Fin k → R.flow.SpaceTime → ℝ}

/-- **(L-p) The pointwise reads from the space-time convergence.** A point of `ℛ_{(a,0)}` lies
in a regular chart whose whole slice at its time lies in `ℛ_{(a,0)}`; the slice convergence of
`Thm1550Converges` in the chart at the point gives the read at its image. -/
theorem thm1550Read_of_converges {D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat}
    (hconv : Thm1550Converges D y ξ yinf) :
    ∀ z ∈ thm1550Reg R.flow a, ∀ l : Fin k,
      Tendsto (fun n => y (φ (ξ n)) l ((Z (φ (ξ n))).T + z.time) (D.map (ξ n) z)) atTop
        (𝓝 (yinf l z)) := by
  rintro z ⟨⟨c, hnhds, ⟨p, σ⟩, rfl⟩, haz, hz0⟩ l
  have hpts : ∀ q, c.toSpaceTime (q, ⟨σ, σ.2⟩) ∈ thm1550Reg R.flow a :=
    fun q => ⟨⟨c, hnhds, _, rfl⟩, haz, hz0⟩
  have hcv := (hconv.2 c σ σ.2 hpts).2 l (chartAt (EuclideanSpace ℝ (Fin c.dim)) p)
    (chart_mem_atlas _ p)
  have ht := tendsto_of_cInf hcv (mem_chart_target _ p)
  rw [OpenPartialHomeomorph.left_inv _ (mem_chart_source _ p)] at ht
  exact ht

variable (Y Z y) in
/-- **(L-g) Gram, every `k`**, from the space-time convergence along any subsequence. -/
theorem thm1550Gram_of_converges
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i))
    (hZ : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (hξ : StrictMono ξ)
    (hconv : Thm1550Converges D y ξ yinf) : Thm1550Gram R.flow a yinf := by
  have hsub := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  intro c s hs hpts j l p
  have hpts' : ∀ q, c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun q => hsub (hpts q)
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs⟩) (hpts' p)
  have hs0 : s < 0 := (hpts p).2.2
  obtain ⟨hsm, hcv⟩ := hconv.2 c s hs hpts
  exact strongSplittingSliceGram k Y Z y hlim hy φ hZ.1 s hs0 c.dim c.Carrier (c.metric s) hd
    (D.sliceConvergence c s hs hpts') ξ hξ (fun l q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩)))
    ⟨hsm, hcv⟩ j l p

variable (Y Z y) in
/-- **(L-g) Hessian, every `k`**: `strongSplittingSliceHessian_of_two_le` when `2 ≤ dim E`;
from Gram and (L-h1) when `dim E = 1`. -/
theorem thm1550Hessian_of_converges (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i))
    (hZ : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (hξ : StrictMono ξ)
    (hconv : Thm1550Converges D y ξ yinf) : Thm1550Hessian R.flow a yinf := by
  have hgram := thm1550Gram_of_converges Y Z y hlim hy hZ hS D hξ hconv
  have hsub := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  intro c s hs hpts l p
  have hpts' : ∀ q, c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun q => hsub (hpts q)
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs⟩) (hpts' p)
  obtain ⟨hsm, hcv⟩ := hconv.2 c s hs hpts
  by_cases h2 : 2 ≤ Module.finrank ℝ E
  · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
    have hs0 : s < 0 := (hpts p).2.2
    exact strongSplittingSliceHessian_of_two_le (E := E) (k := k) h2 Y Z y hlim hy φ hZ.1 s hs0
      c.dim c.Carrier (c.metric s) hd (D.sliceConvergence c s hs hpts') ξ hξ
      (fun l q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) ⟨hsm, hcv⟩ l p
  · have h1 : Module.finrank ℝ E = 1 := by
      have := NeZero.ne (Module.finrank ℝ E)
      omega
    exact hH1 c.dim c.Carrier (c.metric s) _ (hd.trans h1) (hsm l)
      (fun q => (hgram c s hs hpts l l q).trans (ite_eq_left rfl)) p

end Conjuncts

/-! ## The glue -/

/-- **(L-Gen) over (L-c), (L-h1) and (L-t)**, every `k`. -/
theorem limitRowThm1550SubseqLimitGen_of_children {k : ℕ}
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E k)
    (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hT : Thm1550TimeInvariantStatement.{u} E k) :
    LimitRowThm1550SubseqLimitStatementGen.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D κ hκ
  obtain ⟨ρ, hρ, yinf, hconv⟩ := hC Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D κ hκ
  have hξ : StrictMono (κ ∘ ρ) := hκ.comp hρ
  have hhess := thm1550Hessian_of_converges Y Z y hH1 hlim hy hZ hS D hξ hconv
  refine ⟨ρ, hρ, yinf, hconv, thm1550Gram_of_converges Y Z y hlim hy hZ hS D hξ hconv, hhess,
    hT Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D _ hξ yinf hconv hhess, ?_⟩
  exact thm1550Read_of_converges hconv

/-! ## Corollaries -/

/-- **(b-lines-Gen) over (L-c), (L-h1) and (L-t)**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_thm1550Children {n k : ℕ}
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E k)
    (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hT : Thm1550TimeInvariantStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_subseqLimit (limitRowThm1550SubseqLimitGen_of_children hC hH1 hT)

/-- **(b-lines) at `n = 4` over (L-c), (L-h1) and (L-t) at `k = 2`.** -/
theorem limitRowTiedLinesOfTie_of_thm1550Children
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E 2)
    (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hT : Thm1550TimeInvariantStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_subseqLimit (limitRowThm1550SubseqLimitGen_of_children hC hH1 hT)

end RicciFlow.Bamler.Structure
