/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrime
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreSubseq
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # Limit-compatible age-`a₀` charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776, `k = n - 1`, `Δ = 1`), used in the proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58; `Cor_RRstar_RR` (Bamler III l.5264).

The primed same-chart children of `CodimTwoConeSameChartsPrime.lean` take the hypothesis
`G₀.LimitCompatible R C`. This file supplies it: the at-age charts of
`CodimTwoSliceConeLimitAtAgeProof.lean` are built over a slice convergence that is the slice
`-a` of glued maps of Theorem 9.31, and then the age-`a` charts come with a
`LimitCompatible` witness (`codimTwoConeRadialChartsAtAgeCompatGen_of_children`).

## The `∂_t`-orbit clause of `patch`

The last clause of `LimitCompatible.patch` asks that the points `c(c'⁻¹ v, t)`, `v ∈ V`,
`t ∈ [-2, -1]`, lie in `ℛ*` of the window. It is **proved** here, with no child and on the
full window `[-2, -1]`: such a point is a regular point of `R` (its chart time is interior to
`c.times`, so `c` witnesses Definition 9.11), at a window time (`w < -2`); a regular point of
`R` at a window time is regular in the window flow (`limitRowWindowPoint_mem_regularPart`), and
regular window points are in `smoothSet` (`limitRowRegularStar`, `ℛ ⊆ ℛ*`, proved). No
`ℛ = ℛ*` hypothesis is used (`mem_limitRowStar_of_mem_regularPart`).

## Proved here, over two named children

* `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen E n` (**new child**): the regular slice
  child `CodimTwoRegularSliceConeDataAtAgeStatementGen` of the slice cone limit, with the slice
  convergence given as the slice of glued maps on a given window, together with regular-chart
  patches covering the times `[-2, -1]` (`CodimTwoSliceGlueCompat`);
* `SplitRadialConeStructureStatement n` (existing child, the cone theorem).

Then `codimTwoConeRadialChartsAtAgeCompatGen_of_children` gives
`CodimTwoConeRadialChartsAtAgeCompatStatementGen E n`: the frozen at-age statement
`CodimTwoConeRadialChartsAtAgeStatementGen E n` with a `LimitCompatible` witness for the
charts; `codimTwoConeRadialChartsAtAgeGen_of_compat` forgets the witness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Regular points at window times lie in `ℛ*` -/

omit [FiniteDimensional ℝ E] in
/-- A chart point at a time interior to the chart times is a regular point (Definition 9.11). -/
theorem regularChart_toSpaceTime_mem_regularPart {I : Set ℝ}
    {F : MetricFlow.{u} I} (c : F.RegularChart) (y : c.Carrier) {t : ℝ}
    (ht : t ∈ interior c.times) (h : t ∈ c.times) :
    c.toSpaceTime (y, ⟨t, h⟩) ∈ F.regularPart :=
  ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht), ⟨(y, ⟨t, h⟩), rfl⟩⟩

/-- **Regular points of `R` at window times lie in `ℛ*` of the window** (`ℛ ⊆ ℛ*`,
`limitRowRegularStar`, with `limitRowWindowPoint_mem_regularPart`). -/
theorem mem_limitRowStar_of_mem_regularPart [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {w : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) {x : R.flow.SpaceTime}
    (hx : x ∈ R.flow.regularPart) (hxw : (x.time : ℝ) ∈ Ioo w 0) :
    x ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
  ⟨hxw, limitRowRegularStar E Y Z hlim φ R C hZ w M hS hI hIn hcompat
    (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M w _ hxw _ hx)⟩

/-! ## The slice of glued maps with regular-chart patches -/

/-- **A slice convergence as the slice of glued maps, with regular-chart patches**: an
inclusion `ι : N → R.flow.SpaceTime` of the slice manifold with `L.chart i = D.map i ∘ ι`,
and near each point of `N` a regular chart `c` whose times contain `[-2, -1]` in their
interior, through which `ι` reads smoothly at the time `-a`. -/
structure CodimTwoSliceGlueCompat [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    {w : ℝ} {M : ℕ}
    {hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)}
    {κ : ℕ → ℕ} {a : ℝ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 n) N}
    (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
    (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ) where
  /-- The inclusion `ℛ_{-a} → R.flow.SpaceTime`. -/
  incl : N → R.flow.SpaceTime
  /-- The slice charts are the glued maps on the slice. -/
  chart_eq : ∀ i (x : N), L.chart i x = D.map i (incl x)
  /-- Regular-chart patches covering the times `[-2, -1]` (the limit is static). -/
  patch : ∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
      (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ Icc (-2 : ℝ) (-1) ⊆ interior c.times ∧
    ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
      (θ : N → EuclideanSpace ℝ (Fin c.dim)),
      IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
      ∀ x' ∈ W, ∃ h : -a ∈ c.times, incl x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)

/-! ## The new child and the target -/

variable (E) in
/-- **Child (the regular slice at age `a` as a slice of glued maps; Paper II, Theorems 9.31
and 9.58; the Claim `eq_tdrrm_q_bound`, lines 5803–5836, line 5838; the static limit, lines
5915–5926).** `CodimTwoRegularSliceConeDataAtAgeStatementGen`, on a given window `Ioo w 0` with
`Setting`, with in addition glued maps `D` along the subsequence and the slice convergence
written as the slice `-a` of `D` with regular-chart patches (`CodimTwoSliceGlueCompat`).

Why true. Take `D` from Theorem 9.31 along a further subsequence (the gluing child
`LimitRowSpacetimeGlueAlongStatement`), `N = ℛ_{-a}` (the regular slice manifold), `ι` its
inclusion, and `L` the slice of `D` at `-a`, so `L.chart i = D.map i ∘ ι` by definition; the
capture, completeness and volume clauses are those of
`CodimTwoRegularSliceConeDataAtAgeStatementGen` for this `L` (see its docstring: there `L` is
already the slice `-a` of the maps of Theorems 9.31/9.58). Patches: by the Claim of line
5926 and `Thm_limit_from_almost_cone` the limit is static and `ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋` is
invariant under `∂_t`, so a small ball `B ⊂ ℛ_{-a}` around `x` flows along `∂_t` to a static
regular chart `B × (-3, 0)`, whose times contain `[-2, -1]` in their interior; `θ` is an
atlas chart of `B` read through `ι` (smooth by Theorem 9.12(a): the smooth structure of
`ℛ_{-a}` is that of the regular charts). -/
def CodimTwoRegularSliceConeDataAtAgeCompatStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g)
          (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (fun i => s (ψ i))),
          Nonempty (CodimTwoSliceGlueCompat L D) ∧ Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∀ z, 0 < q z →
              (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
              ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

variable (E) in
/-- **Target (radial cone charts at one age, limit compatible).**
`CodimTwoConeRadialChartsAtAgeStatementGen` with a `LimitCompatible` witness for the charts. -/
def CodimTwoConeRadialChartsAtAgeCompatStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Link : Type) (_ : Fintype Link), Nonempty Link ∧
          ∃ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a,
            Nonempty (G₀.LimitCompatible (φ := φ) (s := fun i => s (ψ i)) R C)

/-- The limit-compatible target implies the frozen at-age statement. -/
theorem codimTwoConeRadialChartsAtAgeGen_of_compat {n : ℕ}
    (h : CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n) :
    CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ψ, hψ, Link, hfin, hne, G₀, -⟩ :=
    h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  exact ⟨ψ, hψ, Link, hfin, hne, ⟨G₀⟩⟩

/-! ## The assembly -/

/-- **Limit-compatible radial cone charts at one age** over the slice-of-glued-maps child and
the cone theorem. The window is `Ioo (-3) 0`; the patches' `∂_t`-orbit clause is
`mem_limitRowStar_of_mem_regularPart`. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (-3)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, D, ⟨P⟩, hNe, hcap, hdata⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC (-3) M hlt hS hI hIn hcompat s hs a ha
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨ψ₂, hψ₂, yinf, hyinf, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ hφ' (-a) ht n N g hE.symm L
  obtain ⟨ψ₃, hψ₃, q, hq, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hψ₂ hyinf
  have hχ : StrictMono (ψ₂ ∘ ψ₃) := hψ₂.comp hψ₃
  have hyχ := hyinf.comp hψ₃
  obtain ⟨hcomplete, hvol⟩ := hdata (ψ₂ ∘ ψ₃) hχ yinf q hyχ hq
  have hc : 0 < (4 * a)⁻¹ := by have := ha.1; positivity
  obtain ⟨Link, hfin, hne, Θ, hΘs, hΘi, hΘg, hΘq, hΘy, hΘsurj⟩ :=
    hB h2 N g yinf q hyinf.1 hq.1 hgram hhess henergy hqhess hcomplete _ hc hvol hNe
  let : Fintype Link := Fintype.ofFinite Link
  let G : CodimTwoSliceConeLimitGen X y (fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i))))) Link a :=
    { Carrier := N
      metric := g
      conv := L.subseq hχ
      coord := yinf
      coord_smooth := hyinf.1
      coord_converges := fun j c hc => by
        simp only [sub_eq_add_neg]
        exact hyχ.2 j c hc
      radialLimit := q
      radialLimit_smooth := hq.1
      radial_converges := fun c hc => by
        simp only [sub_eq_add_neg]
        exact hq.2 c hc
      cone := Θ
      cone_smooth := hΘs
      cone_injOn := hΘi
      cone_isometry := hΘg
      cone_radial := hΘq
      cone_coord := hΘy
      capture := fun ρ hρ => sliceConeCapture L hχ (fun j => (hyinf.1 j).continuous) hq hcap
        hΘq hΘy hΘsurj ρ hρ }
  have hσ : StrictMono fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i)))) := hφ'.comp hχ
  refine ⟨fun i => ψ₁ (ψ₂ (ψ₃ i)), hψ₁.comp hχ, Link, inferInstance, hne,
    G.toAgeCharts hσ htol hsplit ha, ⟨?_⟩⟩
  exact
    { w := -3
      w_lt := by norm_num
      M := M
      shiftStart_lt := hlt
      setting := hS
      hI := hI
      hIn := hIn
      hcompat := hcompat
      maps := D.subseq hχ
      cone := fun b z => P.incl (Θ b z)
      chart_eq := fun i b z _ => P.chart_eq _ _
      patch := fun b z hz => by
        obtain ⟨c, c', hc', hcI, W, V, θ, hW, hxW, hV, hVt, hθs, hθV, hθe⟩ := P.patch (Θ b z)
        refine ⟨c, c', hc', hcI, {z' | 0 < z'.1} ∩ Θ b ⁻¹' W, V, θ ∘ Θ b,
          (hΘs b).continuousOn.isOpen_inter_preimage
            (CodimTwoSliceConeLimitGen.isOpen_halfSpace _) hW,
          ⟨hz, hxW⟩, inter_subset_left, hV, hVt, ?_, fun z' hz' => hθV hz'.2,
          fun z' hz' => hθe _ hz'.2, ?_⟩
        · exact contMDiffOn_iff_contDiffOn.mp
            (hθs.comp ((hΘs b).mono inter_subset_left) fun z' hz' => hz'.2)
        · intro v _ t htI h
          refine mem_limitRowStar_of_mem_regularPart htol hZ hS hI hIn hcompat
            (regularChart_toSpaceTime_mem_regularPart c _ (hcI htI) h) ?_
          exact (show t ∈ Ioo (-3 : ℝ) 0 from ⟨by linarith [htI.1], by linarith [htI.2]⟩) }

end RicciFlow.Bamler.Structure
