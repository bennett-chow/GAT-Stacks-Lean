/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeLimitCompatibleProof

/-! # The regular slice at one age as a slice of glued maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(the Claim `eq_tdrrm_q_bound`, lines 5803–5836, line 5838) and the proof of
`Prop_eps_reg_codim_2` (the static Claim, lines 5926–5935); Bamler II, Theorems 9.31 and 9.58.

The child `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen E n` of
`CodimTwoConeLimitCompatibleProof.lean` is closed here
(`codimTwoRegularSliceConeDataAtAgeCompat_of_children`) over

* `CodimTwoRegularSliceConeDataAtAgeStatementGen E n` (existing child: the regular slice
  `ℛ_{-a}` with capture, completeness and finite Gaussian volume, for *some* slice
  convergence `L'`);
* `LimitRowSpacetimeGlueAlongStatement E` (existing child: Theorem 9.31, the glued maps `D`
  along a further subsequence on the given window);
* `CodimTwoSliceGlueIdentifyStatementGen E n` (**new child**, Theorem 9.31 uniqueness of
  smooth limits): along a further subsequence, `L'` is identified with the slice `-a` of the
  glued maps, through an inclusion `ι : N → ℛ_{-a}` that reads smoothly through regular
  charts, with the capture and the chart-wise limits transferred;
* `CodimTwoRegularChartStaticExtendStatementGen E n` (**new child**, the static Claim of
  line 5926): every regular chart reading at time `-a` is, near each point, read through a
  regular chart whose times contain `[-2, -1]` in their interior.

## Why a transfer child is needed

The existing data child produces its slice convergence `L'` existentially, with no relation to
the glued maps. The target asks for the slice convergence to be the slice `-a` of `D`,
`L.chart i = D.map i ∘ ι`. A slice of `D` is a different slice convergence onto the same
limit; the capture, completeness and volume clauses of `L'` pass to it only through the
identification of the two limits (uniqueness of `C^∞_loc` limits up to isometry), which is the
content of `CodimTwoSliceGlueIdentifyStatementGen`. Given that identification the transfer is
proved here: completeness and volume depend only on `(N, g, y∞, q∞)`, and `L`-limits are
`L'`-limits.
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

/-! ## The two new children -/

variable (E) in
/-- **Off-route (false as stated for constant `χ`; see
`Checks/ClaudeAGlueConstChi001`). Use the primed sibling
`CodimTwoSliceGlueIdentifyStatementGen'` (`CodimTwoSliceGlueIdentifyStrictProof.lean`) with
`StrictMono χ`.**

**Child (identification of a slice convergence with the slice of glued maps; Paper II,
Theorem 9.31 and its proof, Theorem 9.12(a); Bamler III, lines 5803–5838).** In the situation
of `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen` (window `Ioo w 0` with `Setting`),
let `L'` be a slice convergence at time `-a`, `a ∈ (1, 2)`, along `φ ∘ κ` onto a Hausdorff
σ-compact `n`-manifold `(N, g)`, and `D` glued maps along `κ`. Then along a further
subsequence `ψ` there are glued maps `D'` along `κ ∘ ψ` (equal to `D ∘ ψ` when `-a` is a window
time), an inclusion `ι : N → R.flow.SpaceTime` and a slice convergence `L` along `φ ∘ κ ∘ ψ`
onto the same `(N, g)` with

* `L.chart i = D'.map i ∘ ι`;
* near each point `ι` reads smoothly at time `-a` through a regular chart whose times contain
  `-a` in their interior;
* the chart images of compacta under `L'` lie eventually in chart images of compacta under
  `L`, and every chart-wise limit along `L` is the chart-wise limit along `L'` at the
  corresponding indices.

Why true. The chart images `L'.chart i (K)` of compacta have uniform curvature-radius and
kernel floors (fields of `L'`), so by the capture of Theorem 9.31 they lie eventually in
`D.map i` of a compact subset of `ℛ*_{-a} = ℛ_{-a}` (`limitRowRegularStar`, `ℛ ⊆ ℛ*`). The maps
`Φ_i = D.map_i⁻¹ ∘ L'.chart_i` are then defined on compacta, almost isometric, and after a
further subsequence converge in `C^∞_loc` (Arzelà–Ascoli) to an isometric embedding
`ι : (N, g) → (ℛ_{-a}, g^∞_{-a})`, smooth through the regular charts by Theorem 9.12(a). Put
`L.chart i = D.map_i ∘ ι` on `ι⁻¹(D.domain i)`; its fields are those of `D` read through `ι`.
Since `L.chart_i = L'.chart_i ∘ Φ_i⁻¹ ∘ ι` with `Φ_i⁻¹ ∘ ι → id` in `C^∞_loc`, chart images of
compacta and chart-wise `C^∞_loc` limits correspond. When `-a ≤ w`, `D'` is `D` with its maps
redefined off their domains (which avoid the time `-a`) by the glued maps of a window
`Ioo w' 0`, `w' < -a`, along a common subsequence. -/
def CodimTwoSliceGlueIdentifyStatementGen (n : ℕ) : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ),
        ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
        ∃ (D' : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn
            hcompat (fun i => κ (ψ i)))
          (ι : N → R.flow.SpaceTime)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ (ψ i))) (-a) g),
          (-a ∈ Ioo w 0 → D' = D.subseq hψ) ∧
          (∀ i (x : N), L.chart i x = D'.map i (ι x)) ∧
          (∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
              (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
              (θ : N → EuclideanSpace ℝ (Fin c.dim)),
              IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
              ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
              ∀ x' ∈ W, ∃ h : -a ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ L.chart i '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q

variable (E) in
/-- **Child (static extension of regular charts; Bamler III, the Claim of line 5926 with
`Thm_limit_from_almost_cone`, lines 5742–5776; Paper II, Definition 9.11 and Theorem
9.12(a)).** In the situation of `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen`, let
`a ∈ (1, 2)`, `c` a regular chart of the limit with `-a` interior to its times, `c'` an atlas
chart of `c` and `v ∈ c'.target`. Then there are a regular chart `c₂` whose times contain
`[-2, -1]` in their interior, an atlas chart `c₂'` of `c₂`, and a smooth transition `τ` on an
open neighbourhood `V₀ ⊆ c'.target` of `v` into an open `V₂ ⊆ c₂'.target` with
`c(c'⁻¹ v', -a) = c₂(c₂'⁻¹ (τ v'), -a)` for `v' ∈ V₀`.

Why true. The limit is static: by `Thm_limit_from_almost_cone` (applicable through the almost
static and almost selfsimilar hypotheses, `Δ = 1`) `ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋` is invariant
under `∂_t` with time-independent metric. A small ball `B` of `ℛ_{-a}` around
`c(c'⁻¹ v, -a)` therefore flows along `∂_t` to `B × (-3, 0) ⊆ ℛ`, and the flow map is a regular
chart `c₂` with times `(-3, 0) ⊇ [-2, -1]`. Its time `-a` slice is `B`, so `τ` is the
transition of the two charts at time `-a`, smooth by Theorem 9.12(a) (the regular charts are
compatible). -/
def CodimTwoRegularChartStaticExtendStatementGen (n : ℕ) : Prop :=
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
      ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        ∀ h : -a ∈ c.times, -a ∈ interior c.times → ∀ v ∈ c'.target,
        ∃ (c₂ : R.flow.RegularChart)
          (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))),
          c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier ∧
          Icc (-2 : ℝ) (-1) ⊆ interior c₂.times ∧
          ∃ (V₀ : Set (EuclideanSpace ℝ (Fin c.dim))) (V₂ : Set (EuclideanSpace ℝ (Fin c₂.dim)))
            (τ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim)),
            IsOpen V₀ ∧ v ∈ V₀ ∧ V₀ ⊆ c'.target ∧ IsOpen V₂ ∧ V₂ ⊆ c₂'.target ∧
            ContDiffOn ℝ ∞ τ V₀ ∧ MapsTo τ V₀ V₂ ∧
            ∀ v' ∈ V₀, ∃ h₂ : -a ∈ c₂.times,
              c.toSpaceTime (c'.symm v', ⟨-a, h⟩) = c₂.toSpaceTime (c₂'.symm (τ v'), ⟨-a, h₂⟩)

/-! ## The assembly -/

/-- **The regular slice at one age as a slice of glued maps with regular-chart patches**, over
the existing data child, the gluing child of Theorem 9.31, the identification child and the
static extension child. -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_children {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat s hs a ha
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L₁, hNe, hcap, hdata⟩ :=
    hData hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ns, hns, ⟨D₀⟩⟩ := hG Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI hIn
    hcompat (fun i => s (ψ₁ i)) (hs.comp hψ₁)
  obtain ⟨ψ₂, hψ₂, D, ι, L, -, hchart, hread, hcapT, hlimT⟩ :=
    hId hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat
      (fun i => s (ψ₁ (ns i))) ((hs.comp hψ₁).comp hns) a ha N g (L₁.subseq hns) D₀
  have P : CodimTwoSliceGlueCompat L D :=
    { incl := ι
      chart_eq := hchart
      patch := fun x => by
        obtain ⟨c, c', hc', hint, W, V, θ, hW, hxW, hV, hVt, hθs, hθV, hθe⟩ := hread x
        obtain ⟨h0, -⟩ := hθe x hxW
        obtain ⟨c₂, c₂', hc₂', hI2, V₀, V₂, τ, hV₀, hv₀, -, hV₂, hV₂t, hτ, hτV, hτe⟩ :=
          hExt hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c c' hc' h0 hint (θ x)
            (hVt (hθV hxW))
        refine ⟨c₂, c₂', hc₂', hI2, W ∩ θ ⁻¹' V₀, V₂, τ ∘ θ,
          hθs.continuousOn.isOpen_inter_preimage hW hV₀, ⟨hxW, hv₀⟩, hV₂, hV₂t, ?_,
          fun x' hx' => hτV hx'.2, fun x' hx' => ?_⟩
        · exact (contMDiffOn_iff_contDiffOn.mpr hτ).comp (hθs.mono inter_subset_left)
            fun x' hx' => hx'.2
        · obtain ⟨_, he⟩ := hθe x' hx'.1
          obtain ⟨h₂, he₂⟩ := hτe (θ x') hx'.2
          exact ⟨h₂, he.trans he₂⟩ }
  refine ⟨fun i => ψ₁ (ns (ψ₂ i)), (hψ₁.comp hns).comp hψ₂, N, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, g, L, D, ⟨P⟩, hNe, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨K, hK, hev⟩ := hcap ρ hρ
    obtain ⟨K', hK', hev'⟩ := hcapT K hK
    refine ⟨K', hK', ?_⟩
    have hmono : StrictMono fun i => ns (ψ₂ i) := hns.comp hψ₂
    filter_upwards [hmono.tendsto_atTop.eventually hev, hev'] with i hi hi'
    exact hi.trans hi'
  · intro χ hχ yinf q hy hq
    have hχ' : StrictMono fun i => ns (ψ₂ (χ i)) := (hns.comp hψ₂).comp hχ
    have hq' := hlimT (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q hq
    refine hdata (fun i => ns (ψ₂ (χ i))) hχ' yinf q ⟨hy.1, fun j c hc => ?_⟩ hq'
    have hf : L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) := ⟨hy.1 j, hy.2 j⟩
    exact (hlimT (fun i => y i j ((X i).T + -a)) χ (yinf j) hf).2 c hc

/-- **Limit-compatible radial cone charts at one age** over the children of
`codimTwoRegularSliceConeDataAtAgeCompat_of_children` and the cone theorem. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children
    (codimTwoRegularSliceConeDataAtAgeCompat_of_children hData hG hId hExt) hB

end RicciFlow.Bamler.Structure
