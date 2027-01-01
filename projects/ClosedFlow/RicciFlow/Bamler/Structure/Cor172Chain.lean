/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171Assembly
import RicciFlow.Bamler.Structure.Prop173FrontierChart
import RicciFlow.Bamler.Structure.WorkingAssumptionThree
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif
import RicciFlow.Bamler.Regularity.LowDimensionalRadius

/-! # The Cor 17.2 chain to `CanonicalSplittingRegularity n 4`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §17: `Prop_reg_codim_4`
(Proposition 17.1, line 5984), `Cor_working_ass_holds` (Corollary 17.2, line 5996),
`Prop_eps_reg_codim_4_weaker` (Proposition 17.3, line 6003) and the reduction proof
(lines 6011–6044); `Aspt_working_ass` (line 4581).

**General-`n` statements (canonical frame, model `ℝⁿ`, manifolds in `Type u`).**

* `Prop171StatementGen n`: Proposition 17.1 in dimension `n`, for every tolerance below a
  threshold, with the two alternatives of the source: strong `(n - 1, ε, r)`-splitting, or
  `(ε, r)`-staticity (`IsAlmostStatic`, as printed, the predicate used by
  `CanonicalSplittingRegularity`) and strong `(n - 3, ε, r)`-splitting.
* `Cor172StatementGen n`: Corollary 17.2, which is `CanonicalSplittingRegularity n 4`.
* `CanonicalStaticThreeSplitRegularity n`: the second alternative of Prop 17.1 alone.

**Proved glue.** `cor172Gen_of_prop171Gen` (integer arithmetic `n + 3 - 4 = n - 1`,
`n + 1 - 4 = n - 3`); `prop171Gen_iff` (Prop 17.1 is exactly Prop 16.1 together with the
static alternative, the first sentence of the reduction proof); `prop171Gen_of_le_one`
(dimension at most one: `r_Rm = ⊤`); the n = 4 chain
Prop 17.3 frontier → `Δ = 3` working assumption → Prop 17.1 on closed unit sources.

**Open children** (named, stated below with sources):

* `Prop171CanonicalTransportStatement n`: closed-unit-source Prop 17.1 (`Prop171Statement`,
  scale-normalized staticity) to the canonical frame (literal staticity);
* `ConeChartsOfWorkingAssumptionThreeStatement`: the `Δ = 3 ⇒` cone-chart step of the
  reduction proof in dimension four (`Thm_limit_from_almost_cone` at `Δ = 3`);
* `Prop171OtherDimensionsStatement`: Prop 17.1 in dimensions `n ≥ 2`, `n ≠ 4`, for which
  the repository has no frontier yet;
* the existing Prop 16.1 and Prop 17.3 frontier inputs at `ℝ⁴`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## General-`n` statements -/

/-- **Bamler III, `Prop_reg_codim_4` (Proposition 17.1), dimension `n`, canonical frame.**
For every entropy bound `Y` there is a threshold `ε₀ ∈ (0, 1)` such that for every
`ε ∈ (0, ε₀]`: a point of a compact Ricci flow (full domain, full kernel) with
`𝒩(r²) ≥ -Y` and `[T - ε⁻¹ r², T]` in the domain that is strongly `(n - 1, ε, r)`-split,
or `(ε, r)`-static and strongly `(n - 3, ε, r)`-split, has `r_Rm ≥ ε r`. -/
def Prop171StatementGen (n : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε₀ : ℝ, ε₀ ∈ Ioo (0 : ℝ) 1 ∧ ∀ ε ∈ Ioc 0 ε₀,
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((n : ℤ) - 1) ∨
          (IsAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((n : ℤ) - 3))) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- **Bamler III, `Cor_working_ass_holds` (Corollary 17.2), dimension `n`**: the working
assumption `Aspt_working_ass` at `Δ = 4`, in the canonical frame. -/
def Cor172StatementGen (n : ℕ) : Prop :=
  CanonicalSplittingRegularity.{u} n 4

/-- The static alternative of Proposition 17.1 alone, dimension `n`, canonical frame, one
tolerance per entropy bound (the shape of `CanonicalCodimTwoRegularity`). -/
def CanonicalStaticThreeSplitRegularity (n : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        IsAlmostStatic S K T ε r p →
        IsStronglySplit S.base.metric K T ε r p ((n : ℤ) - 3) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-! ## Corollary 17.2 from Proposition 17.1 -/

/-- **Corollary 17.2 from Proposition 17.1** in every dimension: take `ε = ε₀`; the split
dimensions `n + 3 - 4` and `n + 1 - 4` are `n - 1` and `n - 3`. -/
theorem cor172Gen_of_prop171Gen {n : ℕ} (h : Prop171StatementGen.{u} n) :
    Cor172StatementGen.{u} n := by
  intro Y
  obtain ⟨ε₀, hε₀, hh⟩ := h Y
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  refine hh ε₀ ⟨hε₀.1, le_rfl⟩ M D S hi hreg hflow K hK p T r hr hwin hN ?_
  rcases halt with hs | ⟨hst, hs⟩
  · exact Or.inl (hs.mono_dimension (by push_cast; omega))
  · exact Or.inr ⟨hst, hs.mono_dimension (by push_cast; omega)⟩

/-- **The box instance from Proposition 17.1 in every positive dimension.** This is
exactly `CanonicalSplittingRegularityFourStatement`, the hypothesis `hcsr` of the Box 2.16,
2.16', 2.18 and 2.18e closures. -/
theorem canonicalSplittingRegularityFour_of_prop171Gen
    (h : ∀ (n : ℕ) [NeZero n], Prop171StatementGen.{0} n) :
    CanonicalSplittingRegularityFourStatement :=
  fun n _ => cor172Gen_of_prop171Gen (h n)

/-! ## Proposition 17.1 as Proposition 16.1 plus the static alternative -/

/-- Shrinking the tolerance enlarges the window `[T - ε⁻¹ r², T]`. -/
private theorem splittingStart_anti {T ε σ r : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    splittingStart T ε r ≤ splittingStart T σ r :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε hεσ) (sq_nonneg r)) T

/-- **The reduction proof, first sentence** (line 6012): the strongly `(n - 1)`-split
alternative is `Prop_eps_reg_codim_2`; together with the static alternative this is
Proposition 17.1, with the common threshold the smaller of the two tolerances. -/
theorem prop171Gen_of_codimTwo_of_static {n : ℕ}
    (h2 : CanonicalCodimTwoRegularity.{u} n) (h3 : CanonicalStaticThreeSplitRegularity.{u} n) :
    Prop171StatementGen.{u} n := by
  intro Y
  obtain ⟨σ, hσ, hh2⟩ := h2 Y
  obtain ⟨τ, hτ, hh3⟩ := h3 Y
  refine ⟨min σ τ, ⟨lt_min hσ.1 hτ.1, (min_le_left _ _).trans_lt hσ.2⟩, ?_⟩
  intro ε hε M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  have hεσ : ε ≤ σ := hε.2.trans (min_le_left _ _)
  have hετ : ε ≤ τ := hε.2.trans (min_le_right _ _)
  rcases halt with hs | ⟨hst, hs⟩
  · have hb := hh2 M D S hi hreg hflow K hK p T r hr
      ((Icc_subset_Icc (splittingStart_anti hε.1 hεσ) le_rfl).trans hwin) hN (hs.mono hε.1 hεσ)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεσ hr.le)).trans hb
  · have hb := hh3 M D S hi hreg hflow K hK p T r hr
      ((Icc_subset_Icc (splittingStart_anti hε.1 hετ) le_rfl).trans hwin) hN
      (hst.mono hετ hτ.2) (hs.mono hε.1 hετ)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hετ hr.le)).trans hb

/-- Proposition 17.1 gives Proposition 16.1 (its first alternative). -/
theorem codimTwo_of_prop171Gen {n : ℕ} (h : Prop171StatementGen.{u} n) :
    CanonicalCodimTwoRegularity.{u} n := by
  intro Y
  obtain ⟨ε₀, hε₀, hh⟩ := h Y
  exact ⟨ε₀, hε₀, fun M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN hs =>
    hh ε₀ ⟨hε₀.1, le_rfl⟩ M D S hi hreg hflow K hK p T r hr hwin hN (Or.inl hs)⟩

/-- Proposition 17.1 gives its static alternative. -/
theorem static_of_prop171Gen {n : ℕ} (h : Prop171StatementGen.{u} n) :
    CanonicalStaticThreeSplitRegularity.{u} n := by
  intro Y
  obtain ⟨ε₀, hε₀, hh⟩ := h Y
  exact ⟨ε₀, hε₀, fun M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN hst hs =>
    hh ε₀ ⟨hε₀.1, le_rfl⟩ M D S hi hreg hflow K hK p T r hr hwin hN (Or.inr ⟨hst, hs⟩)⟩

/-- **Faithfulness check.** Proposition 17.1 is exactly Proposition 16.1 together with the
static alternative. -/
theorem prop171Gen_iff (n : ℕ) :
    Prop171StatementGen.{u} n ↔
      CanonicalCodimTwoRegularity.{u} n ∧ CanonicalStaticThreeSplitRegularity.{u} n :=
  ⟨fun h => ⟨codimTwo_of_prop171Gen h, static_of_prop171Gen h⟩,
    fun h => prop171Gen_of_codimTwo_of_static h.1 h.2⟩

/-- **Proposition 17.1 in dimension at most one, unconditionally**: `r_Rm = ⊤`. -/
theorem prop171Gen_of_le_one {n : ℕ} (hn : n ≤ 1) : Prop171StatementGen.{u} n := by
  intro _
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro ε _ M _ _ _ _ _ D S _ _ _ K _ p T r _ _ _ _
  rw [curvatureRadius_eq_top_of_finrank_le_one S (by rw [finrank_euclideanSpace_fin]; exact hn)]
  exact le_top

/-- **Proposition 17.1 at every `n` over the current Prop 16.1 frontier** and the static
alternative. -/
theorem prop171Gen_frontier {n : ℕ}
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} n)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} n)
    (hStatic : CanonicalStaticThreeSplitRegularity.{u} n) :
    Prop171StatementGen.{u} n :=
  prop171Gen_of_codimTwo_of_static
    (canonicalCodimTwoRegularity_frontier_viaGen hFlat hConeLim hDeg) hStatic

/-! ## Open children -/

/-- **Child (frame and staticity transport).** Proposition 17.1 on closed unit sources
over `ℝⁿ` (`Prop171Statement`, scale-normalized staticity, supplied kernel slab) gives it
in the canonical frame (`Prop171StatementGen`, literal staticity, full kernel).

*Why true.* A canonical datum is a closed unit source: the kernel slab is the window
`[T - ε⁻¹ r², T]` (`IsEvolvingHeatKernelOn` restricts to it), the flow is a solution
(`IsRicciFlowOn.isSolutionOn`), and `M` is connected since the kernel slab is
(`preconnectedSpace`) and `p ∈ M`. Literal `(ε, r)`-staticity gives scale-normalized
`(C(n) ε, r)`-staticity: along the conjugate heat kernel
`d/dt ∫ R dν_t = 2 ∫ |Ric|² dν_t ≥ 0`, so on the band `∫ R dν` varies by at most
`2 ε r⁻²` (Ricci energy), and at some band time `|∫ R dν| ≤ √n (∫ |Ric|² dν)^{1/2}`
is `O(ε r⁻²)`. Apply `Prop171Statement` at tolerance `C(n) ε` (splitting and the window
are monotone in the tolerance) and shrink the threshold by `C(n)`. -/
def Prop171CanonicalTransportStatement (n : ℕ) : Prop :=
  Prop171Statement.{u} (EuclideanSpace ℝ (Fin n)) → Prop171StatementGen.{u} n

/-- **Child (the `Δ = 3` bootstrap of the reduction proof, dimension four).** The working
assumption at `Δ = 3` (`Aspt_working_ass`) on closed unit sources over `ℝ⁴` produces the
oriented unit-link cone charts of a sequence of oriented, almost selfsimilar, static,
one-split counterexamples with tolerance and curvature radius tending to zero.

*Source and why true.* `RF-30-arxiv-2.tex` lines 6029–6043: "By `Prop_eps_reg_codim_2`
and since we assumed `Prop_eps_reg_codim_4_weaker`, we may apply
`Thm_SS_dimension_bound_limit` and `Thm_limit_from_almost_cone` for `Δ = 3`"; the
regular part of the `𝔽`-limit is the constant flow on `C(N) × ℝ` with `C(N)` a flat
three-dimensional cone over an oriented link `(N², g^N)` with `sec ≡ 1`, and the rows
converge smoothly on it (Section 9), which is the content of `OrientedUnitLinkConeCharts`.
(It is moreover true outright, since by Proposition 17.1 no such sequence exists.) -/
def ConeChartsOfWorkingAssumptionThreeStatement : Prop :=
  WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin 4)) 3 →
    UnitOneSplitStaticOrientedConeChartsProduction.{u} (EuclideanSpace ℝ (Fin 4))

/-- **Child (Proposition 17.1 in the other dimensions).** For `n ≥ 2`, `n ≠ 4`.

*Source and why true.* `Prop_reg_codim_4` (line 5984) is stated and proved for every
`n`; the proof (lines 6011–6044) is dimension independent: alternative (i) is
`Prop_eps_reg_codim_2`, and in alternative (ii) the cone factor `M'_∞` is three
dimensional and Ricci flat, hence flat, with an oriented link of `sec ≡ 1` and volume
`< vol S²`, a contradiction. For `n ≤ 3` the static alternative has no splitting
coordinate (`n - 3 ≤ 0`; `isStronglySplit_of_nonpos`). The repository's frontier for this
proof is only built at `n = 4`. -/
def Prop171OtherDimensionsStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 4 → Prop171StatementGen.{u} n

/-! ## The four-dimensional chain -/

/-- **Proposition 17.1 in dimension four, canonical frame, from the closed-unit chain.**
Prop 17.3 (frontier) → working assumption at `Δ = 3` (proved,
`workingAssumptionThree_of_prop173`) → cone charts (child) → Prop 17.1 on closed unit
sources (proved, `prop171_of_oriented_cone_charts_production`) → canonical frame
(child). -/
theorem prop171Gen_four_frontier
    (hTransport : Prop171CanonicalTransportStatement.{u} 4)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{u})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{u} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{u} 4 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hCodim2 := epsRegCodimTwoDomain_frontierGen hdim hFlatG hConeLimG hDegG
  have h173 := prop173_frontier_codimTwoGen_chart hdim hFlatG hConeLimG hDegG hLim hCharts
  have hW3 := workingAssumptionThree_of_prop173 hdim h173 hCodim2
  exact hTransport (prop171_of_oriented_cone_charts_production hdim hCodim2 (hBoot hW3))

/-- **Corollary 17.2 in dimension four, canonical frame** (`CanonicalSplittingRegularity 4 4`),
over the same inputs. -/
theorem canonicalSplittingRegularity_four_four_frontier
    (hTransport : Prop171CanonicalTransportStatement.{u} 4)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{u})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{u} (EuclideanSpace ℝ (Fin 4))) :
    CanonicalSplittingRegularity.{u} 4 4 :=
  cor172Gen_of_prop171Gen
    (prop171Gen_four_frontier hTransport hBoot hFlatG hConeLimG hDegG hLim hCharts)

/-- **The `n = 4` specialization agrees with `Prop171Statement`** in the direction the boxes
need: the closed-unit Proposition 17.1 at `ℝ⁴` gives the canonical one through the transport
child, and every `E` with `finrank E = 4` has the closed-unit statement over the same Prop 17.3
frontier (`prop171_of_oriented_cone_charts_production`). -/
theorem prop171Gen_four_of_prop171Statement
    (hTransport : Prop171CanonicalTransportStatement.{u} 4)
    (h : Prop171Statement.{u} (EuclideanSpace ℝ (Fin 4))) : Prop171StatementGen.{u} 4 :=
  hTransport h

/-! ## Headline: the box hypothesis from the deepest open inputs -/

/-- **Headline from frontier: `CanonicalSplittingRegularityFourStatement`**, i.e.
`∀ n [NeZero n], CanonicalSplittingRegularity.{0} n 4`, the hypothesis `hcsr` of the
Box 2.16, 2.16', 2.18 and 2.18e closures. Dimension one is proved (`r_Rm = ⊤`); dimension
four is the chain `prop171Gen_four_frontier`; the remaining dimensions are the child
`Prop171OtherDimensionsStatement`. The deepest open inputs are:

* `hTransport` (closed-unit → canonical frame, literal → scale-normalized staticity);
* `hBoot` (the `Δ = 3` cone-chart step of the reduction proof);
* `hFlatG`, `hConeLimG`, `hDegG` (the three geometric children of Prop 16.1 at `ℝ⁴`);
* `hLim`, `hCharts` (centred entropy limit and two-split cone-link charts of Prop 17.3);
* `hOther` (Prop 17.1 in dimensions `n ≥ 2`, `n ≠ 4`). -/
theorem canonicalSplittingRegularityFour_frontier
    (hTransport : Prop171CanonicalTransportStatement.{0} 4)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    CanonicalSplittingRegularityFourStatement := by
  refine canonicalSplittingRegularityFour_of_prop171Gen fun n _ => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact prop171Gen_of_le_one (by omega)
  · by_cases h4 : n = 4
    · subst h4
      exact prop171Gen_four_frontier hTransport hBoot hFlatG hConeLimG hDegG hLim hCharts
    · exact hOther n hn h4

end RicciFlow.Bamler.Structure
