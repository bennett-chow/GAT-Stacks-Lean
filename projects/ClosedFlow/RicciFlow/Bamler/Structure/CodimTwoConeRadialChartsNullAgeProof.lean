/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAge

/-! # Radial cone charts at a null age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776, `k = n - 1`, `Δ = 1`) applied on the one slice `t = -a` with
`ν^∞_t(𝒮_t) = 0` chosen at lines 5944–5949.

Proof of the frozen child `CodimTwoConeRadialChartsNullAgeStatementGen E n` over the Claim
`CodimTwoTdrrmQBoundStatementGen E n` (the only open binder). The argument is that of
`codimTwoRegularSliceTdrrmGoodAge_of_along`, `codimTwoRegularSliceConeDataGoodAge_of_tdrrm`
and `codimTwoConeRadialChartsGoodAgeGen_of_children` at the given age `a`, with the
nonemptiness `ℛ_{-a} ≠ ∅` from `codimTwoBadRowSliceNonempty_of_singularNull` and the slice
convergence from the proved `codimTwoBadRowSliceConvergenceAlong`.

* `codimTwoConeRadialChartsNullAge_of_claim`: over the Claim;
* `codimTwoConeRadialChartsNullAge_of_large`: over `CodimTwoTdrrmRowSplitLargeStatementGen`,
  feeding the existing Claim chain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The Claim target at a given age `a` with `ℛ_{-a} ≠ ∅`** (the proof of
`codimTwoRegularSliceTdrrmGoodAge_of_along` at the age `a`; the nonemptiness is an input). -/
theorem codimTwoRegularSliceTdrrmNullAge_of_claim [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (hN : Nonempty (MetricFlow.SliceManifold R.flow (-a) n)) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
        (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g),
        Nonempty N ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
          {x | ENNReal.ofReal ρ ≤
              curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
            (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
            L.chart i '' K) ∧
        ∀ χ : ℕ → ℕ, StrictMono χ →
        ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
          L.CoordinateLimit y χ yinf →
          L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
          (∃ c : ℝ, 0 < c ∧ ∀ z, 0 < q z →
            IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n) g z w <
              ENNReal.ofReal (c * Real.sqrt (q z))})) ∧
          (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
            ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤ := by
  have hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n :=
    codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
      codimTwoBadRowRegularScaleLimitCompact
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨ψ, hψ, L, f, hf, hv, hfwd, hback⟩ :=
    codimTwoBadRowSliceConvergenceAlong hdim Y X htol φ R C hRC a ha s hs
  have hsψ : StrictMono (s ∘ ψ) := hs.comp hψ
  have hQ := codimTwoTdrrmQBound_of_workingAssumption hClaim workingAssumptionOne
  refine ⟨ψ, hψ, MetricFlow.SliceManifold R.flow (-a) n, inferInstance,
    inferInstance, inferInstance, inferInstance, hσ,
    MetricFlow.SliceManifold.metric R.flow (-a) n, L, hN, fun ρ hρ => ?_,
    fun χ hχ yinf q hy hq => ⟨?_, ?_⟩⟩
  · -- capture
    obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ hρ
    exact exists_compact_eventually_subset_image (M := fun i => (X (φ (s (ψ i)))).M)
      (fun i => {x | ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
        (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹}) L.chart
      (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C
        (s ∘ ψ ∘ κ) (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀
      (fun κ hκ x hx => hK₀c (s ∘ ψ ∘ κ) (hsψ.comp hκ) x hx)
      (fun κ hκ x z h => by
        obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
        exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  · -- the Claim
    exact hQ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha (s ∘ ψ) hsψ L
      (hfwd id strictMono_id) χ hχ yinf q hy hq
  · -- finite volume
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha.1).ne'
    have hlimW : ∀ z, Tendsto (fun i => (X (φ (s (ψ (χ i))))).unitEntropy) atTop
        (𝓝 (f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a))) := by
      intro z
      have h1 : Tendsto (fun i => (X (φ (s (ψ (χ i))))).potential
          ((X (φ (s (ψ (χ i))))).T - a) (L.chart (χ i) z)) atTop (𝓝 (f z)) :=
        (hf.tendsto_apply z).comp hχ.tendsto_atTop
      have h2 := hq.tendsto_apply z
      have h3 : ∀ j, Tendsto (fun i => y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z)) atTop (𝓝 (yinf j z)) := fun j =>
        (show L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) from
          ⟨hy.1 j, hy.2 j⟩).tendsto_apply z
      have h5 : Tendsto (fun i => ∑ j, y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z) ^ 2) atTop (𝓝 (∑ j, yinf j z ^ 2)) :=
        tendsto_finsetSum _ fun j _ => (h3 j).pow 2
      have h4 := h1.sub ((h2.add h5).div_const (4 * a))
      have key : ∀ p r S W : ℝ, r = 4 * a * (p - W) - S → p - (r + S) / (4 * a) = W := by
        intro p r S W h
        rw [h]
        field_simp
        ring
      exact h4.congr fun i => key _ _ _ _ (CodimTwoBadRowGen.toLimitRow_radial_neg _ _ a _)
    obtain ⟨z₀⟩ := hN
    set w := f z₀ - (q z₀ + ∑ j, yinf j z₀ ^ 2) / (4 * a)
    have hw : ∀ z, f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a) = w := fun z =>
      tendsto_nhds_unique (hlimW z) (hlimW z₀)
    have hP : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by have := ha.1; positivity) _
    have hpt : ∀ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)))) =
        ENNReal.ofReal (Real.exp w * (4 * Real.pi * a) ^ ((n : ℝ) / 2)) *
          badRowSliceDensity n a f z := by
      intro z
      rw [badRowSliceDensity, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have harg : -((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)) = w + -f z := by
        rw [← hw z]
        field_simp
        ring
      rw [harg, Real.exp_add]
      field_simp [hP.ne']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv

/-- **Radial cone charts at a null age over the Claim** (`Thm_limit_from_almost_cone` on the
slice `t = -a` with `ν^∞_t(𝒮_t) = 0`, lines 5742–5776, 5944–5949): the proofs of
`codimTwoRegularSliceConeDataGoodAge_of_tdrrm` and
`codimTwoConeRadialChartsGoodAgeGen_of_children` at the given age, with the cone theorem
`splitRadialConeStructure`. -/
theorem codimTwoConeRadialChartsNullAge_of_claim {n : ℕ}
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoConeRadialChartsNullAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha hnull s hs
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  have hN := codimTwoBadRowSliceNonempty_of_singularNull hE Y X htol φ R C hRC ha hnull
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, hNe, hcap, hdata⟩ :=
    codimTwoRegularSliceTdrrmNullAge_of_claim hClaim hE Y X y δ htol hδ hsplit hst hss φ R C
      hRC ha hN s hs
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
  obtain ⟨hball, hvol⟩ := hdata (ψ₂ ∘ ψ₃) hχ yinf q hyχ hq
  have hcomplete := gradientFlowCompleteOfBallBound n N g yinf q hyinf.1 hq.1 hgram hhess
    henergy hqhess hball
  have hc : 0 < (4 * a)⁻¹ := by have := ha.1; positivity
  obtain ⟨Link, hfin, hne, Θ, hΘs, hΘi, hΘg, hΘq, hΘy, hΘsurj⟩ :=
    splitRadialConeStructure n h2 N g yinf q hyinf.1 hq.1 hgram hhess henergy hqhess hcomplete
      _ hc hvol hNe
  let _ : Fintype Link := Fintype.ofFinite Link
  let G : CodimTwoSliceConeLimitGen X y (fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i))))) Link a := {
    Carrier := N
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
  have hψ : StrictMono fun i => ψ₁ (ψ₂ (ψ₃ i)) := hψ₁.comp hχ
  exact ⟨fun i => ψ₁ (ψ₂ (ψ₃ i)), hψ, Link, inferInstance, hne,
    ⟨G.toAgeCharts ((hRC.1.comp hs).comp hψ) htol hsplit ha⟩⟩

/-- **Radial cone charts at a null age over `RowSplitLarge`**: the Claim is the existing chain
`codimTwoTdrrmQBoundGen_of_children` (as at the end of `CodimTwoConeDataGoodAge.lean`). -/
theorem codimTwoConeRadialChartsNullAge_of_large {n : ℕ}
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoConeRadialChartsNullAgeStatementGen.{u} E n :=
  codimTwoConeRadialChartsNullAge_of_claim
    (codimTwoTdrrmQBoundGen_of_children
      (codimTwoTdrrmRowRadius_of_children codimTwoTdrrmRowEntropyFloor_ofRatio
        codimTwoTdrrmRowStatic_ofRatio (codimTwoTdrrmRowSplit_of_large hlarge))
      (codimTwoTdrrmBallCompact_of_children
        (codimTwoBadRowRegularScaleCompactness_of_children
          codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
        codimTwoBadRowSliceLimitUnique))

end RicciFlow.Bamler.Structure
