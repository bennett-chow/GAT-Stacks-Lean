/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsTransferCapture
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreSubseq
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The unprimed coordinate and radial same-chart transfers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

Proved here, over the capture child `CodimTwoConeSameChartsPatchCaptureStatementGen`, the time
transport child `LimitRowSpacetimeSliceTransportStatement` and the slice-limit children
`CodimTwoConeSliceCoordLimitStatementGen` / `CodimTwoConeSliceRadialLimitStatementGen`, with
the proved gluing `limitRowSpacetimeGlueAlong`:

* `sameChartsTransfer_local`: on a capture patch `U`, along a further subsequence of every
  subsequence, the age-`a` reads through the arbitrary charts `G₀` converge to the age-`a₀`
  limit `ℓ` (transport at `-a₀` composed with the varying patch maps `θ_k → θ`, and
  uniqueness of limits at age `a₀`);
* `sameChartsTransfer_whole`: the whole sequence converges on `{s > 0}` (finitely many patches
  cover a compact, one common subsequence, the glue along every subsequence);
* the frozen targets `codimTwoConeSameChartsCoord_of_capture`,
  `codimTwoConeSameChartsRadial_of_capture` and the frozen transfer binders
  `codimTwoConeSameChartsCoordTransfer_of_capture`,
  `codimTwoConeSameChartsRadialTransfer_of_capture`.

OFF-ROUTE: a primed → unprimed link (`CodimTwoConeSameChartsPrime.lean` targets to the frozen
unprimed transfers). `LimitCompatible.chart_eq` needs `G₀.chart i b z = maps.map i (cone b z)`
with one cone map independent of `i`, and arbitrary `G₀` breaks it: charts that permute the link
with `i` still satisfy `coordinate_converges` and `radial_converges`. The unprimed transfers go
through the varying patches here instead.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Assembly

variable [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {φ s : ℕ → ℕ} {Link : Type}
  [Fintype Link] {a₀ : ℝ} {G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
  {w : ℝ} {M : ℕ}
  {hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)}

/-- **The transfer on one capture patch.** -/
theorem sameChartsTransfer_local (hφ : StrictMono φ) (hs : StrictMono s)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (Fn : ∀ m, ℝ → (X m).M → ℝ) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) (ha₀ : a₀ ∈ Ioo (1 : ℝ) 2)
    (b : Link) (ℓ : ConeHalfModel (codimTwoSplitDim n) → ℝ)
    (hsm : ∀ a' ∈ Ioo (1 : ℝ) 2, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Fn (σ k) ((X (σ k)).T - a')))
    (h₀ : MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a₀) (G₀.chart i b z)) ℓ)
    (hslice : ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        Icc (-2 : ℝ) (-1) ⊆ interior c.times →
      ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
      (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
        c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ L : EuclideanSpace ℝ (Fin c.dim) → ℝ,
        ContDiffOn ℝ ∞ L V ∧ ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          MapCInfConvergenceOnCompacts V
            (fun k v => Fn (φ (κ (μ k))) ((X (φ (κ (μ k)))).T + t)
              (lrstSliceRead (D.map (μ k)) c c' t h v)) L)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
      (s ∘ ν))
    {U : Set (ConeHalfModel (codimTwoSplitDim n))} (hU : IsOpen U) (hUs : U ⊆ {z | 0 < z.1})
    (hcap : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ μ : ℕ → ℕ, StrictMono μ ∧
      ∃ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧
        Icc (-2 : ℝ) (-1) ⊆ interior c.times ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V ∧ V ⊆ c'.target ∧
        (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
            limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
      ∃ (θ : ℕ → ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim))
        (θi : ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim)),
        ContDiffOn ℝ ∞ θi U ∧ MapsTo θi U V ∧ MapCInfConvergenceOnCompacts U θ θi ∧
        (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U) ∧
        ∀ᶠ k in atTop, ∀ z ∈ U, ∃ h : -a₀ ∈ c.times,
          G₀.chart (ν (σ (μ k))) b z = lrstSliceRead (D.map (σ (μ k))) c c' (-a₀) h (θ k z))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ μ : ℕ → ℕ, StrictMono μ ∧ MapCInfConvergenceOnCompacts U
      (fun k z => Fn (φ (s (ν (σ (μ k))))) ((X (φ (s (ν (σ (μ k)))))).T - a)
        (G₀.chart (ν (σ (μ k))) b z)) ℓ := by
  obtain ⟨μ₁, hμ₁, c, c', hc', hIcc, V, hV, hVt, horbit, θ, θi, hθi, hθV, hθ, hθk, hchart⟩ :=
    hcap σ hσ
  set D₁ := D.subseq (hσ.comp hμ₁) with hD₁
  obtain ⟨μ₂, hμ₂, L, hLs, hLc⟩ :=
    hslice _ ((hs.comp hν).comp (hσ.comp hμ₁)) D₁ c c' hc' hIcc V hV hVt horbit
  set D₂ := D₁.subseq hμ₂ with hD₂
  have hA : -a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hA₀ : -a₀ ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha₀.2], by linarith [ha₀.1]⟩
  have hAt : -a ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA))
  have hA₀t : -a₀ ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA₀))
  have hκ : StrictMono (φ ∘ ((s ∘ ν) ∘ (σ ∘ μ₁)) ∘ μ₂) :=
    hφ.comp (((hs.comp hν).comp (hσ.comp hμ₁)).comp hμ₂)
  have hsmA := hsm a ha _ hκ
  have hsmA₀ := hsm a₀ ha₀ _ hκ
  have hconvA : MapCInfConvergenceOnCompacts V
      (fun k v => Fn (φ (s (ν (σ (μ₁ (μ₂ k)))))) ((X (φ (s (ν (σ (μ₁ (μ₂ k))))))).T - a)
        (lrstSliceRead (D₂.map k) c c' (-a) hAt v)) L := by
    have h := hLc (-a) hA hAt
    simp only [← sub_eq_add_neg] at h
    exact h
  have hconvA₀ : MapCInfConvergenceOnCompacts V
      (fun k v => Fn (φ (s (ν (σ (μ₁ (μ₂ k)))))) ((X (φ (s (ν (σ (μ₁ (μ₂ k))))))).T - a₀)
        (lrstSliceRead (D₂.map k) c c' (-a₀) hA₀t v)) L := by
    have h := hLc (-a₀) hA₀ hA₀t
    simp only [← sub_eq_add_neg] at h
    exact h
  have huIcc : uIcc (-a₀) (-a) ⊆ Icc (-2 : ℝ) (-1) :=
    uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA)
  have hT := htrans (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat _
    (((hs.comp hν).comp (hσ.comp hμ₁)).comp hμ₂) D₂
    c c' hc' V hV hVt (-a₀) (-a) hA₀t hAt (huIcc.trans hIcc)
    (fun v hv t ht h => horbit v hv t (huIcc ht) h) _ hsmA L hLs hconvA
  have hsmooth : ∀ {a' : ℝ},
      (∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (Fn (φ (s (ν (σ (μ₁ (μ₂ k)))))) ((X (φ (s (ν (σ (μ₁ (μ₂ k))))))).T - a'))) →
      ∀ K' ⊆ V, IsCompact K' → ∃ N : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen N ∧
        K' ⊆ N ∧ ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun v => Fn (φ (s (ν (σ (μ₁ (μ₂ k))))))
          ((X (φ (s (ν (σ (μ₁ (μ₂ k))))))).T - a')
            (lrstSliceRead (D₂.map k) c c' (-a₀) hA₀t v)) N :=
    fun hev K' hK'V hK' =>
      D₂.eventually_contDiffOn_sliceRead c hc' hA₀t hK' (hK'V.trans hVt)
        (fun v hv => horbit v (hK'V hv) (-a₀) (Ioo_subset_Icc_self hA₀) hA₀t) hev
  have hθ₂ : MapCInfConvergenceOnCompacts U (fun k => θ (μ₂ k)) θi := hθ.comp_subseq hμ₂
  have hθk₂ : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ (μ₂ k)) U := hμ₂.tendsto_atTop.eventually hθk
  have hP := mapCInfConvergenceOnCompacts_precomp_varying hU hV hT (hsmooth hsmA) hLs hθ₂
    hθk₂ hθi hθV
  have hP₀ := mapCInfConvergenceOnCompacts_precomp_varying hU hV hconvA₀ (hsmooth hsmA₀) hLs
    hθ₂ hθk₂ hθi hθV
  have hchart₂ := hμ₂.tendsto_atTop.eventually hchart
  have heq : ∀ᶠ k in atTop, ∀ z ∈ U,
      G₀.chart (ν (σ (μ₁ (μ₂ k)))) b z =
        lrstSliceRead (D₂.map k) c c' (-a₀) hA₀t (θ (μ₂ k) z) := by
    filter_upwards [hchart₂] with k hk z hz
    obtain ⟨h, he⟩ := hk z hz
    rw [he]
    rfl
  have hG : MapCInfConvergenceOnCompacts U
      (fun k z => Fn (φ (s (ν (σ (μ₁ (μ₂ k)))))) ((X (φ (s (ν (σ (μ₁ (μ₂ k))))))).T - a₀)
        (lrstSliceRead (D₂.map k) c c' (-a₀) hA₀t (θ (μ₂ k) z))) ℓ := by
    refine (sameChartsPrime_mapCInf_mono
      (h₀.comp_subseq (((hν.comp hσ).comp hμ₁).comp hμ₂)) hUs).congr_eventually hU
      (heq.mono fun k hk z hz => ?_) (fun _ _ => rfl)
    dsimp only [Function.comp]
    rw [hk z hz]
    rfl
  have hLℓ : ∀ z ∈ U, L (θi z) = ℓ z := fun z hz =>
    sameChartsPrime_mapCInf_limit_unique hP₀ hG hz
  refine ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, hP.congr_eventually hU (heq.mono fun k hk z hz => ?_)
    (fun z hz => (hLℓ z hz).symm)⟩
  dsimp only [Function.comp]
  rw [hk z hz]

end Assembly

/-! ## The whole sequence and the frozen targets -/

/-- **The transfer along the whole sequence**, over the capture and time transport children and
a slice-limit input `hslice` for the row functions `Fn` on the window `Ioo (-3) 0`. -/
theorem sameChartsTransfer_whole [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E) (hE : Module.finrank ℝ E = n)
    {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {δ : ℕ → ℝ}
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) {s : ℕ → ℕ} (hs : StrictMono s) {Link : Type}
    [Fintype Link] {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (1 : ℝ) 2)
    (G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀) {a : ℝ}
    (ha : a ∈ Ioo (1 : ℝ) 2) (b : Link) (Fn : ∀ m, ℝ → (X m).M → ℝ)
    (ℓ : ConeHalfModel (codimTwoSplitDim n) → ℝ)
    (hsm : ∀ a' ∈ Ioo (1 : ℝ) 2, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Fn (σ k) ((X (σ k)).T - a')))
    (h₀ : MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a₀) (G₀.chart i b z)) ℓ)
    (hslice : ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < -3) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3))
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M (-3))
        (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3) o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3) o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3))),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M (-3) hI hIn hcompat
        κ,
      ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        Icc (-2 : ℝ) (-1) ⊆ interior c.times →
      ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
      (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
        c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C M (-3) hI hIn hcompat) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ L : EuclideanSpace ℝ (Fin c.dim) → ℝ,
        ContDiffOn ℝ ∞ L V ∧ ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          MapCInfConvergenceOnCompacts V
            (fun k v => Fn (φ (κ (μ k))) ((X (φ (κ (μ k)))).T + t)
              (lrstSliceRead (D.map (μ k)) c c' t h v)) L) :
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a) (G₀.chart i b z)) ℓ := by
  intro K hK hKU p
  refine mapCPConvergenceOn_iff_eventually.2 fun ε hε => ?_
  refine eventually_of_sameChartsGlue limitRowSpacetimeGlueAlong htol hRC hs _
    fun M hlt hS hI hIn hcompat ν hν D => ?_
  have hU := fun z : K => hcap hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    b (-3) (by norm_num) M hlt hS hI hIn hcompat ν hν D z.1 (hKU z.2)
  choose U hUo hzU hUs hUcap using hU
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  obtain ⟨μ, hμ, hall⟩ := exists_subseq_forall_of_finite (ι := t) (fun _ => True)
    (fun j κ => MapCInfConvergenceOnCompacts (U j.1)
      (fun k z => Fn (φ (s (ν (κ k)))) ((X (φ (s (ν (κ k))))).T - a)
        (G₀.chart (ν (κ k)) b z)) ℓ)
    (fun _ _ _ _ => trivial) (fun _ _ _ hμ h => h.comp_subseq hμ)
    (fun j κ hκ _ => sameChartsTransfer_local hRC.1 hs htrans Fn ha ha₀ b ℓ hsm h₀
      (hslice M hlt hS hI hIn hcompat) hν D (hUo j.1) (hUs j.1) (hUcap j.1) κ hκ)
    id strictMono_id trivial
  have hcover : K ⊆ ⋃ j : t, U j.1 := by
    intro z hz
    have h := ht hz
    simp only [mem_iUnion] at h
    obtain ⟨i, hi, hzi⟩ := h
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  have hcov := mapCInfConvergenceOnCompacts_of_open_cover K (fun j : t => U j.1)
    (fun j => hUo j.1) hcover _ ℓ hall
  exact ⟨μ, hμ, mapCPConvergenceOn_iff_eventually.1 (hcov K hK subset_rfl p) ε hε⟩

/-- **The frozen coordinate target** over the capture, time transport and coordinate slice-limit
children. -/
theorem codimTwoConeSameChartsCoord_of_capture {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : ∀ j, CodimTwoConeSliceCoordLimitStatementGen.{u} E n j) :
    CodimTwoConeSameChartsCoordStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b j
  exact sameChartsTransfer_whole hcap htrans hE htol hδ hsplit hst hss hRC hs ha₀ G₀ ha b
    (fun m t => y m j t) (fun z => z.2 j)
    (fun a' ha' σ hσ =>
      (eventually_coord_radial_contMDiff hσ htol hsplit ha').mono fun _ h => h.1 j)
    (G₀.coordinate_converges b j)
    (fun M hlt hS hI hIn hcompat κ hκ D c c' hc' hIcc V hV hVt horbit =>
      hslice j hE Y X y δ htol hδ hsplit hst hss φ R C hRC (-3) (by norm_num) M hlt hS hI hIn
        hcompat κ hκ D c c' hc' hIcc V hV hVt horbit)

/-- **The frozen radial target** over the capture, time transport and radial slice-limit
children. -/
theorem codimTwoConeSameChartsRadial_of_capture {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : CodimTwoConeSliceRadialLimitStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
  exact sameChartsTransfer_whole hcap htrans hE htol hδ hsplit hst hss hRC hs ha₀ G₀ ha b
    (fun m t => (X m).radial (y m) t) (fun z => z.1 ^ 2)
    (fun a' ha' σ hσ => (eventually_coord_radial_contMDiff hσ htol hsplit ha').mono fun _ h => h.2)
    (G₀.radial_converges b)
    (fun M hlt hS hI hIn hcompat κ hκ D c c' hc' hIcc V hV hVt horbit =>
      hslice hE Y X y δ htol hδ hsplit hst hss φ R C hRC (-3) (by norm_num) M hlt hS hI hIn
        hcompat κ hκ D c c' hc' hIcc V hV hVt horbit)

/-- **The frozen coordinate transfer binder** of `codimTwoConeSliceLimitGen_of_worldlineLarge`
over the capture, time transport and coordinate slice-limit children. -/
theorem codimTwoConeSameChartsCoordTransfer_of_capture {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : ∀ j, CodimTwoConeSliceCoordLimitStatementGen.{u} E n j) :
    CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsCoordTransfer_of_target
    (codimTwoConeSameChartsCoord_of_capture hcap htrans hslice)

/-- **The frozen radial transfer binder** of `codimTwoConeSliceLimitGen_of_worldlineLarge` over
the capture, time transport and radial slice-limit children. -/
theorem codimTwoConeSameChartsRadialTransfer_of_capture {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : CodimTwoConeSliceRadialLimitStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsRadialTransfer_of_target
    (codimTwoConeSameChartsRadial_of_capture hcap htrans hslice)

end RicciFlow.Bamler.Structure
