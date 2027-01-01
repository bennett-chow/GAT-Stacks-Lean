/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrimeChildren
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The primed coordinate and radial same-chart children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorem 9.31.

Proved here over the children of `CodimTwoConeSameChartsPrimeChildren.lean`:

* `codimTwoConeSameChartsCoordPrime_of_children`: `CodimTwoConeSameChartsCoordStatementGen'`
  from the time transport child and the coordinate slice-limit child;
* `codimTwoConeSameChartsRadialPrime_of_children`: `CodimTwoConeSameChartsRadialStatementGen'`
  from the time transport child and the radial slice-limit child.

The assembly (`LimitCompatible.transfer_fun`): on a patch of the cone map the charts are
`Ψ_k(-a₀, ·) ∘ θ`; along a further subsequence of any subsequence the slice child gives one
limit `L` of the reads at `-a` and `-a₀`; the transport child moves the read at `-a` to the
points `Ψ_k(-a₀, ·)`; the age-`a₀` field of `G₀` identifies `L ∘ θ` with the model limit; the
patches cover `{s > 0}` and the subsequence principle gives the whole sequence.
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

/-! ## Analytic helpers -/

section Helpers

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- `C^∞` convergence on compacta restricts to subsets. -/
theorem sameChartsPrime_mapCInf_mono {U U' : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (h : MapCInfConvergenceOnCompacts U f g) (hU : U' ⊆ U) :
    MapCInfConvergenceOnCompacts U' f g :=
  fun K hK hKU p => h K hK (hKU.trans hU) p

omit [FiniteDimensional ℝ V] in
/-- Limits of `C^∞` convergence on compacta are unique at the points of the set. -/
theorem sameChartsPrime_mapCInf_limit_unique {U : Set V} {f : ℕ → V → ℝ} {g₁ g₂ : V → ℝ}
    (h₁ : MapCInfConvergenceOnCompacts U f g₁) (h₂ : MapCInfConvergenceOnCompacts U f g₂)
    {x : V} (hx : x ∈ U) : g₁ x = g₂ x := by
  have hxU : ({x} : Set V) ⊆ U := singleton_subset_iff.2 hx
  have t₁ := (tendstoUniformlyOn_of_cPConvergence (h₁ {x} isCompact_singleton hxU 0)).tendsto_at
    (mem_singleton x)
  have t₂ := (tendstoUniformlyOn_of_cPConvergence (h₂ {x} isCompact_singleton hxU 0)).tendsto_at
    (mem_singleton x)
  exact tendsto_nhds_unique t₁ t₂

/-- **Precomposition with a fixed smooth map, with smoothness only near compacta.** If
`f_k → g` in `C^∞` on compacta of an open `O`, every compact subset of `O` has an open
neighbourhood on which the `f_k` are eventually smooth, `g` is smooth on `O`, and `σ` is smooth
on an open `U` with `σ(U) ⊆ O`, then `f_k ∘ σ → g ∘ σ` in `C^∞` on compacta of `U`. -/
theorem mapCInfConvergenceOnCompacts_precomp_local {U : Set V} {O : Set W} (hU : IsOpen U)
    (hO : IsOpen O) {f : ℕ → W → ℝ} {g : W → ℝ} {σ : V → W}
    (hconv : MapCInfConvergenceOnCompacts O f g)
    (hf : ∀ K ⊆ O, IsCompact K → ∃ N : Set W, IsOpen N ∧ K ⊆ N ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) N)
    (hg : ContDiffOn ℝ ∞ g O) (hσ : ContDiffOn ℝ ∞ σ U) (hmap : MapsTo σ U O) :
    MapCInfConvergenceOnCompacts U (fun k x => f k (σ x)) (fun x => g (σ x)) := by
  intro K hK hKU p
  obtain ⟨U₁, hU₁, hKU₁, hcl, hclc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have hσK : IsCompact (σ '' closure U₁) :=
    hclc.image_of_continuousOn (hσ.continuousOn.mono hcl)
  have hσO : σ '' closure U₁ ⊆ O := (hmap.mono_left hcl).image_subset
  obtain ⟨N, hN, hKN, hev⟩ := hf _ hσO hσK
  have hmap₁ : MapsTo σ U₁ (N ∩ O) := fun x hx =>
    ⟨hKN ⟨x, subset_closure hx, rfl⟩, hσO ⟨x, subset_closure hx, rfl⟩⟩
  have h := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hU₁ (hN.inter hO) f g σ
    (sameChartsPrime_mapCInf_mono hconv inter_subset_right)
    (hev.mono fun _ h => h.mono inter_subset_left)
    (hg.mono inter_subset_right) (hσ.mono (subset_closure.trans hcl)) hmap₁
  exact h K hK hKU₁ p

end Helpers

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Smoothness of the slice reads -/

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {w : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}

/-- **Eventual smoothness of slice reads near compacta.** For a compact `K ⊆ c'.target` whose
chart points at time `t` lie in `ℛ*`, there is an open `W ⊇ K` on which the reads
`v ↦ F_k(Ψ_k(t, v))` of eventually smooth row functions are eventually smooth. -/
theorem eventually_contDiffOn_sliceRead
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) {t : ℝ} (ht : t ∈ c.times)
    {K : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K) (hKt : K ⊆ c'.target)
    (hKs : ∀ v ∈ K, c.toSpaceTime (c'.symm v, ⟨t, ht⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat)
    {F : ∀ k, (Z (φ (κ k))).M → ℝ} (hF : ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F k)) :
    ∃ N : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen N ∧ K ⊆ N ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun v => F k (lrstSliceRead (D.map k) c c' t ht v)) N := by
  set ι : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun v => c.toSpaceTime (c'.symm v, ⟨t, ht⟩) with hι
  have hιc : ContinuousOn ι c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hιK : IsCompact (ι '' K) := hK.image_of_continuousOn (hιc.mono hKt)
  have hιs : ι '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨v, hv, rfl⟩
    exact hKs v hv
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (D.exhausts _ hιK hιs)
  refine ⟨c'.target ∩ ι ⁻¹' D.domain k₀,
    hιc.isOpen_inter_preimage c'.open_target (D.domain_open k₀),
    fun v hv => ⟨hKt hv, hk₀ k₀ le_rfl ⟨v, hv, rfl⟩⟩, ?_⟩
  filter_upwards [hF, eventually_ge_atTop k₀] with k hFk hk
  intro v hv
  have hvk : ι v ∈ D.domain k := D.domain_mono hk hv.2
  have hopen : IsOpen {y : c.Carrier | c.toSpaceTime (y, ⟨t, ht⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage
      (c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const))
  have h1 : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun y => D.map k (c.toSpaceTime (y, ⟨t, ht⟩))) (c'.symm v) :=
    (D.slice_smooth c k t ht (c'.symm v) hvk).contMDiffAt (hopen.mem_nhds hvk)
  have h2 : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm v :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hv.1
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hFk (D.map k (ι v))).comp v (h1.comp v h2))).contDiffWithinAt

end LimitRowSpacetimeMapsAlong'

/-! ## The assembly on the patches of the cone map -/

namespace CodimTwoConeRadialAgeChartsGen.LimitCompatible

variable [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {φ s : ℕ → ℕ} {Link : Type}
  [Fintype Link] {a₀ : ℝ} {G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}

/-- **Transfer of one row function from age `a₀` to age `a` through limit-compatible charts.**
Let `Fn m t` be row functions, eventually smooth at the times `T - a'` (`a' ∈ (1, 2)`), whose
age-`a₀` reads through the charts converge to `ℓ`, and such that along a further subsequence of
any subsequence carrying glued maps their reads through the glued maps converge on orbit
regions, at every `t ∈ (-2, -1)`, to one limit. With the time transport child, their age-`a`
reads through the same charts converge to `ℓ`. -/
theorem transfer_fun (hL : G₀.LimitCompatible R C) (hφ : StrictMono φ) (hs : StrictMono s)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (Fn : ∀ m, ℝ → (X m).M → ℝ) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) (ha₀ : a₀ ∈ Ioo (1 : ℝ) 2)
    (b : Link) (ℓ : ConeHalfModel (codimTwoSplitDim n) → ℝ)
    (hsm : ∀ a' ∈ Ioo (1 : ℝ) 2, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Fn (σ k) ((X (σ k)).T - a')))
    (h₀ : MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a₀) (G₀.chart i b z)) ℓ)
    (hslice : ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C hL.M hL.w hL.hI
        hL.hIn hL.hcompat κ,
      ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        Icc (-2 : ℝ) (-1) ⊆ interior c.times →
      ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
      (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
        c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C hL.M hL.w hL.hI hL.hIn hL.hcompat) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ L : EuclideanSpace ℝ (Fin c.dim) → ℝ,
        ContDiffOn ℝ ∞ L V ∧ ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          MapCInfConvergenceOnCompacts V
            (fun k v => Fn (φ (κ (μ k))) ((X (φ (κ (μ k)))).T + t)
              (lrstSliceRead (D.map (μ k)) c c' t h v)) L) :
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a) (G₀.chart i b z)) ℓ := by
  have hloc : ∀ z₀ : {z : ConeHalfModel (codimTwoSplitDim n) // 0 < z.1},
      ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧
        (z₀ : ConeHalfModel (codimTwoSplitDim n)) ∈ U ∧ MapCInfConvergenceOnCompacts U
          (fun i z => Fn (φ (s i)) ((X (φ (s i))).T - a) (G₀.chart i b z)) ℓ := by
    rintro ⟨z₀, hz₀⟩
    obtain ⟨c, c', hc', hIcc, U, V, θ, hU, hz₀U, hUs, hV, hVt, hθ, hθV, hcone, horbit⟩ :=
      hL.patch b z₀ hz₀
    refine ⟨U, hU, hz₀U, ?_⟩
    have hA : -a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hA₀ : -a₀ ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha₀.2], by linarith [ha₀.1]⟩
    have hAt : -a ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA))
    have hA₀t : -a₀ ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA₀))
    have hchart : ∀ i, ∀ z ∈ U,
        G₀.chart i b z = lrstSliceRead (hL.maps.map i) c c' (-a₀) hA₀t (θ z) := by
      intro i z hz
      obtain ⟨h, he⟩ := hcone z hz
      rw [hL.chart_eq i b z (hUs hz), he]
      rfl
    intro K hK hKU p
    refine mapCPConvergenceOn_iff_eventually.2 fun ε hε => ?_
    refine eventually_of_forall_subseq fun σ hσ => ?_
    obtain ⟨μ, hμ, L, hLs, hLc⟩ :=
      hslice (s ∘ σ) (hs.comp hσ) (hL.maps.subseq hσ) c c' hc' hIcc V hV hVt horbit
    have hκ : StrictMono (φ ∘ s ∘ σ ∘ μ) := hφ.comp (hs.comp (hσ.comp hμ))
    have hsmA := hsm a ha _ hκ
    have hsmA₀ := hsm a₀ ha₀ _ hκ
    have hconvA : MapCInfConvergenceOnCompacts V
        (fun k v => Fn (φ (s (σ (μ k)))) ((X (φ (s (σ (μ k))))).T - a)
          (lrstSliceRead (((hL.maps.subseq hσ).subseq hμ).map k) c c' (-a) hAt v)) L := by
      have h := hLc (-a) hA hAt
      simp only [← sub_eq_add_neg] at h
      exact h
    have hconvA₀ : MapCInfConvergenceOnCompacts V
        (fun k v => Fn (φ (s (σ (μ k)))) ((X (φ (s (σ (μ k))))).T - a₀)
          (lrstSliceRead (((hL.maps.subseq hσ).subseq hμ).map k) c c' (-a₀) hA₀t v)) L := by
      have h := hLc (-a₀) hA₀ hA₀t
      simp only [← sub_eq_add_neg] at h
      exact h
    have huIcc : uIcc (-a₀) (-a) ⊆ Icc (-2 : ℝ) (-1) :=
      uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA)
    have hT := htrans (fun i => (X i).toLimitRow) φ R C hL.M hL.w hL.hI hL.hIn hL.hcompat _
      ((hs.comp hσ).comp hμ) ((hL.maps.subseq hσ).subseq hμ)
      c c' hc' V hV hVt (-a₀) (-a) hA₀t hAt (huIcc.trans hIcc)
      (fun v hv t ht h => horbit v hv t (huIcc ht) h) _ hsmA L hLs hconvA
    have hsmooth : ∀ {a' : ℝ},
        (∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (Fn (φ (s (σ (μ k)))) ((X (φ (s (σ (μ k))))).T - a'))) →
        ∀ K' ⊆ V, IsCompact K' → ∃ N : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen N ∧
          K' ⊆ N ∧ ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun v => Fn (φ (s (σ (μ k))))
            ((X (φ (s (σ (μ k))))).T - a')
              (lrstSliceRead (((hL.maps.subseq hσ).subseq hμ).map k) c c' (-a₀) hA₀t v)) N :=
      fun hev K' hK'V hK' =>
        ((hL.maps.subseq hσ).subseq hμ).eventually_contDiffOn_sliceRead c hc' hA₀t hK'
          (hK'V.trans hVt)
        (fun v hv => horbit v (hK'V hv) (-a₀) (Ioo_subset_Icc_self hA₀) hA₀t) hev
    have hP := mapCInfConvergenceOnCompacts_precomp_local hU hV hT (hsmooth hsmA) hLs hθ hθV
    have hP₀ := mapCInfConvergenceOnCompacts_precomp_local hU hV hconvA₀ (hsmooth hsmA₀) hLs hθ
      hθV
    have hG : MapCInfConvergenceOnCompacts U
        (fun k z => Fn (φ (s (σ (μ k)))) ((X (φ (s (σ (μ k))))).T - a₀)
          (lrstSliceRead (((hL.maps.subseq hσ).subseq hμ).map k) c c' (-a₀) hA₀t (θ z))) ℓ := by
      refine (sameChartsPrime_mapCInf_mono (h₀.comp_subseq (hσ.comp hμ)) hUs).congr hU
        (fun k z hz => ?_) (fun _ _ => rfl)
      dsimp only
      rw [hchart _ z hz]
      rfl
    have hLℓ : ∀ z ∈ U, L (θ z) = ℓ z := fun z hz =>
      sameChartsPrime_mapCInf_limit_unique hP₀ hG hz
    have hfin : MapCInfConvergenceOnCompacts U
        (fun k z => Fn (φ (s (σ (μ k)))) ((X (φ (s (σ (μ k))))).T - a)
          (G₀.chart (σ (μ k)) b z)) ℓ := by
      refine hP.congr hU (fun k z hz => ?_) (fun z hz => (hLℓ z hz).symm)
      dsimp only
      rw [hchart _ z hz]
      rfl
    exact ⟨μ, hμ, mapCPConvergenceOn_iff_eventually.1 (hfin K hK hKU p) ε hε⟩
  choose U hUo hzU hUc using hloc
  exact mapCInfConvergenceOnCompacts_of_open_cover _ U hUo
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩) _ _ hUc

end CodimTwoConeRadialAgeChartsGen.LimitCompatible

/-! ## The primed coordinate and radial children -/

/-- **The primed coordinate child** over the time transport child and the coordinate
slice-limit child. -/
theorem codimTwoConeSameChartsCoordPrime_of_children {n : ℕ}
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : ∀ j, CodimTwoConeSliceCoordLimitStatementGen.{u} E n j) :
    CodimTwoConeSameChartsCoordStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ hL a ha b j
  exact hL.transfer_fun hRC.1 hs htrans (fun m t => y m j t) ha ha₀ b (fun z => z.2 j)
    (fun a' ha' σ hσ =>
      (eventually_coord_radial_contMDiff hσ htol hsplit ha').mono fun _ h => h.1 j)
    (G₀.coordinate_converges b j)
    (fun κ hκ D c c' hc' hIcc V hV hVt horbit =>
      hslice j hE Y X y δ htol hδ hsplit hst hss φ R C hRC hL.w hL.w_lt hL.M hL.shiftStart_lt
        hL.setting hL.hI hL.hIn hL.hcompat κ hκ D c c' hc' hIcc V hV hVt horbit)

/-- **The primed radial child** over the time transport child and the radial slice-limit
child. -/
theorem codimTwoConeSameChartsRadialPrime_of_children {n : ℕ}
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : CodimTwoConeSliceRadialLimitStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ hL a ha b
  exact hL.transfer_fun hRC.1 hs htrans (fun m t => (X m).radial (y m) t) ha ha₀ b
    (fun z => z.1 ^ 2)
    (fun a' ha' σ hσ => (eventually_coord_radial_contMDiff hσ htol hsplit ha').mono fun _ h => h.2)
    (G₀.radial_converges b)
    (fun κ hκ D c c' hc' hIcc V hV hVt horbit =>
      hslice hE Y X y δ htol hδ hsplit hst hss φ R C hRC hL.w hL.w_lt hL.M hL.shiftStart_lt
        hL.setting hL.hI hL.hIn hL.hcompat κ hκ D c c' hc' hIcc V hV hVt horbit)

end RicciFlow.Bamler.Structure
