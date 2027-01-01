/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MapConvergence.InverseBranches
import RicciFlow.Geometry.Manifold.MarkedBandGluing

/-! # Smooth coordinate expressions of a global sheet in a converging atlas -/
noncomputable section
open Set Filter Topology TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace RicciFlow.Geometry.Manifold
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A global right inverse captured by finitely many compatible compact
chart cores has, on every smaller neighborhood, its actual expression as a
smoothly convergent inverse branch in any chart containing the limit point. -/
theorem exists_smooth_coordinates_of_captured_sheet
    {ι : Type*} [Finite ι] (U : ι → Opens E) (P : ℕ → ι → E → Y) (G : ℕ → Y → E)
    (T : ι → Set E) (hT : ∀ j, IsCompact (T j) ∧ T j ⊆ U j)
    (hc : ∀ i, MapCInfConvergenceOnCompacts (U i) (fun n => G n ∘ P n i) id)
    (hsm : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G n ∘ P n i) (U i))
    (hsync : ∀ i j, ∀ z ∈ (U i : Set E) ∩ U j,
      ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {xs : ℕ → E}, Tendsto xs atTop (𝓝 z) →
        ∃ ys : ℕ → E, Tendsto ys atTop (𝓝 z) ∧ ∀ᶠ n in atTop, P (σ n) j (ys n) = P (σ n) i (xs n))
    (W : Opens E) (s : ℕ → W → Y)
    (hs : ∀ᶠ n in atTop, (∀ x : W, G n (s n x) = x.val) ∧ range (s n) ⊆ ⋃ j, P n j '' T j)
    (i : ι) (z₀ : W) (hz : z₀.val ∈ U i) :
    ∃ (V : Set E) (b : ℕ → E → E), IsOpen V ∧ z₀.val ∈ V ∧
      ∃ hVW : V ⊆ W, V ⊆ U i ∧ MapCInfConvergenceOnCompacts V b id ∧
        (∀ n, ContDiffOn ℝ ∞ (b n) V) ∧
        ∀ᶠ n in atTop, MapsTo (b n) V (U i) ∧
          ∀ x (hx : x ∈ V), P n i (b n x) = s n ⟨x, hVW hx⟩ := by
  classical
  obtain ⟨D, δ, b, hD, hzD, hDU, hδ, hb, hbc, hbu⟩ := (hc i).exists_inverse_branch
    (U i).isOpen (isCompact_singleton (x := z₀.val)) (singleton_subset_iff.mpr hz) (hsm i)
  obtain ⟨L, hL, hzL, hLD⟩ := exists_compact_subset (hD.inter W.isOpen)
    (show z₀.val ∈ D ∩ W from ⟨hzD (mem_singleton _), z₀.2⟩)
  have hcap (j : ι) : ∀ᶠ n in atTop, ∀ p ∈ T j, G n (P n j p) ∈ L →
      ∃ y, dist y (G n (P n j p)) < δ ∧ P n i y = P n j p := by
    by_contra! hbad
    obtain ⟨σ, hσ, hh⟩ := extraction_of_frequently_atTop hbad
    choose ps hps hLps hfail using hh
    obtain ⟨z, hz, κ, hκ, hps'⟩ := (hT j).1.isSeqCompact hps
    have hg : Tendsto (fun n => G (σ (κ n)) (P (σ (κ n)) j (ps (κ n)))) atTop (𝓝 z) :=
      MapCInfConvergenceOnCompacts.tendsto_comp (U j).isOpen ((hc j).comp_subseq (hσ.comp hκ))
        hps' ((hT j).2 hz) continuousWithinAt_id
    have hzL' : z ∈ L := hL.isClosed.mem_of_tendsto hg
      (Eventually.of_forall fun n => hLps (κ n))
    obtain ⟨qs, hqs, he⟩ := hsync j i z ⟨(hT j).2 hz, hDU (hLD hzL').1⟩ (hσ.comp hκ) hps'
    have hdist := (hqs.dist hg).eventually (gt_mem_nhds (by simpa using hδ : dist z z < δ))
    obtain ⟨n, hn, hdist'⟩ := (he.and hdist).exists
    exact hfail (κ n) (qs n) hdist' hn
  have hVD : interior L ⊆ D := interior_subset.trans (hLD.trans inter_subset_left)
  have hVW : interior L ⊆ W := interior_subset.trans (hLD.trans inter_subset_right)
  refine ⟨interior L, b, isOpen_interior, hzL, hVW, hVD.trans hDU,
    fun K hK hKV => hb K hK (hKV.trans hVD), fun n => (hbc n).mono hVD, ?_⟩
  filter_upwards [hs, hbu, Filter.eventually_all.mpr hcap] with n hsn hbn hcapn
  refine ⟨hbn.1.mono_left hVD, ?_⟩
  intro x hx
  let w : W := ⟨x, hVW hx⟩
  obtain ⟨j, p, hp, he⟩ := mem_iUnion.mp (hsn.2 (mem_range_self w))
  have hG : G n (P n j p) = x := (congrArg (G n) he).trans (hsn.1 w)
  obtain ⟨y, hy, hpy⟩ := hcapn j p hp (hG ▸ interior_subset hx)
  have hdist : dist y x < δ := hG ▸ hy
  have hF : G n (P n i y) = x := (congrArg (G n) hpy).trans hG
  have hby := (hbn.2.2 x (hVD hx) y hdist).mp hF
  exact hby ▸ hpy.trans he

end RicciFlow.Geometry.Manifold
