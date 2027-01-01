/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CapturedSmoothSheet
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalInvertibility
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LimitIdentities

/-! # Global marked inverse sheets from converging local coordinate patches -/
noncomputable section
open Set Filter Topology TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type*} [TopologicalSpace B]
  {J : ModelWithCorners ℝ F B} {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y] [T2Space Y]

/-- Local identifications over a compact band glue to a single smooth inverse
sheet on its simply connected interior. Compact chart cores controlling this
sheet are chosen before the stage index. The condition on overlaps concerns
only sequences representing the same limiting point in the Euclidean marking. -/
theorem exists_marked_band_sheet
    {ι : Type*} (U : ι → Opens E) (P : ℕ → ι → E → Y) (G : ℕ → Y → E)
    (hG : ∀ n, ContMDiff J 𝓘(ℝ, E) ∞ (G n))
    (hP : ∀ i, ∀ᶠ n in atTop, IsLocalDiffeomorphOn 𝓘(ℝ, E) J ∞ (P n i) (U i))
    (hconv : ∀ i, MapCInfConvergenceOnCompacts (U i) (fun n => G n ∘ P n i) id)
    (hsync : ∀ i j, ∀ z ∈ (U i : Set E) ∩ U j,
      ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {xs : ℕ → E}, Tendsto xs atTop (𝓝 z) →
        ∃ ys : ℕ → E, Tendsto ys atTop (𝓝 z) ∧ ∀ᶠ n in atTop, P (σ n) j (ys n) = P (σ n) i (xs n))
    (W : Opens E) [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hW : IsCompact (closure (W : Set E))) (hcover : closure (W : Set E) ⊆ ⋃ i, U i)
    (x₀ : W) :
    ∃ m : ℕ, ∃ i : Fin m → ι, ∃ K : Fin m → Set E,
      (∀ j, IsCompact (K j) ∧ K j ⊆ U (i j)) ∧
      closure (W : Set E) ⊆ ⋃ j, interior (K j) ∧
      ∀ᶠ n in atTop, ∃ s : W → Y, IsLocalDiffeomorph 𝓘(ℝ, E) J ∞ s ∧
        (∀ x : W, G n (s x) = x.val) ∧ range s ⊆ ⋃ j, P n (i j) '' K j := by
  classical
  let D := closure (W : Set E)
  choose a ha using fun z : D => mem_iUnion.mp (hcover z.2)
  choose C hC hzC hCU using fun z : D => exists_compact_subset (U (a z)).isOpen (ha z)
  obtain ⟨T, hT⟩ := hW.elim_finite_subcover (fun z : D => interior (C z))
    (fun _ => isOpen_interior) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzC _⟩)
  let e := Fintype.equivFin T
  let i (j : Fin (Fintype.card T)) := a (e.symm j).val
  let K (j : Fin (Fintype.card T)) := C (e.symm j).val
  have hK (j) : IsCompact (K j) ∧ K j ⊆ U (i j) := ⟨hC _, hCU _⟩
  have hcov : D ⊆ ⋃ j, interior (K j) := by
    intro z hz
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.mp (hT hz)
    exact mem_iUnion.mpr ⟨e ⟨w, hw⟩, by simpa only [K, e.symm_apply_apply] using h⟩
  refine ⟨_, i, K, hK, hcov, ?_⟩
  let Bn (n : ℕ) := ⋃ j, P n (i j) '' K j
  have hpres (j) := hP (i j)
  have hcG (j) : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G n ∘ P n (i j)) (U (i j)) :=
    (hpres j).mono fun n hn =>
      contMDiffOn_iff_contDiffOn.mp ((hG n).comp_contMDiffOn hn.contMDiffOn)
  have hcD (j) := (hconv (i j)).eventually_isLocalDiffeomorphOn
    (U (i j)).isOpen (hK j).1 (hK j).2 (hcG j)
  have hconvPt (j) {σ : ℕ → ℕ} (hσ : StrictMono σ) {z : E} {xs : ℕ → E}
      (hx : Tendsto xs atTop (𝓝 z)) (hz : z ∈ K j) :
      Tendsto (fun n => G (σ n) (P (σ n) (i j) (xs n))) atTop (𝓝 z) :=
    MapCInfConvergenceOnCompacts.tendsto_comp (U (i j)).isOpen
      ((hconv (i j)).comp_subseq hσ) hx ((hK j).2 hz) continuousWithinAt_id
  have hopen (j) : ∀ᶠ n in atTop, IsOpen (P n (i j) '' interior (K j)) := by
    filter_upwards [hpres j] with n hn
    let V : Opens E := ⟨interior (K j), isOpen_interior⟩
    have hd := isLocalDiffeomorph_restrict_open V
      (fun x => hn ⟨x.val, (hK j).2 (interior_subset x.2)⟩)
    have hr : range (fun x : V => P n (i j) x) = P n (i j) '' interior (K j) :=
      Set.ext fun y => ⟨fun ⟨x, hx⟩ => ⟨x.val, x.2, hx⟩,
        fun ⟨x, hx, heq⟩ => ⟨⟨x, hx⟩, heq⟩⟩
    rw [← hr]
    exact hd.isOpenMap.isOpen_range
  have hcap (j) : ∀ᶠ n in atTop, ∀ z ∈ K j, G n (P n (i j) z) ∈ D →
      P n (i j) z ∈ interior (Bn n) := by
    by_contra! hbad
    obtain ⟨σ, hσ, h⟩ := extraction_of_frequently_atTop hbad
    choose ps hps hmem hfail using h
    obtain ⟨z, hz, κ, hκ, hs⟩ := (hK j).1.isSeqCompact hps
    have hzD : z ∈ D := isClosed_closure.mem_of_tendsto (hconvPt j (hσ.comp hκ) hs hz)
      (Eventually.of_forall fun k => hmem (κ k))
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcov hzD)
    obtain ⟨qs, hqs, he⟩ := hsync (i j) (i w) z
      ⟨(hK j).2 hz, (hK w).2 (interior_subset hw)⟩ (hσ.comp hκ) hs
    obtain ⟨n, hn, hm, hO⟩ := (he.and ((hqs.eventually (isOpen_interior.mem_nhds hw)).and
      ((hσ.comp hκ).tendsto_atTop.eventually (hopen w)))).exists
    apply hfail (κ n)
    change P (σ (κ n)) (i w) (qs n) = P (σ (κ n)) (i j) (ps (κ n)) at hn
    rw [← hn]
    have hu : P (σ (κ n)) (i w) '' K w ⊆ Bn (σ (κ n)) :=
      subset_iUnion (fun j => P (σ (κ n)) (i j) '' K j) w
    exact interior_maximal ((image_mono interior_subset).trans hu) hO
      (mem_image_of_mem _ hm)
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hcov (subset_closure x₀.2))
  have h₀ := (hconvPt j₀ strictMono_id (tendsto_const_nhds (x := x₀.val))
    (interior_subset hj₀)).eventually (W.isOpen.mem_nhds x₀.2)
  filter_upwards [Filter.eventually_all.mpr hpres, Filter.eventually_all.mpr hcD,
    Filter.eventually_all.mpr hcap, h₀] with n hpc hdc hcap' hn₀
  have hB : IsCompact (Bn n) := isCompact_iUnion fun j =>
    (hK j).1.image_of_continuousOn ((hpc j).contMDiffOn.continuousOn.mono (hK j).2)
  have hc : Bn n ∩ G n ⁻¹' (W : Set E) ⊆ interior (Bn n) := by
    rintro y ⟨hy, hG⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact hcap' j z hz (subset_closure hG)
  have hd : IsLocalDiffeomorphOn J 𝓘(ℝ, E) ∞ (G n) (Bn n ∩ G n ⁻¹' (W : Set E)) := by
    rintro ⟨y, hy, _⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact isLocalDiffeomorphAt_of_comp (f := P n (i j)) (g := G n) (x := z)
      (hdc j ⟨z, hz⟩) (hpc j ⟨z, (hK j).2 hz⟩)
  obtain ⟨s, hs, hGs, _⟩ := exists_marked_sheet_of_compact_capture (hG n).continuous W hB hc hd
    (mem_iUnion.mpr ⟨j₀, x₀.val, interior_subset hj₀, rfl⟩) hn₀
  exact ⟨s, hs, fun x => (hGs x).2, range_subset_iff.mpr fun x => (hGs x).1⟩

end RicciFlow.Geometry.Manifold
