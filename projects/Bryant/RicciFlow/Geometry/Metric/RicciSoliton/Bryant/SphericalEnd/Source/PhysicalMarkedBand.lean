/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMarkedProjection
import RicciFlow.Geometry.Manifold.MarkedSheetCoordinates

/-! # Simultaneous physical embeddings of compact marked bands -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v w
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- A simply connected marked open band with compact closure in the regular
part has one smooth embedding into each sufficiently late physical closed
slice. One finite set of chart cores controls the entire embedded image. The
physical projection composed with each original chart converges to the
identity on the coordinate neighborhoods containing those cores. -/
theorem exists_smooth_physical_band_embeddings
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (θ : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ → Euc 4) (hinj : Function.Injective θ)
    (hloc : ∀ i, IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 4) ∞
      (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩))
    (W : Opens (Euc 4)) [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hW : IsCompact (closure (W : Set (Euc 4)))) (x₀ : W)
    (hcov : closure (W : Set (Euc 4)) ⊆
      ⋃ i, range (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩)) :
    ∃ (G : ℕ → S.Space → Euc 4) (m : ℕ) (i : Fin m → ι) (T : Fin m → Set (Euc 4))
      (U : Fin m → Opens (Euc 4))
      (d : ∀ j, PartialDiffeomorph (𝓡 4) (𝓡 (K (i j)).lim.dim)
        (Euc 4) (K (i j)).lim.Carrier ∞),
      (∀ j, IsCompact (T j) ∧ T j ⊆ U j ∧ (U j : Set (Euc 4)) ⊆ (d j).source ∧
        ∀ z ∈ (d j).source, θ ((K (i j)).lim.slice ⟨t, interior_subset (hK (i j))⟩ (d j z)) = z) ∧
      closure (W : Set (Euc 4)) ⊆ ⋃ j, interior (T j) ∧
      (∀ j, MapCInfConvergenceOnCompacts (U j)
        (fun n => G n ∘ B.chartPointAt (K (i j)) n (r n) ∘ d j) id) ∧
      ∃ s : ℕ → Euc 4 → S.Space,
        (∀ᶠ n in atTop, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (s n) W ∧ InjOn (s n) W ∧
          (∀ x ∈ W, G n (s n x) = x) ∧
          s n '' W ⊆ ⋃ j, (B.chartPointAt (K (i j)) n (r n) ∘ d j) '' T j) ∧
        ∀ j (z : Euc 4), z ∈ (W : Set (Euc 4)) ∩ U j →
          ∃ (V : Set (Euc 4)) (b : ℕ → Euc 4 → Euc 4),
            IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧ V ⊆ U j ∧ MapCInfConvergenceOnCompacts V b id ∧
            (∀ n, ContDiffOn ℝ ∞ (b n) V) ∧ ∀ᶠ n in atTop, MapsTo (b n) V (U j) ∧
              ∀ x ∈ V, B.chartPointAt (K (i j)) n (r n) (d j (b n x)) = s n x := by
  classical
  let π (i : ι) := θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩
  have hπ (i : ι) : Function.Injective (π i) := hinj.comp ((K i).lim.injective_slice _)
  let d (i : ι) := (partialDiffeomorphOfInjectiveLocalDiffeomorph (π i) (hloc i) (hπ i)).symm
  have hds (i : ι) : (d i).source = range (π i) :=
    partialDiffeomorphOfInjectiveLocalDiffeomorph_target (π i) (hloc i) (hπ i)
  have hinv (i : ι) (z : Euc 4) (hz : z ∈ (d i).source) : π i (d i z) = z :=
    (d i).left_inv hz
  have hleft (i : ι) (p : (K i).lim.Carrier) : d i (π i p) = p :=
    (d i).right_inv (mem_univ p)
  obtain ⟨G, O, hO, hWO, hGc, hGl⟩ := B.exists_physical_marked_projection hS hr ht K hK θ hinj hloc
    hW hcov
  let U (i : ι) : Opens (Euc 4) := ⟨O ∩ (d i).source, hO.inter (d i).open_source⟩
  let P (n : ℕ) (i : ι) := B.chartPointAt (K i) n (r n) ∘ d i
  have hP (i : ι) : ∀ᶠ n in atTop, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (P n i) (U i) := by
    filter_upwards [B.eventually_chartPointAt_pullMetric (K i) (hK i) hr (Classical.arbitrary _)]
      with n hn
    exact fun z => ((d i).isLocalDiffeomorphAt (𝓡 4) (𝓡 (K i).lim.dim) ∞ z.2.2).comp
      (K := 𝓡 4) (P := S.Space) (hn.2.choose _)
  have hc (i : ι) := hGl (K i) (hK i) (U i) (U i).isOpen inter_subset_left (d i)
    ((d i).contMDiffOn_toFun.mono inter_subset_right) (fun x hx => hinv i x hx.2)
  have hsync (i j : ι) (z : Euc 4) (hz : z ∈ (U i : Set (Euc 4)) ∩ U j)
      {σ : ℕ → ℕ} (hσ : StrictMono σ) {xs : ℕ → Euc 4} (hx : Tendsto xs atTop (𝓝 z)) :
      ∃ ys : ℕ → Euc 4, Tendsto ys atTop (𝓝 z) ∧
        ∀ᶠ n in atTop, P (σ n) j (ys n) = P (σ n) i (xs n) := by
    have hval := hinj ((hinv i z hz.1.2).trans (hinv j z hz.2.2).symm)
    have hd := (d i).contMDiffOn_toFun.continuousOn.continuousAt
      ((d i).open_source.mem_nhds hz.1.2)
    obtain ⟨qs, hqs, he⟩ := B.exists_physical_chart_overlap (K i) (K j) hr (hK i) (hK j) hσ
      (congrArg (SpaceTime.mk _) hval) (hd.tendsto.comp hx)
    refine ⟨π j ∘ qs, ?_, ?_⟩
    · have hh := ((hloc j).contMDiff.continuous.tendsto (d j z)).comp hqs
      change Tendsto (π j ∘ qs) atTop (𝓝 (π j (d j z))) at hh
      rwa [hinv j z hz.2.2] at hh
    · filter_upwards [he] with n hn
      change B.chartPointAt (K j) (σ n) (r (σ n)) (d j (π j (qs n))) = _
      rwa [hleft]
  have hcov' : closure (W : Set (Euc 4)) ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, p, he⟩ := mem_iUnion.mp (hcov hz)
    exact mem_iUnion.mpr ⟨i, hWO hz, (hds i).symm ▸ ⟨p, he⟩⟩
  obtain ⟨m, i, T, hT, hcover, hband⟩ :=
    RicciFlow.Geometry.Manifold.exists_marked_band_sheet (J := 𝓡 4) U P G hGc hP hc hsync
      W hW hcov' x₀
  refine ⟨G, m, i, T, (fun j => U (i j)), (fun j => d (i j)),
    fun j => ⟨(hT j).1, (hT j).2, inter_subset_right, hinv _⟩,
    hcover, fun j => hc (i j), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hband
  let s₀ (n : ℕ) := (hN (max n N) (le_max_right ..)).choose
  let s (n : ℕ) (x : Euc 4) := if hx : x ∈ W then s₀ n ⟨x, hx⟩ else s₀ n x₀
  have hrestrict (n : ℕ) (x : W) : s n x = s₀ n x := dite_eq_left x.2
  have hevent : ∀ᶠ n in atTop, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (s₀ n) ∧
      (∀ x : W, G n (s₀ n x) = x.val) ∧ range (s₀ n) ⊆ ⋃ j, P n (i j) '' T j := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := (hN (max n N) (le_max_right ..)).choose_spec
    simpa only [s₀, max_eq_left hn] using! h
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hevent] with n hn
    have hres : s n ∘ (Subtype.val : W → Euc 4) = s₀ n := funext (hrestrict n)
    have hloc' : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (s n) W := by
      intro z
      apply isLocalDiffeomorphAt_of_comp (I := 𝓡 4) (f := (Subtype.val : W → Euc 4)) (x := z)
      · rw [hres]
        exact hn.1 z
      · exact isLocalDiffeomorph_subtype_val W z
    have hGs (x : Euc 4) (hx : x ∈ W) : G n (s n x) = x :=
      (congrArg (G n) (hrestrict n ⟨x, hx⟩)).trans (hn.2.1 ⟨x, hx⟩)
    refine ⟨hloc', fun x hx y hy he => (hGs x hx).symm.trans ((congrArg (G n) he).trans
      (hGs y hy)), hGs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [show s n x = s₀ n ⟨x, hx⟩ from hrestrict n ⟨x, hx⟩]
    exact hn.2.2 (mem_range_self (⟨x, hx⟩ : W))
  · intro j z hz
    have hsm (j : Fin m) : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G n ∘ P n (i j)) (U (i j)) :=
      (hP (i j)).mono fun n hn => contMDiffOn_iff_contDiffOn.mp
        ((hGc n).comp_contMDiffOn hn.contMDiffOn)
    obtain ⟨V, b, hV, hzV, hVW, hVU, hb, hbc, hh⟩ :=
      RicciFlow.Geometry.Manifold.exists_smooth_coordinates_of_captured_sheet
        (fun j => U (i j)) (fun n j => P n (i j)) G T hT (fun j => hc (i j)) hsm
        (fun j k => hsync (i j) (i k)) W s₀ (hevent.mono fun _ h => h.2) j ⟨z, hz.1⟩ hz.2
    refine ⟨V, b, hV, hzV, hVW, hVU, hb, hbc, ?_⟩
    exact hh.mono fun n hn => ⟨hn.1, fun x hx =>
      (hn.2 x hx).trans (hrestrict n ⟨x, hVW hx⟩).symm⟩

end BryantBlueprint.PhysicalSourceSlabs
