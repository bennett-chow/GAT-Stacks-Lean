/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCoreLocal
import RicciFlow.Bamler.Structure.LimitRowGlueAssemblyTopology

/-! # The gluing step over a glued map with local fields

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, Compactness theorem, §4.

`limitRowGlueAssembly_of_children` proves `LimitRowGlueAssemblyStatement E` from one child,
`LimitRowGlueLocalGluedStatement E` (**centre-of-mass gluing**): over a local atlas `A` along
`κ` there is one family of maps `ψ_k` (`LimitRowGlueLocalGlued A`) which is `C⁰`-close to every
local map `ψ^α_k` on compacta of `W_α` and has, on each `W_α`, the fields of
`LimitRowGlueEventual` (injective and smooth near compacta, metric, time-vector, density and
kernel convergence).

*What is proved here (globalization).* Every field of `LimitRowGlueEventual` on a compact set
of `ℛ*` follows from the fields on the members of the cover. The compact set is Hausdorff
(`ℛ* ⊆ ℛ`, `limitRowStar_subset_regularPart`), so it is a finite union of compact pieces inside
the `W_α`, each with a relative neighbourhood (`exists_compact_nhds_pieces`); the smoothness
fields are local, and the convergence fields are uniform bounds on the pieces. Injectivity on a
compact `K ⊆ ℛ*` is the one non-local field: the compact set of same-time pairs of `K` is cut
into pieces in some `W_α × W_α` (where `ψ_k` is injective by the child) and pieces in some
`W_α × W_β` off the diagonal, where `separated` keeps `ψ^α_k(x)` and `ψ^β_k(y)` a fixed
`δ` apart, while `ψ_k` is within `δ / 2` of both; so `ψ_k(x) ≠ ψ_k(y)`.

*Why the child is true.* Hamilton's centre-of-mass construction, slice by slice in
`(M_k, g_k(T_k + t))` with a smooth locally finite partition of unity on `ℛ*` subordinate to
`W_α`: see the docstring of `RicciFlow.Bamler.Structure.LimitRowGlueCoreLocal`. The charts
through `ℛ*` have dimension `n` (`limitRowStarDim`), so the local maps are local
diffeomorphisms for large `k`, the transitions `(ψ^β_k)⁻¹ ∘ ψ^α_k` tend to the identity in
`C^∞`, and `ψ_k = ψ^β_k ∘ τ_k` with `τ_k → id` in `C^∞` on compacta of `W_β`; the kernel
convergence passes through `τ_k → id` in `C⁰` because `K_k ∘ (ψ^α_k × ψ^β_k)` converges
uniformly on compacta to the continuous limit kernel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Chart points -/

section ChartPoint

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart point read `lrstRead id d c c'` at a chart time. -/
theorem lrstRead_id_of_mem (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (h : q.1 ∈ c.times) :
    lrstRead (fun x : F.SpaceTime => x) d c c' q = c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) := by
  simp only [lrstRead, lrstSliceRead, h, ↓reduceDIte]

/-- The chart point read is continuous on chart times times the chart target. -/
theorem continuousOn_lrstRead_id (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime) :
    ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
      {q | q.1 ∈ c.times ∧ q.2 ∈ c'.target} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : domRestrict {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | q.1 ∈ c.times ∧ q.2 ∈ c'.target}
      (lrstRead (fun x : F.SpaceTime => x) d c c') =
      fun q => c.toSpaceTime (c'.symm q.1.2, ⟨q.1.1, q.2.1⟩) :=
    funext fun q => lrstRead_id_of_mem c c' d q.2.1
  rw [heq]
  refine c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk ?_ ?_)
  · exact c'.continuousOn_symm.comp_continuous (continuous_snd.comp continuous_subtype_val)
      fun q => q.2.2
  · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- Membership in a chart region through the chart point read. -/
theorem mem_lrstChartRegion₀_iff (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    (S : Set F.SpaceTime) (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) :
    q ∈ lrstChartRegion₀ c c' S ↔
      q.1 ∈ interior c.times ∧ q.2 ∈ c'.target ∧ lrstRead (fun x => x) d c c' q ∈ S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [lrstRead_id_of_mem c c' d (interior_subset h1)]; exact h3 _⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun h => by rwa [lrstRead_id_of_mem c c' d h] at h3⟩

/-- On a set read into a chart region, the trace of the region over an open set is open. -/
theorem isOpen_preimage_lrstChartRegion₀ {X : Type*} [TopologicalSpace X] (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (π : X → ℝ × EuclideanSpace ℝ (Fin c.dim)) (hπ : Continuous π) {S : Set F.SpaceTime}
    {Q : Set X} (hQ : ∀ q ∈ Q, π q ∈ lrstChartRegion₀ c c' S) {W : Set F.SpaceTime}
    (hW : IsOpen W) : IsOpen ((↑) ⁻¹' {q | π q ∈ lrstChartRegion₀ c c' W} : Set Q) := by
  have hQ' : ∀ q : Q, (π q).1 ∈ interior c.times ∧ (π q).2 ∈ c'.target := fun q => by
    obtain ⟨h1, h2, -⟩ := hQ q q.2
    exact ⟨h1, h2⟩
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · have : IsEmpty Q := ⟨fun q => hE.elim
      (c.toSpaceTime (c'.symm (π q).2, ⟨(π q).1, interior_subset (hQ' q).1⟩))⟩
    rw [Set.eq_empty_of_isEmpty ((↑) ⁻¹' {q | π q ∈ lrstChartRegion₀ c c' W} : Set Q)]
    exact isOpen_empty
  · have hcont : Continuous fun q : Q => lrstRead (fun x : F.SpaceTime => x) d c c' (π q) :=
      (continuousOn_lrstRead_id c c' d).comp_continuous (hπ.comp continuous_subtype_val)
        fun q => ⟨interior_subset (hQ' q).1, (hQ' q).2⟩
    have heq : ((↑) ⁻¹' {q | π q ∈ lrstChartRegion₀ c c' W} : Set Q) =
        (fun q : Q => lrstRead (fun x : F.SpaceTime => x) d c c' (π q)) ⁻¹' W := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, mem_lrstChartRegion₀_iff c c' d]
      exact ⟨fun h => h.2.2, fun h => ⟨(hQ' q).1, (hQ' q).2, h⟩⟩
    rw [heq]
    exact hW.preimage hcont

/-- A set read into the chart region over `S` is covered by the regions over a cover of `S`. -/
theorem subset_iUnion_preimage_lrstChartRegion₀ {X ι : Type*} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (π : X → ℝ × EuclideanSpace ℝ (Fin c.dim)) {S : Set F.SpaceTime} {Q : Set X}
    (hQ : ∀ q ∈ Q, π q ∈ lrstChartRegion₀ c c' S) (W : ι → Set F.SpaceTime)
    (hSW : S ⊆ ⋃ α, W α) : Q ⊆ ⋃ α, {q | π q ∈ lrstChartRegion₀ c c' (W α)} := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := hQ q hq
  obtain ⟨α, hα⟩ := mem_iUnion.1 (hSW (h3 (interior_subset h1)))
  exact mem_iUnion.2 ⟨α, h1, h2, fun _ => hα⟩

/-- **`C^∞` convergence on chart regions from a cover.** -/
theorem mapCInf_of_lrstChartRegion₀_cover {X G ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (π : X → ℝ × EuclideanSpace ℝ (Fin c.dim)) (hπ : Continuous π) {S : Set F.SpaceTime}
    (W : ι → Set F.SpaceTime) (hW : ∀ α, IsOpen (W α)) (hSW : S ⊆ ⋃ α, W α)
    {Φ : ℕ → X → G} {Φinf : X → G}
    (h : ∀ α, MapCInfConvergenceOnCompacts {q | π q ∈ lrstChartRegion₀ c c' (W α)} Φ Φinf) :
    MapCInfConvergenceOnCompacts {q | π q ∈ lrstChartRegion₀ c c' S} Φ Φinf := by
  intro Q hQ hQS p ε hε
  have hev : ∀ᶠ k in atTop, ∀ x ∈ Q, ∀ r ≤ p, mapDerivNorm r (Φ k) Φinf x ≤ ε := by
    refine eventually_forall_of_compact_pieces hQ
      (fun α => {q | π q ∈ lrstChartRegion₀ c c' (W α)})
      (fun α => isOpen_preimage_lrstChartRegion₀ c c' π hπ (fun q hq => hQS hq) (hW α))
      (subset_iUnion_preimage_lrstChartRegion₀ c c' π (fun q hq => hQS hq) W hSW) ?_
    intro α L hL hLW _
    obtain ⟨k0, hk0⟩ := h α L hL hLW p ε hε
    exact eventually_atTop.2 ⟨k0, fun k hk x hx r hr => hk0 k hk r hr x hx⟩
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  exact ⟨k0, fun k hk r hr x hx => hk0 k hk x hx r hr⟩

/-- **`C^∞` convergence on space-time chart regions from a cover.** -/
theorem mapCInf_of_lrstChartRegion_cover {β G ι : Type*} [NormedAddCommGroup β]
    [NormedSpace ℝ β] [NormedAddCommGroup G] [NormedSpace ℝ G] (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {S : Set F.SpaceTime}
    (W : ι → Set F.SpaceTime) (hW : ∀ α, IsOpen (W α)) (hSW : S ⊆ ⋃ α, W α)
    {Φ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × β → G}
    {Φinf : ℝ × EuclideanSpace ℝ (Fin c.dim) × β → G}
    (h : ∀ α, MapCInfConvergenceOnCompacts (lrstChartRegion c c' (W α)) Φ Φinf) :
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' S) Φ Φinf := by
  have hreg : ∀ T : Set F.SpaceTime,
      (lrstChartRegion c c' T : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × β)) =
        {q | (q.1, q.2.1) ∈ lrstChartRegion₀ c c' T} := fun _ => rfl
  rw [hreg]
  exact mapCInf_of_lrstChartRegion₀_cover c c'
    (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) × β => (q.1, q.2.1)) (by fun_prop) W hW hSW
    fun α => by rw [← hreg (W α)]; exact h α

end ChartPoint

/-- **`C^p` convergence on a product from pieces of the first factor.** -/
theorem mapCP_prod_of_compact_pieces {X Y G ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {K : Set X} (hK : IsCompact K) (T : Set Y) (V : ι → Set X)
    (hVo : ∀ α, IsOpen ((↑) ⁻¹' V α : Set K)) (hKV : K ⊆ ⋃ α, V α) {p : ℕ}
    {Φ : ℕ → X × Y → G} {Φinf : X × Y → G}
    (h : ∀ α (L : Set X), IsCompact L → L ⊆ V α → L ⊆ K → MapCPConvergenceOn (L ×ˢ T) p Φ Φinf) :
    MapCPConvergenceOn (K ×ˢ T) p Φ Φinf := by
  intro ε hε
  have hev : ∀ᶠ k in atTop, ∀ z ∈ K, ∀ r ≤ p, ∀ w ∈ T, mapDerivNorm r (Φ k) Φinf (z, w) ≤ ε := by
    refine eventually_forall_of_compact_pieces hK V hVo hKV ?_
    intro α L hL hLV hLK
    obtain ⟨k0, hk0⟩ := h α L hL hLV hLK ε hε
    exact eventually_atTop.2 ⟨k0, fun k hk z hz r hr w hw => hk0 k hk r hr (z, w) ⟨hz, hw⟩⟩
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  exact ⟨k0, fun k hk r hr q hq => hk0 k hk q.1 hq.1 r hr q.2 hq.2⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- **A glued map over a local atlas**: maps `ψ_k : X^∞ → M_{φ(κ k)}`, `C⁰`-close to each local
map `ψ^α_k` on compacta of `W_α`, with the fields of `LimitRowGlueEventual` on each `W_α`.
A statement shape, not a hypothesis. -/
structure LimitRowGlueLocalGlued [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) where
  /-- The spatial parts of the glued maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- On compacta of `W_α`, `ψ_k` is `g_k`-close to `ψ^α_k` for large `k`. -/
  near : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      riemannianEDistOf (I := 𝓘(ℝ, E))
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time)) (map k x) (A.map α k x) <
        ENNReal.ofReal ε
  /-- For large `k`, `ψ_k` is injective on a compact `K ⊆ W_α`. -/
  eventually_injOn : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → map k x = map k y → x = y
  /-- For large `k`, the slices of `ψ_k` are smooth on a compact `K ⊆ W_α`. -/
  eventually_slice_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
        {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}
  /-- For large `k`, the space-time reads of `ψ_k` are smooth on a compact `K ⊆ W_α`. -/
  eventually_joint_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)
  /-- `ψ_k^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `(W_α)_s`, in every chart. -/
  slice_metric : ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
    (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α) →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c')
  /-- `ψ_k^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `W_α`. -/
  joint_metric : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (A.dom α))
      (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k) c c')
      (lrstChartMetricCoord c c')
  /-- `ψ_k^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `W_α`. -/
  time_vector : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (A.dom α))
      (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k)
        (Z (φ (κ k))).p c c')
      (fun _ => 0)
  /-- `v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `W_α`. -/
  density_joint : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
            (lrstSliceRead (map k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
        else 0)
      (fun q => lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2))
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ W_α × W_β : t(y) < t(x)}`. -/
  kernel_pairs : ∀ α β, ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ (κ i))).K (map i z.1) ((Z (φ (κ i))).T + z.1.time) (map i z.2)
          ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

variable (E) in
/-- **Child (centre-of-mass gluing).** In the situation of the core, over every local atlas
along a subsequence `κ` there is a glued map with the local fields. See the module docstring
for why it is true. -/
def LimitRowGlueLocalGluedStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        Nonempty (LimitRowGlueLocalGlued A)

/-- **Globalization**: a glued map with the local fields over a local atlas has the fields of
`LimitRowGlueEventual` on `ℛ*`. See the module docstring. -/
def limitRowGlueEventual_of_glued [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ} (hR : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) {κ : ℕ → ℕ}
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (G : LimitRowGlueLocalGlued A) :
    LimitRowGlueEventual Z φ R C M a hI hIn hcompat hR κ := by
  have hSR : limitRowStar Z φ R C M a hI hIn hcompat ⊆ R.flow.regularPart :=
    limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have hcov : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, A.dom α := A.cover
  have hdo : ∀ (K : Set R.flow.SpaceTime) α, IsOpen ((↑) ⁻¹' A.dom α : Set K) :=
    fun _ α => (A.dom_open α).preimage continuous_subtype_val
  refine ⟨G.map, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK hKS
    let P2 : Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
      (K ×ˢ K) ∩ {z | (z.1.time : ℝ) = z.2.time}
    have hP2 : IsCompact P2 := (hK.prod hK).inter_right
      (isClosed_eq (R.flow.continuous_time.comp continuous_fst)
        (R.flow.continuous_time.comp continuous_snd))
    have hP2R : ∀ z ∈ P2, z.1 ∈ R.flow.regularPart ∧ z.2 ∈ R.flow.regularPart :=
      fun z hz => ⟨hSR (hKS hz.1.1), hSR (hKS hz.1.2)⟩
    have : T2Space P2 := t2Space_of_subset_prod hP2R
    let V : A.ι ⊕ (A.ι × A.ι) → Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
      Sum.elim (fun α => A.dom α ×ˢ A.dom α)
        (fun p => (A.dom p.1 ×ˢ A.dom p.2) ∩ {z | z.1 ≠ z.2})
    have hVo : ∀ i, IsOpen ((↑) ⁻¹' V i : Set P2) := by
      rintro (α | ⟨α, β⟩)
      · exact ((A.dom_open α).prod (A.dom_open α)).preimage continuous_subtype_val
      · have hne : IsOpen {z : P2 | (⟨z.1.1, (hP2R z.1 z.2).1⟩ : R.flow.regularPart) ≠
            ⟨z.1.2, (hP2R z.1 z.2).2⟩} :=
          isOpen_ne_fun ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        have heq : ((↑) ⁻¹' V (.inr (α, β)) : Set P2) =
            ((↑) ⁻¹' (A.dom α ×ˢ A.dom β) : Set P2) ∩
              {z : P2 | (⟨z.1.1, (hP2R z.1 z.2).1⟩ : R.flow.regularPart) ≠
                ⟨z.1.2, (hP2R z.1 z.2).2⟩} := by
          ext z
          simp only [V, Sum.elim_inr, mem_preimage, mem_inter_iff, mem_ofPred_eq, ne_eq,
            Subtype.mk.injEq]
        rw [heq]
        exact (((A.dom_open α).prod (A.dom_open β)).preimage continuous_subtype_val).inter hne
    have hPV : P2 ⊆ ⋃ i, V i := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, -⟩
      obtain ⟨α, hα⟩ := mem_iUnion.1 (hcov (hKS hx))
      by_cases hxy : x = y
      · subst hxy
        exact mem_iUnion.2 ⟨.inl α, hα, hα⟩
      · obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcov (hKS hy))
        exact mem_iUnion.2 ⟨.inr (α, β), ⟨hα, hβ⟩, hxy⟩
    have hev : ∀ᶠ k in atTop, ∀ z ∈ P2,
        (z.1.time : ℝ) = z.2.time → G.map k z.1 = G.map k z.2 → z.1 = z.2 := by
      refine eventually_forall_of_compact_pieces hP2 V hVo hPV ?_
      rintro (α | ⟨α, β⟩) L hL hLV hLP
      · have hK' : IsCompact (Prod.fst '' L ∪ Prod.snd '' L) :=
          (hL.image continuous_fst).union (hL.image continuous_snd)
        have hK'W : Prod.fst '' L ∪ Prod.snd '' L ⊆ A.dom α := by
          rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
          exacts [(hLV hz).1, (hLV hz).2]
        filter_upwards [G.eventually_injOn α _ hK' hK'W] with k hk z hz ht he
        exact hk z.1 (Or.inl ⟨z, hz, rfl⟩) z.2 (Or.inr ⟨z, hz, rfl⟩) ht he
      · obtain ⟨δ, hδ, hsep⟩ := A.separated α β L hL fun z hz =>
          ⟨(hLV hz).1.1, (hLV hz).1.2, (hLP hz).2, (hLV hz).2⟩
        have h1 := G.near α (Prod.fst '' L) (hL.image continuous_fst)
          (by rintro _ ⟨z, hz, rfl⟩; exact (hLV hz).1.1) (δ / 2) (by positivity)
        have h2 := G.near β (Prod.snd '' L) (hL.image continuous_snd)
          (by rintro _ ⟨z, hz, rfl⟩; exact (hLV hz).1.2) (δ / 2) (by positivity)
        filter_upwards [hsep, h1, h2] with k hk hk1 hk2 z hz ht he
        exfalso
        have e0 := hk z hz
        have e1 := hk1 z.1 ⟨z, hz, rfl⟩
        have e2 := hk2 z.2 ⟨z, hz, rfl⟩
        rw [← ht, ← he] at e2
        have tri := riemannianEDistOf_triangle (I := 𝓘(ℝ, E))
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + z.1.time))
          (A.map α k z.1) (G.map k z.1) (A.map β k z.2)
        rw [riemannianEDistOf_comm _ (A.map α k z.1) (G.map k z.1)] at tri
        have hlt : ENNReal.ofReal δ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          lt_of_le_of_lt (e0.trans tri) (ENNReal.add_lt_add e1 e2)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hlt
        exact lt_irrefl _ hlt
    filter_upwards [hev] with k hk x hx y hy hxy he
    exact hk (x, y) ⟨⟨hx, hy⟩, hxy⟩ hxy he
  · intro K hK hKS
    have : T2Space K := t2Space_of_subset (hKS.trans hSR)
    obtain ⟨t, α, N, hNc, hNW, -, hcovN⟩ :=
      exists_compact_nhds_pieces hK A.dom (hdo K) (hKS.trans hcov)
    have hall := (eventually_all_finset t).2 fun x _ =>
      G.eventually_slice_smooth (α x) (N x) (hNc x) (hNW x)
    filter_upwards [hall] with k hk c s hs y0 hy0
    obtain ⟨x, hxt, u, hu, hsub⟩ := hcovN (c.toSpaceTime (y0, ⟨s, hs⟩)) hy0
    have hpu : (fun y => c.toSpaceTime (y, ⟨s, hs⟩)) ⁻¹' u ∈ 𝓝 y0 :=
      (c.isOpenEmbedding_toSpaceTime.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds hu
    have hsubN : {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K} ∩
        (fun y => c.toSpaceTime (y, ⟨s, hs⟩)) ⁻¹' u ⊆
          {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ N x} := fun y hy => hsub hy
    have hmem : y0 ∈ {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ N x} :=
      hsubN ⟨hy0, mem_of_mem_nhds hpu⟩
    exact (contMDiffWithinAt_inter hpu).1 ((hk x hxt c s hs y0 hmem).mono hsubN)
  · intro K hK hKS
    have : T2Space K := t2Space_of_subset (hKS.trans hSR)
    obtain ⟨t, α, N, hNc, hNW, -, hcovN⟩ :=
      exists_compact_nhds_pieces hK A.dom (hdo K) (hKS.trans hcov)
    have hall := (eventually_all_finset t).2 fun x _ =>
      G.eventually_joint_smooth (α x) (N x) (hNc x) (hNW x)
    filter_upwards [hall] with k hk c c' hc' q0 hq0
    obtain ⟨h1, h2, h3⟩ := hq0
    have hy0 := h3 (interior_subset h1)
    obtain ⟨x, hxt, u, hu, hsub⟩ := hcovN _ hy0
    have hD : {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | q.1 ∈ interior c.times ∧
        q.2 ∈ c'.target} ∈ 𝓝 q0 :=
      ((isOpen_interior.preimage continuous_fst).inter
        (c'.open_target.preimage continuous_snd)).mem_nhds ⟨h1, h2⟩
    have hcont : ContinuousAt (lrstRead (fun x : R.flow.SpaceTime => x)
        (c.toSpaceTime (c'.symm q0.2, ⟨q0.1, interior_subset h1⟩)) c c') q0 :=
      ((continuousOn_lrstRead_id c c' _).mono
        fun q hq => ⟨interior_subset hq.1, hq.2⟩).continuousAt hD
    have hpu := hcont.preimage_mem_nhds
      (by rw [lrstRead_id_of_mem c c' _ (interior_subset h1)]; exact hu)
    have hsubR : lrstChartRegion₀ c c' K ∩ (lrstRead (fun x : R.flow.SpaceTime => x)
        (c.toSpaceTime (c'.symm q0.2, ⟨q0.1, interior_subset h1⟩)) c c') ⁻¹' u ⊆
          lrstChartRegion₀ c c' (N x) := by
      rintro q ⟨⟨g1, g2, g3⟩, gu⟩
      refine ⟨g1, g2, fun h => hsub ⟨g3 h, ?_⟩⟩
      rwa [mem_preimage, lrstRead_id_of_mem c c' _ h] at gu
    have hq0' : q0 ∈ lrstChartRegion₀ c c' (N x) :=
      hsubR ⟨⟨h1, h2, h3⟩, mem_of_mem_nhds hpu⟩
    exact (contMDiffWithinAt_inter hpu).1 ((hk x hxt c c' hc' q0 hq0').mono hsubR)
  · intro c s hs c' hc' K hKt hK hKS p
    have hcont : ContinuousOn (fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) c'.target :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
        (c'.continuousOn_symm.prodMk continuousOn_const)
    refine mapCP_prod_of_compact_pieces hK _
      (fun α => {z | c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α})
      (fun α => (A.dom_open α).preimage (hcont.mono hKt).domRestrict)
      (fun z hz => by
        obtain ⟨α, hα⟩ := mem_iUnion.1 (hcov (hKS z hz))
        exact mem_iUnion.2 ⟨α, hα⟩) ?_
    intro α L hL hLV hLK
    exact G.slice_metric α c s hs c' hc' L (hLK.trans hKt) hL (fun z hz => hLV hz) p
  · intro c c' hc'
    exact mapCInf_of_lrstChartRegion_cover c c' A.dom A.dom_open hcov
      fun α => G.joint_metric α c c' hc'
  · intro c c' hc'
    exact mapCInf_of_lrstChartRegion_cover c c' A.dom A.dom_open hcov
      fun α => G.time_vector α c c' hc'
  · intro c c' hc'
    have h := mapCInf_of_lrstChartRegion₀_cover c c'
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => q) continuous_id A.dom A.dom_open hcov
      (fun α => by simpa only [ofPred_mem_eq] using G.density_joint α c c' hc')
    simpa only [ofPred_mem_eq] using h
  · intro K hK hKS ε hε
    have : T2Space K :=
      t2Space_of_subset_prod fun z hz => ⟨hSR (hKS z hz).1, hSR (hKS z hz).2.1⟩
    refine eventually_forall_of_compact_pieces hK
      (fun p : A.ι × A.ι => A.dom p.1 ×ˢ A.dom p.2)
      (fun p => ((A.dom_open p.1).prod (A.dom_open p.2)).preimage continuous_subtype_val) ?_ ?_
    · intro z hz
      obtain ⟨α, hα⟩ := mem_iUnion.1 (hcov (hKS z hz).1)
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcov (hKS z hz).2.1)
      exact mem_iUnion.2 ⟨(α, β), hα, hβ⟩
    · rintro ⟨α, β⟩ L hL hLV hLK
      exact G.kernel_pairs α β L hL
        (fun z hz => ⟨(hLV hz).1, (hLV hz).2, (hKS z (hLK hz)).2.2⟩) ε hε

/-- **The gluing step over its child** (centre-of-mass gluing with local fields). -/
theorem limitRowGlueAssembly_of_children (hglued : LimitRowGlueLocalGluedStatement.{u} E) :
    LimitRowGlueAssemblyStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  obtain ⟨G⟩ := hglued Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  exact ⟨limitRowGlueEventual_of_glued hZ.2.1 hS hI hIn hcompat A G⟩

end RicciFlow.Bamler.Structure
