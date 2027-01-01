/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciFlatKernelProof

/-! # Theorem 15.60, first step: the Ricci energy detects `Ric_∞ ≠ 0`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), first sentence of the proof ("the vanishing of `Ric` follows … from
(`eq_intint_Ric_to_0`)"), with the glued maps `ψ_k` of Bamler II, Theorem 9.31
(`LimitRowSpacetimeMapsAlong'`).

The frozen child `Thm1560RicciEnergyDetectsStatement E` (`Thm1560RicciFlatKernelProof.lean`)
is reduced here to two smaller children about one family of glued maps:

* `Thm1560RicciFloorStatement E`: near a point `x = c(p, s)` of `ℛ*` with `Ric_∞(x) ≠ 0`,
  `|Ric_{g_k(T_k + σ)}|² ∘ ψ_k ≥ m > 0` uniformly on a neighbourhood `U × [s - η, s + η]`,
  for large `k` (joint `C²` convergence `joint_metric` and naturality of `Ric`);
* `Thm1560SliceVolumeFloorStatement E`: for a compact `B` with nonempty interior and a time
  interval `[s - η, s + η]` of interior chart times with `c(B × [s - η, s + η]) ⊆ ℛ*`, the
  `g_k(T_k + σ)`-volumes of the images `ψ_k(c(B × {σ}))` are bounded below uniformly in `σ`,
  for large `k` (`joint_metric` at order `1`, `injOn`, `dim_eq`).

Proved here, with no new hypothesis:

* `exists_compact_box_limitRowStar`: a compact chart box `B × [s - η, s + η]` around `x`,
  inside any given neighbourhood, of interior chart times `< 0`, mapped into `ℛ*`;
* `eventually_kernel_floor_box`: the conjugate kernel floor on that box (`density_lower`);
* `eventually_box_subset_domain`: the box eventually lies in the domain `U_k` of `ψ_k`;
* `measurableSet_image_slice`: the slice images `ψ_k(c(B × {σ}))` are compact, hence Borel;
* the headline `thm1560RicciEnergyDetects_of_floors`: on `[t₁, t₂] = [s - η, s + η]`,
  `∫∫ |Ric|² dν dt ≥ 2η · m · c₀ · v` for large `k`.

## Faithfulness

* The energy `thm1560RicciEnergyOn` integrates over `t ∈ [T + t₁, T + t₂]` (Lebesgue) the
  lower integral of `|Ric_{g(t)}|²` against `ν_{p,T;t}`; for `t ≠ T` this is the density
  `K(p, T; ·, t)` against the `g(t)`-volume, which is how the kernel floor enters. Here
  `t₁ = s - η < t₂ = s + η < 0`, so every `t` in the interval is `≠ T`.
* `δ` does not depend on `k`: it is `2η · m · c₀ · v` with all four factors chosen before
  the `eventually`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (uniform Ricci floor near a point of `ℛ*` with `Ric_∞ ≠ 0`).** Source: proof of
Theorem 15.60, first sentence, with Bamler II, Theorem 9.31 (`Thm_smooth_convergence`).
*Why true:* let `x = c(p, s) ∈ ℛ*` with `Ric_∞(x) ≠ 0`. Some domain `U_k` of `ψ_k` is an open
neighbourhood of `x` inside `ℛ*`, so a compact chart box `B' × [s - η', s + η']` around
`(p, s)` (read in one atlas chart `c'` of `c.Carrier`) lies in `ℛ*`, at interior chart times.
On it, `joint_metric` gives `C²` convergence of the coordinate Gram matrices of
`ψ_k^* g_k(T_k + σ)` to those of `g^∞_σ`, uniformly in `(σ, z)`; by
`ricciTensor_mfderiv_eq_jetRicci` (`dim_eq`, and injectivity of `dψ_k` for large `k`) the
components of `Ric_{g_k(T_k + σ)}` at `ψ_k(c(y, σ))` in the frame `dψ_k(∂_l)` are the jet
expression `jetRicci` of the pulled back Gram matrix, which is continuous at the
non-degenerate limit jet. Hence `|Ric_{g_k}|² ∘ ψ_k → |Ric_∞|²` uniformly on the box. Since
`|Ric_∞|²` is continuous in `(y, σ)` (the chart flow is smooth) and positive at `(p, s)`, it is
`≥ 2m > 0` on a smaller box `U × [s - η, s + η]`, and the row values are `≥ m` there for large
`k`. -/
def Thm1560RicciFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        metricRicciAt (c.metric s) p ≠ 0 →
        ∃ U ∈ 𝓝 p, ∃ η : ℝ, 0 < η ∧ ∃ m : ℝ, 0 < m ∧ ∀ᶠ k in atTop,
          ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η → ∀ y ∈ U,
            m ≤ normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
              (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) 2
              (metricRicciAt ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))))

variable (E) in
/-- **Child (uniform volume floor of the slice images).** Source: proof of Theorem 15.60,
first sentence (the measure of the region where `|Ric|²` is bounded below), with Bamler II,
Theorem 9.31. *Why true:* by `exhausts` the compact box `c(B × [s - η, s + η]) ⊆ ℛ*` lies in
`U_k` for large `k`, where `ψ_k` is smooth (`slice_smooth`) and injective on each slice
(`injOn`). Covering `B` by finitely many compact pieces inside atlas charts `c'`,
`joint_metric` at order `0` gives `ψ_k^* g_k(T_k + σ) ≥ ½ g^∞_σ` as forms on these pieces,
uniformly in `σ`, for large `k`; with `dim_eq` (`c.dim = dim E`) and the change of variables
for the injective smooth maps `ψ_k(c(·, σ))`, `vol_{g_k(T_k + σ)}(ψ_k(c(B × {σ}))) ≥
2^{-n/2} vol_{g^∞_σ}(B)`. The limit volumes are bounded below uniformly in
`σ ∈ [s - η, s + η]`: `B` contains a nonempty open set, on which the Riemannian density of
`g^∞_σ` is positive and continuous in `(σ, y)`. -/
def Thm1560SliceVolumeFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart) (s η : ℝ), 0 < η → Icc (s - η) (s + η) ⊆ interior c.times →
      ∀ B : Set c.Carrier, IsCompact B → (interior B).Nonempty →
        (∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η → ∀ y ∈ B,
          c.toSpaceTime (y, ⟨σ, hσ⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∃ v : ℝ≥0∞, 0 < v ∧ ∀ᶠ k in atTop,
          ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η →
            v ≤ RicciFlow.Analysis.Heat.Evolving.sliceVolume
              (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)
              (D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B))

/-! ## Proved lemmas -/

section Lemmas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}

/-- The chart box `c(B × [s - η, s + η])` as a set of space-time points. -/
def chartBox (c : R.flow.RegularChart) (B : Set c.Carrier) (s η : ℝ) : Set R.flow.SpaceTime :=
  c.toSpaceTime '' (B ×ˢ {τ : c.times | |(τ : ℝ) - s| ≤ η})

omit [NeZero (Module.finrank ℝ E)] in
/-- A chart box over a compact set and a closed interval of chart times is compact. -/
theorem isCompact_chartBox (c : R.flow.RegularChart) {B : Set c.Carrier} (hB : IsCompact B)
    {s η : ℝ} (hJ : Icc (s - η) (s + η) ⊆ c.times) : IsCompact (chartBox c B s η) := by
  have hT : IsCompact {τ : c.times | |(τ : ℝ) - s| ≤ η} := by
    rw [Subtype.isCompact_iff]
    have h : (Subtype.val '' {τ : c.times | |(τ : ℝ) - s| ≤ η}) = Icc (s - η) (s + η) := by
      ext t
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have hτ' : |(τ : ℝ) - s| ≤ η := hτ
        rw [abs_le] at hτ'
        exact ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
      · intro ht
        have h1 : |t - s| ≤ η := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨⟨t, hJ ht⟩, h1, rfl⟩
    rw [h]
    exact isCompact_Icc
  exact (hB.prod hT).image c.isOpenEmbedding_toSpaceTime.continuous

omit [NeZero (Module.finrank ℝ E)] in
/-- Chart points over `B` at times `σ` with `|σ - s| ≤ η` lie in the chart box. -/
theorem mem_chartBox (c : R.flow.RegularChart) {B : Set c.Carrier} {s η σ : ℝ}
    (hσ : σ ∈ c.times) (hση : |σ - s| ≤ η) {y : c.Carrier} (hy : y ∈ B) :
    c.toSpaceTime (y, ⟨σ, hσ⟩) ∈ chartBox c B s η :=
  ⟨(y, ⟨σ, hσ⟩), ⟨hy, hση⟩, rfl⟩

/-- **A compact chart box around `x = c(p, s) ∈ ℛ*`.** Inside any neighbourhood `U` of `p`
and for any `η₀ > 0` there are a compact neighbourhood `B ⊆ U` of `p` and `0 < η ≤ η₀` with
`[s - η, s + η]` interior chart times `< 0` and `c(B × [s - η, s + η]) ⊆ ℛ*`: some domain `U_k`
is an open neighbourhood of `x` inside `ℛ*` (`exhausts`, `domain_open`, `domain_subset`). -/
theorem exists_compact_box_limitRowStar
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ interior c.times) (p : c.Carrier)
    (hx : c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {U : Set c.Carrier} (hU : U ∈ 𝓝 p) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ B : Set c.Carrier, IsCompact B ∧ B ∈ 𝓝 p ∧ B ⊆ U ∧ ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      s + η < 0 ∧ Icc (s - η) (s + η) ⊆ interior c.times ∧
      chartBox c B s η ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
  have hs0 : s < 0 := by
    obtain ⟨hsw, -⟩ := hx
    simpa only [RegularChart.toSpaceTime_time] using hsw.2
  obtain ⟨k, hk⟩ := (D.exhausts {c.toSpaceTime (p, ⟨s, interior_subset hs⟩)}
    isCompact_singleton (singleton_subset_iff.2 hx)).exists
  have hxk := hk (mem_singleton _)
  have hO : c.toSpaceTime ⁻¹' D.domain k ∈ 𝓝 (p, (⟨s, interior_subset hs⟩ : c.times)) :=
    c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
      ((D.domain_open k).mem_nhds hxk)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨v', hv', hv'v⟩ := (mem_nhds_subtype _ _ _).1 hv
  have hW : v' ∩ interior c.times ∩ Iio 0 ∈ 𝓝 s :=
    inter_mem (inter_mem hv' (isOpen_interior.mem_nhds hs)) (Iio_mem_nhds hs0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨B, hB, hBu, hBc⟩ := local_compact_nhds (inter_mem hu hU)
  refine ⟨B, hBc, hB, fun y hy => (hBu hy).2, min (r / 2) η₀, lt_min (by linarith) hη₀,
    min_le_right _ _, ?_, ?_, ?_⟩
  · have h1 : s + r / 2 ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    have h2 := (hball h1).2
    have h3 : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    simp only [mem_Iio] at h2
    linarith
  · intro t ht
    have hm : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    have : t ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hball this).1.2
  · rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    have hm : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    have hτb : (τ : ℝ) ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      have hτ' : |(τ : ℝ) - s| ≤ min (r / 2) η₀ := hτ
      exact ⟨by linarith [neg_abs_le ((τ : ℝ) - s)], by linarith [le_abs_self ((τ : ℝ) - s)]⟩
    have hτv : τ ∈ v := hv'v (show (τ : ℝ) ∈ v' from (hball hτb).1.1)
    exact D.domain_subset k (huv ⟨(hBu hy).1, hτv⟩)

/-- The chart box eventually lies in the domains `U_k` (`exhausts`). -/
theorem eventually_box_subset_domain
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η : ℝ} (hJ : Icc (s - η) (s + η) ⊆ c.times)
    (hbox : chartBox c B s η ⊆ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∀ᶠ k in atTop, chartBox c B s η ⊆ D.domain k :=
  D.exhausts _ (isCompact_chartBox c hB hJ) hbox

/-- **The kernel floor on the chart box** (`density_lower` at time shift `0`). -/
theorem eventually_kernel_floor_box
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η : ℝ} (hJ : Icc (s - η) (s + η) ⊆ c.times)
    (hbox : chartBox c B s η ⊆ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η →
      ∀ y ∈ B, c₀ ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
        (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) ((Z (φ (κ k))).T + σ) := by
  obtain ⟨η', hη', c₀, hc₀, hev⟩ := D.density_lower _ (isCompact_chartBox c hB hJ) hbox
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev] with k hk σ hσ hση y hy
  have h := hk 0 ⟨by linarith, hη'.le⟩ _ (mem_chartBox c hσ hση hy)
  simpa only [RegularChart.toSpaceTime_time, add_zero] using h

/-- **The slice images are Borel.** Once the box lies in `U_k`, the map
`y ↦ ψ_k(c(y, σ))` is continuous on `B` (`slice_smooth`), so the image of the compact `B` is
compact in the Hausdorff row manifold, hence closed and Borel. -/
theorem measurableSet_image_slice
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η σ : ℝ} (hσ : σ ∈ c.times) (hση : |σ - s| ≤ η)
    {k : ℕ} (hk : chartBox c B s η ⊆ D.domain k) :
    MeasurableSet (D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B)) := by
  have hcont : ContinuousOn (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) B :=
    (D.slice_smooth c k σ hσ).continuousOn.mono fun y hy => hk (mem_chartBox c hσ hση hy)
  rw [image_image]
  exact (hB.image_of_continuousOn hcont).isClosed.measurableSet

end Lemmas

/-! ## The headline -/

/-- **Theorem 15.60, first step (the Ricci energy detects `Ric_∞ ≠ 0`), over the two floor
children.** Take the Ricci floor `m` on `U × [s - η_R, s + η_R]`, a compact box
`B × [s - η, s + η] ⊆ ℛ*` with `B ⊆ U`, `η ≤ η_R`, `s + η < 0`, the volume floor `v` of the
slice images `A_{k,σ} = ψ_k(c(B × {σ}))` and the kernel floor `c₀` on the box. For
`t = T_k + σ` with `|σ - s| ≤ η` (so `t ≠ T_k`),
`∫ |Ric|² dν_{p,T;t} ≥ m · ν_{p,T;t}(A_{k,σ}) ≥ m · c₀ · vol_{g_k(t)}(A_{k,σ}) ≥ m c₀ v`,
and integrating over `t ∈ [T_k + s - η, T_k + s + η]` gives `δ = m c₀ v · 2η`. -/
theorem thm1560RicciEnergyDetects_of_floors (hfloor : Thm1560RicciFloorStatement.{u} E)
    (hvol : Thm1560SliceVolumeFloorStatement.{u} E) :
    Thm1560RicciEnergyDetectsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c s hs p hx hne
  obtain ⟨U, hU, ηR, hηR, m, hm, hevR⟩ :=
    hfloor Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c s hs p hx hne
  obtain ⟨B, hBc, hBp, hBU, η, hη, hηη, hs0, hJ, hbox⟩ :=
    exists_compact_box_limitRowStar D c hs p hx hU hηR
  have hJ' : Icc (s - η) (s + η) ⊆ c.times := hJ.trans interior_subset
  have hBint : (interior B).Nonempty := ⟨p, mem_interior_iff_mem_nhds.2 hBp⟩
  obtain ⟨v, hv, hevV⟩ := hvol Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c s η hη hJ
    B hBc hBint fun σ hσ hση y hy => hbox (mem_chartBox c hσ hση hy)
  obtain ⟨c₀, hc₀, hevK⟩ := eventually_kernel_floor_box D c hBc hJ' hbox
  have hevD := eventually_box_subset_domain D c hBc hJ' hbox
  set δ₀ : ℝ≥0∞ := ENNReal.ofReal m * (ENNReal.ofReal c₀ * v) with hδ₀
  have hδ₀0 : δ₀ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hm).ne' (mul_ne_zero (ENNReal.ofReal_pos.2 hc₀).ne' hv.ne')
  refine ⟨s - η, s + η, hs0, δ₀ * ENNReal.ofReal (2 * η),
    pos_iff_ne_zero.2 (mul_ne_zero hδ₀0 (ENNReal.ofReal_pos.2 (by linarith)).ne'), ?_⟩
  filter_upwards [hevR, hevV, hevK, hevD] with k hkR hkV hkK hkD
  set X := Z (φ (κ k)) with hX
  -- the pointwise lower bound on each slice
  have hslice : ∀ σ : ℝ, |σ - s| ≤ η → δ₀ ≤
      ∫⁻ x, ENNReal.ofReal (normSq0S (X.S.base.metric (X.T + σ)) x 2
        (metricRicciAt (X.S.base.metric (X.T + σ)) x))
        ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) := by
    intro σ hση
    have hσ : σ ∈ c.times :=
      hJ' ⟨by linarith [neg_abs_le (σ - s)], by linarith [le_abs_self (σ - s)]⟩
    have hσ0 : σ < 0 := by linarith [le_abs_self (σ - s)]
    set A := D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B) with hA
    have hAm : MeasurableSet A := measurableSet_image_slice D c hBc hσ hση hkD
    have hne' : X.T + σ ≠ X.T := by linarith
    set μ := RicciFlow.Analysis.Heat.Evolving.sliceVolume X.S.base.metric (X.T + σ) with hμ
    have hν : conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) =
        μ.withDensity
          (fun y => ENNReal.ofReal (X.K X.p X.T y (X.T + σ))) := by
      simp only [conjugateKernelMeasure, hne', ↓reduceIte, hμ]
    have hνA : ENNReal.ofReal c₀ * v ≤
        conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) A := by
      rw [hν, withDensity_apply _ hAm]
      calc ENNReal.ofReal c₀ * v
          ≤ ENNReal.ofReal c₀ * μ A := by
            gcongr
            exact hkV σ hσ hση
        _ = ∫⁻ _x in A, ENNReal.ofReal c₀ ∂μ :=
            (setLIntegral_const A _).symm
        _ ≤ ∫⁻ y in A, ENNReal.ofReal (X.K X.p X.T y (X.T + σ)) ∂μ := by
            refine setLIntegral_mono' hAm ?_
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ENNReal.ofReal_le_ofReal (hkK σ hσ hση y hy)
    calc δ₀ ≤ ENNReal.ofReal m *
          conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) A := by
          rw [hδ₀]
          gcongr
      _ = ∫⁻ _x in A, ENNReal.ofReal m
            ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (normSq0S (X.S.base.metric (X.T + σ)) x 2
            (metricRicciAt (X.S.base.metric (X.T + σ)) x))
            ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) := by
          refine setLIntegral_mono' hAm ?_
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ENNReal.ofReal_le_ofReal (hkR σ hσ (hση.trans hηη) y (hBU hy))
      _ ≤ _ := setLIntegral_le_lintegral A _
  -- integrate over the time interval
  unfold thm1560RicciEnergyOn
  calc δ₀ * ENNReal.ofReal (2 * η)
      = ∫⁻ _t in Icc (X.T + (s - η)) (X.T + (s + η)), δ₀ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 2
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Icc ?_
        intro t ht
        obtain ⟨σ, rfl⟩ : ∃ σ, t = X.T + σ := ⟨t - X.T, by ring⟩
        exact hslice σ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end RicciFlow.Bamler.Structure
