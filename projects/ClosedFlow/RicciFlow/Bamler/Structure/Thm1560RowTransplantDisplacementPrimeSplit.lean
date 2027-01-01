/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantFamilyConvergenceChildrenPrime
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren

/-! # Theorem 15.60, (F3′): the displacement of the row slices, split into two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5470–5507 (the transplants `u ∘ Ψ_{k,h}⁻¹ → u ∘ Ψ_{k,s₀}⁻¹` and the bounded image
volume).

`Thm1560RowTransplantDisplacementStatement'` (F3′) is proved here over two generic children about
one chart `α` of local charts `A : LimitRowLocalChartsAlong`, a regular chart `c`, a compact
`K ⊆ c.Carrier` and a window `[t₀, t₁]` of interior chart times with `c(K × [t₀, t₁]) ⊆ W_α`:

* `Thm1560LocalChartsDisplacementStatement` (D): for every open `O` containing the diagonal of
  `K`, for large `k`, every `q ∈ K` and window times `t, t'` have some `q'` with `(q, q') ∈ O`
  and `Ψ_{k,t'}(q') = Ψ_{k,t}(q)`, `Ψ_{k,t} = ψ^α_k c(·, t)` (`thm1560RowSliceMap`). The chained
  worldline steps `LimitRowLocalChartsAlong.worldlineStep` over a finite chart-ball cover.
* `Thm1560LocalChartsSliceVolumeStatement` (S): `vol_{g_k(T_k + t)} Ψ_{k,t}(K) ≤ V` for large `k`
  and all window times `t` (the area formula and `joint_metric`).

The assembly: (i), (ii) are the generic `thm1560Transplant_abs_sub_le_of_displacement` applied
with `O = {(q, q') : q' ∈ U, |u q - u q'| < ε}`, `U` an open tube about `L` on which every window
slice is injective (`A.eventually_injOn`); (iii) is (D) with `O = univ × interior L'` and (S) on a
compact `L' ⊇ L` inside the tube: `Ψ_{k,σ+τ}(L) ⊆ Ψ_{k,σ'+τ}(L')`. The dimension `c.dim = dim E`
is `limitRow_chart_dim_eq`, at an interior chart time `< 0`.

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (D): the uniform displacement of the slices of one local chart.** For local charts
`A`, a chart index `α`, a regular chart `c` with `c.dim = dim E` (when `K ≠ ∅`), a compact
`K ⊆ c.Carrier` and a window `[t₀, t₁]` of interior chart times with `c(K × [t₀, t₁]) ⊆ W_α`:
for every open `O ⊆ c.Carrier × c.Carrier` containing the diagonal of `K`, for large `k`, every
`q ∈ K` and window times `t, t'` have some `q'` with `(q, q') ∈ O` and `Ψ_{k,t'}(q') = Ψ_{k,t}(q)`.

*Why true.* `time_vector` (`ψ^*∂_t → ∂_t`) gives a field `X_k → 0` with `dΨ_k(1, X_k) = 0` on
chart balls (`LimitRowLocalChartsAlong.chartField`); its integral curves move `Ψ_k`-fibres in
time by `O(δ)` in space (`LimitRowLocalChartsAlong.worldlineStep`); finitely many steps, over a
finite cover of the compact `K × [t₀, t₁] ⊆ W_α`, give total displacement `→ 0` uniformly. -/
def Thm1560LocalChartsDisplacementStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) (K : Set c.Carrier) (t₀ t₁ : ℝ), IsCompact K →
    (K.Nonempty → c.dim = Module.finrank ℝ E) →
    (∀ t ∈ Icc t₀ t₁, t ∈ interior c.times) →
    (∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α) →
    ∀ O : Set (c.Carrier × c.Carrier), IsOpen O → (∀ q ∈ K, (q, q) ∈ O) →
    ∀ᶠ k in atTop, ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, ∀ q ∈ K, ∃ q' : c.Carrier, (q, q') ∈ O ∧
      thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t' q' =
        thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t q

variable (E) in
/-- **Child (S): the image volume of the slices of one local chart.** In the situation of (D), with
`t₀ < t₁`, there is `V` with `vol_{g_k(T_k + t)} Ψ_{k,t}(K) ≤ V` for large `k` and all window
times `t`.

*Why true.* By `joint_metric`, `(Ψ_{k,t})^* g_k(T_k + t) ≤ 4 g^∞_t` on `K` uniformly in the window
for large `k`, so the area formula (`lintegral_image_compact_eq`) bounds the volume of the image
by `2^n vol_{g^∞_t}(K)`, bounded on the compact window. -/
def Thm1560LocalChartsSliceVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) (K : Set c.Carrier) (t₀ t₁ : ℝ), IsCompact K →
    t₀ < t₁ →
    (K.Nonempty → c.dim = Module.finrank ℝ E) →
    (∀ t ∈ Icc t₀ t₁, t ∈ interior c.times) →
    (∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α) →
    ∃ V : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc t₀ t₁,
      sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' K) ≤ ENNReal.ofReal V

/-! ## Generic glue -/

/-- **Transplants through two maps related by small displacements.** If `m₁`, `m₂` are injective
on `U ⊇ S`, `w` vanishes off `S`, and every point of `S` is moved by each map onto the image of a
point of `U` under the other with `w` changing by at most `ε`, the transplants differ by at most
`ε` everywhere. -/
theorem thm1560Transplant_abs_sub_le_of_displacement {N P : Type*} {m₁ m₂ : N → P}
    {U S : Set N} {w : N → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h₁ : InjOn m₁ U) (h₂ : InjOn m₂ U)
    (hSU : S ⊆ U) (hw0 : ∀ q ∉ S, w q = 0)
    (h12 : ∀ q ∈ S, ∃ q' ∈ U, m₂ q' = m₁ q ∧ |w q - w q'| ≤ ε)
    (h21 : ∀ q ∈ S, ∃ q' ∈ U, m₁ q' = m₂ q ∧ |w q - w q'| ≤ ε) (x : P) :
    |thm1550Transplant m₁ S w x - thm1550Transplant m₂ S w x| ≤ ε := by
  by_cases hx₁ : x ∈ m₁ '' S
  · obtain ⟨q, hq, rfl⟩ := hx₁
    obtain ⟨q', hq'U, hq'm, hq'w⟩ := h12 q hq
    rw [thm1550Transplant_apply_of_injOn h₁ hSU hw0 (hSU hq), ← hq'm,
      thm1550Transplant_apply_of_injOn h₂ hSU hw0 hq'U]
    exact hq'w
  · by_cases hx₂ : x ∈ m₂ '' S
    · obtain ⟨q, hq, rfl⟩ := hx₂
      obtain ⟨q', hq'U, hq'm, hq'w⟩ := h21 q hq
      rw [thm1550Transplant_apply_of_injOn h₂ hSU hw0 (hSU hq), ← hq'm,
        thm1550Transplant_apply_of_injOn h₁ hSU hw0 hq'U, abs_sub_comm]
      exact hq'w
    · rw [thm1550Transplant_eq_zero_of_notMem hx₁, thm1550Transplant_eq_zero_of_notMem hx₂,
        sub_zero, abs_zero]
      exact hε

/-- **An open tube about a compact set in a chart window.** If `c(K × [t₀, t₁]) ⊆ D`, `D` open,
`[t₀, t₁] ⊆ I'`, then some open `U ⊇ K` has `c(U × [t₀, t₁]) ⊆ D`. -/
theorem regularChart_exists_open_tube {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    {D : Set F.SpaceTime} (hD : IsOpen D) {K : Set c.Carrier} (hK : IsCompact K) {t₀ t₁ : ℝ}
    (hsub : Icc t₀ t₁ ⊆ c.times)
    (hdom : ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ D) :
    ∃ U : Set c.Carrier, IsOpen U ∧ K ⊆ U ∧
      ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ U, c.toSpaceTime (q, ⟨t, ht⟩) ∈ D := by
  set T : Set c.times := {t | (t : ℝ) ∈ Icc t₀ t₁} with hT
  have hTc : IsCompact T := by
    rw [Subtype.isCompact_iff]
    have : ((↑) : c.times → ℝ) '' T = Icc t₀ t₁ := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro ht
        exact ⟨⟨t, hsub ht⟩, ht, rfl⟩
    rw [this]
    exact isCompact_Icc
  have hG : IsOpen (c.toSpaceTime ⁻¹' D) :=
    hD.preimage c.isOpenEmbedding_toSpaceTime.continuous
  obtain ⟨U, V, hU, -, hKU, hTV, hUV⟩ := generalized_tube_lemma hK hTc hG
    (fun p hp => hdom p.2 hp.2 p.2.2 p.1 hp.1)
  refine ⟨U, hU, hKU, fun t ht htc q hq => ?_⟩
  exact hUV ⟨hq, hTV (show (⟨t, htc⟩ : c.times) ∈ T from ht)⟩

/-- A slice of a map injective on same-time pairs of `D` is injective where it lands in `D`. -/
theorem thm1560RowSliceMap_injOn {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ}
    {F : MetricFlow.{u} I} (m : F.SpaceTime → X.M) {D : Set F.SpaceTime}
    (hm : ∀ x ∈ D, ∀ y ∈ D, (x.time : ℝ) = y.time → m x = m y → x = y) (c : F.RegularChart)
    {t : ℝ} (ht : t ∈ c.times) {U : Set c.Carrier}
    (hU : ∀ q ∈ U, c.toSpaceTime (q, ⟨t, ht⟩) ∈ D) : InjOn (thm1560RowSliceMap X m c t) U := by
  intro q₁ hq₁ q₂ hq₂ heq
  rw [thm1560RowSliceMap_of_mem X m c ht, thm1560RowSliceMap_of_mem X m c ht] at heq
  exact congrArg Prod.fst (c.injective_toSpaceTime (hm _ (hU q₁ hq₁) _ (hU q₂ hq₂) rfl heq))

/-- **(i), (ii) for one chart, over (D).** In the situation of (D), for a continuous `u` with
`supp u ⊆ K`, window times `t, t'` and `ε > 0`, for large `k` the transplants of `u` through
`Ψ_{k,t}` and `Ψ_{k,t'}` differ by at most `ε` everywhere. -/
theorem thm1560LocalCharts_transplant_close (hD : Thm1560LocalChartsDisplacementStatement.{u} E)
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {K : Set c.Carrier} {t₀ t₁ : ℝ} (hK : IsCompact K)
    (hd : K.Nonempty → c.dim = Module.finrank ℝ E)
    (hint : ∀ t ∈ Icc t₀ t₁, t ∈ interior c.times)
    (hdom : ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α)
    {u : c.Carrier → ℝ} (hu : Continuous u) (huK : tsupport u ⊆ K) {t t' : ℝ}
    (ht : t ∈ Icc t₀ t₁) (ht' : t' ∈ Icc t₀ t₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x,
      |thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t) (tsupport u) u x -
        thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t')
          (tsupport u) u x| ≤ ε := by
  have hsub : Icc t₀ t₁ ⊆ c.times := fun s hs => interior_subset (hint s hs)
  obtain ⟨U, hUo, hKU, hUdom⟩ := regularChart_exists_open_tube c (A.dom_open α) hK hsub hdom
  set O : Set (c.Carrier × c.Carrier) := {p | p.2 ∈ U ∧ |u p.1 - u p.2| < ε} with hOdef
  have hO : IsOpen O := (hUo.preimage continuous_snd).inter
    (isOpen_lt (continuous_abs.comp ((hu.comp continuous_fst).sub (hu.comp continuous_snd)))
      continuous_const)
  have hdiag : ∀ q ∈ K, (q, q) ∈ O := fun q hq => ⟨hKU hq, by simpa using hε⟩
  filter_upwards [hD Y Z φ R C M a hI hIn hcompat hR κ A α c K t₀ t₁ hK hd hint hdom O hO hdiag,
    A.eventually_injOn α] with k hk hinj x
  refine thm1560Transplant_abs_sub_le_of_displacement hε.le
    (thm1560RowSliceMap_injOn _ _ hinj c (hsub ht) fun q hq => hUdom t ht _ q hq)
    (thm1560RowSliceMap_injOn _ _ hinj c (hsub ht') fun q hq => hUdom t' ht' _ q hq)
    (huK.trans hKU) (fun q hq => image_eq_zero_of_notMem_tsupport hq) ?_ ?_ x
  · intro q hq
    obtain ⟨q', ⟨hq'U, hq'u⟩, hm⟩ := hk t ht t' ht' q (huK hq)
    exact ⟨q', hq'U, hm, hq'u.le⟩
  · intro q hq
    obtain ⟨q', ⟨hq'U, hq'u⟩, hm⟩ := hk t' ht' t ht q (huK hq)
    exact ⟨q', hq'U, hm, hq'u.le⟩

/-- Interior chart times of the limit are negative. -/
theorem lt_zero_of_mem_interior_times {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (c : R.flow.RegularChart) {t : ℝ} (ht : t ∈ interior c.times) : t < 0 := by
  have h1 : interior c.times ⊆ interior (Iic (0 : ℝ)) :=
    interior_mono (c.times_subset.trans R.subset)
  rw [interior_Iic] at h1
  exact h1 ht

/-! ## The assembly -/

/-- **(F3′) over (D) and (S).** -/
theorem thm1560RowTransplantDisplacement'_of_children
    (hD : Thm1560LocalChartsDisplacementStatement.{u} E)
    (hS : Thm1560LocalChartsSliceVolumeStatement.{u} E) :
    Thm1560RowTransplantDisplacementStatement'.{u} E := by
  intro _ Y Z htol _ φ R C hZ a M _ _ hI hIn hcompat κ _ A _ α β c₁ c₀ s₁ s₀ _ v hv hvc L δ hL hδ
    hwin hdomα hdomβ
  -- the dimensions
  have hd₁ : ∀ K : Set c₁.Carrier, K.Nonempty → c₁.dim = Module.finrank ℝ E := by
    rintro K ⟨q, -⟩
    have hsi := (hwin s₀ ⟨by linarith, by linarith⟩).2
    exact limitRow_chart_dim_eq htol hZ c₁ q (interior_subset hsi) hsi
      (lt_zero_of_mem_interior_times c₁ hsi)
  have hd₀ : ∀ K : Set c₀.Carrier, K.Nonempty → c₀.dim = Module.finrank ℝ E := by
    rintro K ⟨q, -⟩
    have hsi := (hwin s₀ ⟨by linarith, by linarith⟩).1
    exact limitRow_chart_dim_eq htol hZ c₀ q (interior_subset hsi) hsi
      (lt_zero_of_mem_interior_times c₀ hsi)
  -- the shifted window of `c₁`
  have hint₁ : ∀ t ∈ Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)), t ∈ interior c₁.times := by
    intro t ht
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ + (s₁ - s₀) = t :=
      ⟨t - (s₁ - s₀), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    exact (hwin σ hσ).2
  have hdom₁ : ∀ t ∈ Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)), ∀ ht : t ∈ c₁.times,
      ∀ q ∈ L, c₁.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α := by
    intro t ht htc q hq
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ + (s₁ - s₀) = t :=
      ⟨t - (s₁ - s₀), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    exact hdomα σ hσ htc q hq
  have hint₀ : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), t ∈ interior c₀.times := fun t ht => (hwin t ht).1
  have hmem₁ : ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
      σ + (s₁ - s₀) ∈ Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨fun h hh => ⟨?_, ?_⟩, ?_⟩
  · -- (i)
    intro u hu _ huL ε hε
    exact thm1560LocalCharts_transplant_close hD A α c₁ hL (hd₁ L) hint₁ hdom₁ hu huL
      (hmem₁ h (Ioo_subset_Icc_self hh)) (hmem₁ s₀ hs₀) hε
  · -- (ii)
    intro ε hε
    exact thm1560LocalCharts_transplant_close hD A β c₀ hvc.isCompact
      (hd₀ _) hint₀ hdomβ hv.continuous subset_rfl (Ioo_subset_Icc_self hh) hs₀ hε
  · -- (iii)
    have hsub : Icc (s₀ - δ + (s₁ - s₀)) (s₀ + δ + (s₁ - s₀)) ⊆ c₁.times :=
      fun s hs => interior_subset (hint₁ s hs)
    obtain ⟨U, hUo, hLU, hUdom⟩ :=
      regularChart_exists_open_tube c₁ (A.dom_open α) hL hsub hdom₁
    have : LocallyCompactSpace c₁.Carrier :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡 c₁.dim)
    obtain ⟨L', hL'c, hLL', hL'U⟩ := exists_compact_between hL hUo hLU
    obtain ⟨V, hV⟩ := hS Y Z φ R C M a hI hIn hcompat hZ.2.1 κ A α c₁ L' _ _ hL'c (by linarith)
      (hd₁ L')
      hint₁ fun t ht htc q hq => hUdom t ht htc q (hL'U hq)
    have hDk := hD Y Z φ R C M a hI hIn hcompat hZ.2.1 κ A α c₁ L _ _ hL (hd₁ L) hint₁ hdom₁
      (univ ×ˢ interior L') (isOpen_univ.prod isOpen_interior) fun q hq => ⟨trivial, hLL' hq⟩
    refine ⟨V, ?_⟩
    filter_upwards [hDk, hV] with k hk hVk σ hσ σ' hσ'
    have himg : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' L ⊆
        thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ' + (s₁ - s₀)) '' L' := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', hm⟩ := hk _ (hmem₁ σ hσ) _ (hmem₁ σ' hσ') q hq
      exact ⟨q', interior_subset hq'.2, hm⟩
    calc sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ' + (s₁ - s₀))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' L)
        ≤ sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ' + (s₁ - s₀))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ' + (s₁ - s₀)) '' L') :=
          measure_mono himg
      _ ≤ ENNReal.ofReal V := by
          rw [add_assoc]
          exact hVk _ (hmem₁ σ' hσ')

end RicciFlow.Bamler.Structure
