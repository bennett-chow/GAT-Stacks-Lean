/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition

/-!
# Theorem 9.12's uniqueness sentence: the slice part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal Theorem
9.12 (TeX l.4969–4990). Its closing sentence (l.4989) says that (a)–(c) determine the smooth
structure on `R`, `∂_𝔱` and `g`. This module proves what (b) (l.4975–4976) determines on its own:
the smooth structure of each slice `R_s` and the metric `g_s` (scout S-912U, route F, lane U1).

Headline: `RicciFlowSpacetime.exists_sliceTransition_regularChart_isometry`, for structures on
`R` with the flow's time function and (b) read chart-wise as Definition 9.11 (3) (l.4957). The
core lemmas adapt `RegularChart.exists_sliceTransition`, the dimension lemmas and
`RegularChart.exists_sliceTransition_isometry` (module `SliceTransition`) to two families of slice
maps with only fields (2) and (3) of a regular chart, so one proof serves both orders.

Labels: P (theorems), D (`SpacetimeChart.retime`, `SpacetimeChart.regularPartSlice`). Only the
slice part of the closing sentence: `∂_𝔱` and the spacetime smooth structure need (c), lane U2
(R-MS's translated chart satisfies (a), (b) with another `∂_𝔱`). The sentence stays O until U2.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A space-time point rebuilt from a time equal to its own and its cast slice point (plumbing for
journal Theorem 9.12's closing sentence, TeX l.4989; S-912U's `mk_cast_point`). -/
theorem SpaceTime.mk_cast_point (x : F.SpaceTime) {t : I} (h : x.time = t) :
    (⟨t, cast (congrArg F.Slice h) x.point⟩ : F.SpaceTime) = x := by
  cases x
  subst h
  rfl

/-- **A product chart read with an equal time function** (D; plumbing for journal Theorem 9.12's
closing sentence, TeX l.4989, S-912U): `𝔱(κ(y, s)) = s` transported along `τ' = τ`. Lane U2
compares competing charts with the library's through it. -/
def _root_.RicciFlow.Geometry.SpacetimeChart.retime {𝓜 : Type u} [TopologicalSpace 𝓜]
    {τ τ' : 𝓜 → ℝ} (κ : SpacetimeChart I 𝓜 τ) (h : ∀ x, τ' x = τ x) : SpacetimeChart I 𝓜 τ' :=
  { κ with time_toFun := fun p => (h _).trans (κ.time_toFun p) }

variable {τ : F.regularPart → ℝ}

/-- **The slice map `κ_s : M' → X_s` of a product chart of `R`** (D) whose time function is the
flow's (`hτ`): the slice point of `κ(y, s)`, cast along `𝔱(κ(y, s)) = s` as in
`SliceManifold.toSlice`. Journal Theorem 9.12(b) (TeX l.4975–4976) is read chart-wise through it,
as Definition 9.11 (3) (l.4957) reads regular charts; S-912U's `chartSlice`, renamed. -/
def _root_.RicciFlow.Geometry.SpacetimeChart.regularPartSlice
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (s : κ.times) (y : κ.Carrier) : F.Slice ⟨s, κ.times_subset s.2⟩ :=
  cast (congrArg F.Slice (Subtype.ext ((hτ _).symm.trans (κ.time_toFun (y, s))) :
      ((κ (y, s) : F.regularPart) : F.SpaceTime).time = ⟨s, κ.times_subset s.2⟩))
    ((κ (y, s) : F.regularPart) : F.SpaceTime).point

/-- The chart point rebuilt from its time and its slice point is the chart point (plumbing for
journal Theorem 9.12's closing sentence, TeX l.4989; S-912U's `mk_chartSlice`). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.mk_regularPartSlice
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (p : κ.Carrier × κ.times) :
    (⟨⟨p.2, κ.times_subset p.2.2⟩, κ.regularPartSlice hτ p.2 p.1⟩ : F.SpaceTime) =
      ((κ p : F.regularPart) : F.SpaceTime) :=
  SpaceTime.mk_cast_point _ (Subtype.ext ((hτ _).symm.trans (κ.time_toFun (p.1, p.2))))

/-- **Field (2) of journal Definition 9.11 (TeX l.4955–4956) for a product chart of `R`**:
`(y, s) ↦ (s, κ_s(y))` is an open embedding into space-time with its natural topology, as `R` is
open (plumbing for Theorem 9.12's closing sentence, l.4989; S-912U). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.isOpenEmbedding_regularPartSlice
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ)) :
    IsOpenEmbedding fun p : κ.Carrier × κ.times =>
      (⟨⟨p.2, κ.times_subset p.2.2⟩, κ.regularPartSlice hτ p.2 p.1⟩ : F.SpaceTime) := by
  rw [show (fun p : κ.Carrier × κ.times =>
      (⟨⟨p.2, κ.times_subset p.2.2⟩, κ.regularPartSlice hτ p.2 p.1⟩ : F.SpaceTime)) =
        Subtype.val ∘ κ from funext (κ.mk_regularPartSlice hτ)]
  exact (isOpen_regularPart F).isOpenEmbedding_subtypeVal.comp κ.isOpenEmbedding

/-- A space-time equation for a chart point is an equation of slice points (plumbing for journal
Theorem 9.12's closing sentence, TeX l.4989; S-912U). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.regularPartSlice_eq_of_coe_eq
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    {p : κ.Carrier × κ.times} {w : F.Slice ⟨p.2, κ.times_subset p.2.2⟩}
    (h : ((κ p : F.regularPart) : F.SpaceTime) = ⟨⟨p.2, κ.times_subset p.2.2⟩, w⟩) :
    κ.regularPartSlice hτ p.2 p.1 = w := by
  simpa only [SpaceTime.mk.injEq, heq_eq_eq, true_and] using (κ.mk_regularPartSlice hτ p).trans h

/-- The slice maps of a restricted regular chart are the chart's (journal Definition 9.11 and
Theorem 9.12, TeX l.4951–4989; S-912U's `chartSlice_toRegularPartChart`). -/
theorem RegularChart.regularPartSlice_toRegularPartChart (φ : F.RegularChart)
    (s : φ.toRegularPartChart.times) (y : φ.Carrier) :
    φ.toRegularPartChart.regularPartSlice (fun _ => rfl) s y = φ.slice ⟨s, s.2.1⟩ y :=
  rfl

section Generic

variable {m n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {TM TN : Set ℝ}
  {hTM : TM ⊆ I} {hTN : TN ⊆ I} {σM : ∀ s : TM, M → F.Slice ⟨s, hTM s.2⟩}
  {σN : ∀ s : TN, N → F.Slice ⟨s, hTN s.2⟩} {gM : SmoothRiemannianMetric (𝓡 m) M}
  {gN : SmoothRiemannianMetric (𝓡 n) N} {t : ℝ} {htM : t ∈ TM} {htN : t ∈ TN} {y : M} {z : N}
  (hM : IsOpenEmbedding fun p : M × TM => (⟨⟨p.2, hTM p.2.2⟩, σM p.2 p.1⟩ : F.SpaceTime))
  (hN : IsOpenEmbedding fun p : N × TN => (⟨⟨p.2, hTN p.2.2⟩, σN p.2 p.1⟩ : F.SpaceTime))
  (hisoM : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
    edist (σM ⟨t, htM⟩ a) (σM ⟨t, htM⟩ b) = riemannianEDistOf gM a b)
  (hisoN : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
    edist (σN ⟨t, htN⟩ a) (σN ⟨t, htN⟩ b) = riemannianEDistOf gN a b)
  (hyz : σM ⟨t, htM⟩ y = σN ⟨t, htN⟩ z)

include hM hN hisoM hisoN hyz

/-- **Slice transitions of two families of slice maps** (adapted copy of
`RegularChart.exists_sliceTransition`; journal Theorem 9.12, TeX l.4975–4989, Definition 9.11
(2), (3), l.4955–4957; S-912U route F). If both space-time maps `(a, s) ↦ (s, σ_s(a))` are open
embeddings, both slices at `t` are local isometries and `σ_{M,t}(y) = σ_{N,t}(z)`, then
`χ = σ_{N,t}⁻¹ ∘ σ_{M,t}` is continuous on an open `U ∋ y`, `χ(y) = z`, and `χ` is locally
distance-preserving on `U`. -/
theorem exists_sliceTransition_of_isOpenEmbedding :
    ∃ (χ : M → N) (U : Set M), IsOpen U ∧ y ∈ U ∧ χ y = z ∧ ContinuousOn χ U ∧
      (∀ a ∈ U, σN ⟨t, htN⟩ (χ a) = σM ⟨t, htM⟩ a) ∧
      ∀ a ∈ U, ∃ V ∈ 𝓝 a, ∀ b ∈ V, ∀ c ∈ V,
        riemannianEDistOf gN (χ b) (χ c) = riemannianEDistOf gM b c := by
  classical
  have : Nonempty (N × TN) := ⟨(z, ⟨t, htN⟩)⟩
  set PN := fun p : N × TN => (⟨⟨p.2, hTN p.2.2⟩, σN p.2 p.1⟩ : F.SpaceTime) with hPN
  set e := hN.toOpenPartialHomeomorph PN with he
  set ι : M → F.SpaceTime := fun a => ⟨⟨t, hTM htM⟩, σM ⟨t, htM⟩ a⟩ with hι
  have hιc : Continuous ι := hM.continuous.comp (Continuous.prodMk_left (⟨t, htM⟩ : TM))
  set U := ι ⁻¹' range PN with hUdef
  have hU : IsOpen U := hN.isOpen_range.preimage hιc
  set χ : M → N := fun a => (e.symm (ι a)).1 with hχdef
  have hχe : ∀ a ∈ U, σN ⟨t, htN⟩ (χ a) = σM ⟨t, htM⟩ a := by
    intro a ha
    have h1 : PN (e.symm (ι a)) = ι a := hN.toOpenPartialHomeomorph_right_inv _ ha
    have h2 : (e.symm (ι a)).2 = ⟨t, htN⟩ :=
      Subtype.ext (congrArg (fun x : F.SpaceTime => (x.time : ℝ)) h1)
    have h3 : PN (χ a, ⟨t, htN⟩) = ι a := by
      calc PN (χ a, ⟨t, htN⟩) = PN (e.symm (ι a)) := by rw [← h2]
        _ = ι a := h1
    simpa only [hPN, hι, SpaceTime.mk.injEq, heq_eq_eq, true_and] using h3
  have hιy : ι y = PN (z, ⟨t, htN⟩) := congrArg (fun w => (⟨⟨t, hTN htN⟩, w⟩ : F.SpaceTime)) hyz
  have hχy : χ y = z := by
    change (e.symm (ι y)).1 = z
    rw [hιy, hN.toOpenPartialHomeomorph_left_inv]
  have hχc : ContinuousOn χ U := by
    refine continuous_fst.comp_continuousOn (e.continuousOn_symm.comp hιc.continuousOn ?_)
    intro a ha
    rw [he, hN.toOpenPartialHomeomorph_target]
    exact ha
  refine ⟨χ, U, hU, ⟨(z, ⟨t, htN⟩), hιy.symm⟩, hχy, hχc, hχe, fun a ha => ?_⟩
  obtain ⟨VM, hVM, hisoM'⟩ := hisoM a
  obtain ⟨VN, hVN, hisoN'⟩ := hisoN (χ a)
  refine ⟨VM ∩ U ∩ χ ⁻¹' VN, inter_mem (inter_mem hVM (hU.mem_nhds ha))
    ((hχc.continuousAt (hU.mem_nhds ha)).preimage_mem_nhds hVN), fun b hb c hc => ?_⟩
  have h1 := hisoN' _ hb.2 _ hc.2
  rw [hχe b hb.1.2, hχe c hc.1.2] at h1
  exact h1.symm.trans (hisoM' _ hb.1.1 _ hc.1.1)

/-- **Dimension `0` propagates** (adapted copy of `RegularChart.dim_eq_zero_of_toSpaceTime_eq`;
journal Definition 9.11, "`dim x` is well defined", TeX l.4961–4962, for Theorem 9.12's closing
sentence, l.4989; S-912U): in the setting of `exists_sliceTransition_of_isOpenEmbedding`, if
`n = 0` then `m = 0`. -/
theorem dim_eq_zero_of_isOpenEmbedding (hn : n = 0) : m = 0 := by
  obtain ⟨χ, U, hU, hyU, hχy, hχc, hχ, -⟩ :=
    exists_sliceTransition_of_isOpenEmbedding hM hN hisoM hisoN hyz
  by_contra hm
  apply not_isOpen_singleton_of_ne_zero hm y
  have hW : U ∩ χ ⁻¹' {z} ∈ 𝓝 y := inter_mem (hU.mem_nhds hyU)
    ((hχc.continuousAt (hU.mem_nhds hyU)).preimage_mem_nhds
      (hχy ▸ (isOpen_singleton_of_eq_zero hn z).mem_nhds rfl))
  have hsub : U ∩ χ ⁻¹' {z} ⊆ {y} := by
    rintro b ⟨hbU, hbz⟩
    have h1 : σM ⟨t, htM⟩ b = σM ⟨t, htM⟩ y := by
      rw [← hχ b hbU, show χ b = z from hbz, hyz]
    exact congrArg Prod.fst (hM.injective (a₁ := (b, ⟨t, htM⟩)) (a₂ := (y, ⟨t, htM⟩))
      (congrArg (fun w => (⟨⟨t, hTM htM⟩, w⟩ : F.SpaceTime)) h1))
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  rw [mem_singleton_iff.1 hb]
  exact mem_of_superset hW hsub

/-- **Positive dimensions: `m ≤ n`** (adapted copy of `RegularChart.dim_le_of_toSpaceTime_eq`;
IC-12's local Myers–Steenrod; journal Definition 9.11, TeX l.4961–4962, for Theorem 9.12's
closing sentence, l.4989; S-912U), in the setting of `exists_sliceTransition_of_isOpenEmbedding`.
-/
theorem dim_le_of_isOpenEmbedding [T2Space M] [T2Space N] [SigmaCompactSpace N] (hm : m ≠ 0)
    (hn : n ≠ 0) : m ≤ n := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hm⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨χ, U, -, hyU, -, -, -, hloc⟩ :=
    exists_sliceTransition_of_isOpenEmbedding hM hN hisoM hisoN hyz
  obtain ⟨V, hV, hd⟩ := hloc y hyU
  simpa only [finrank_euclideanSpace_fin] using finrank_le_of_riemannianEDistOf_eq gM gN hV hd

/-- **Slice transitions are smooth isometries of matching dimension** (adapted copy of
`RegularChart.dim_eq_of_toSpaceTime_eq` and `RegularChart.exists_sliceTransition_isometry`;
IC-12's local Myers–Steenrod; journal Theorem 9.12, TeX l.4975–4989, Definition 9.11 (2), (3),
l.4955–4962; S-912U): in the setting of `exists_sliceTransition_of_isOpenEmbedding`, `m = n`, and
`χ = σ_{N,t}⁻¹ ∘ σ_{M,t}` is a `C^∞` local diffeomorphism on an open `U ∋ y` with
`χ^* g_N = g_M`. -/
theorem exists_sliceTransition_isometry_of_isOpenEmbedding [T2Space M] [SigmaCompactSpace M]
    [T2Space N] [SigmaCompactSpace N] :
    m = n ∧ ∃ (χ : M → N) (U : Set M), IsOpen U ∧ y ∈ U ∧ χ y = z ∧
      (∀ a ∈ U, σN ⟨t, htN⟩ (χ a) = σM ⟨t, htM⟩ a) ∧ IsLocalDiffeomorphOn (𝓡 m) (𝓡 n) ∞ χ U ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 m) a,
        gN.inner (χ a) (mfderiv (𝓡 m) (𝓡 n) χ a v) (mfderiv (𝓡 m) (𝓡 n) χ a w) =
          gM.inner a v w := by
  have hdim : m = n := by
    by_cases hn : n = 0
    · rw [hn, dim_eq_zero_of_isOpenEmbedding hM hN hisoM hisoN hyz hn]
    by_cases hm : m = 0
    · exact absurd (dim_eq_zero_of_isOpenEmbedding hN hM hisoN hisoM hyz.symm hm) hn
    exact le_antisymm (dim_le_of_isOpenEmbedding hM hN hisoM hisoN hyz hm hn)
      (dim_le_of_isOpenEmbedding hN hM hisoN hisoM hyz.symm hn hm)
  obtain ⟨χ, U, hU, hyU, hχy, -, hχ, hloc⟩ :=
    exists_sliceTransition_of_isOpenEmbedding hM hN hisoM hisoN hyz
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
  have key : ContMDiffOn (𝓡 m) (𝓡 n) ∞ χ U ∧
      (∀ a ∈ U, Function.Injective (mfderiv (𝓡 m) (𝓡 n) χ a)) ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 m) a,
        gN.inner (χ a) (mfderiv (𝓡 m) (𝓡 n) χ a v) (mfderiv (𝓡 m) (𝓡 n) χ a w) =
          gM.inner a v w := by
    by_cases hm : m = 0
    · have hsub := subsingleton_euclideanSpace_of_eq_zero hm
      refine ⟨fun a _ => ?_, fun a _ v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin m))
        v w, fun a _ v w => ?_⟩
      · have hev : χ =ᶠ[𝓝 a] fun _ => χ a :=
          Filter.eventually_of_mem ((isOpen_singleton_of_eq_zero hm a).mem_nhds rfl)
            fun b hb => by rw [mem_singleton_iff.1 hb]
        exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
      · have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin m)) _ _
        subst hv
        simp only [map_zero, zero_apply]
    · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hm⟩
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hdim ▸ hm⟩
      obtain ⟨hsm, hiso⟩ :=
        contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq gM gN hloc
      refine ⟨hsm, fun a ha => ?_, hiso⟩
      obtain ⟨V, hV, hd⟩ := hloc a ha
      exact injective_mfderiv_of_riemannianEDistOf_eq gM gN hV hd
  obtain ⟨hsm, hinj, hiso⟩ := key
  refine ⟨hdim, χ, U, hU, hyU, hχy, hχ, ?_, hiso⟩
  rintro ⟨a, ha⟩
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU ha hsm (isInvertible_of_injective_of_finrank_eq hrank (hinj a ha))

end Generic

/-- **Mixed slice transitions, competing chart to regular chart** (journal Theorem 9.12, TeX
l.4975–4989, Definition 9.11 (3), l.4957; S-912U route F, item 1). Let `κ` be a product chart of
`R` with the flow's time function (`hτ`) whose slice map `κ_s` is a local isometry into
`(X_s, d_s)` (`hb`, (b) chart-wise at `s`), `φ` a regular chart and `κ(y, s) = φ(z, s)`. Then
`dim κ = dim φ` and `χ_s = φ_s⁻¹ ∘ κ_s` is, on an open `U ∋ y`, a `C^∞` local diffeomorphism with
`χ_s(y) = z` and `χ_s^* g'_{φ,s} = g'_{κ,s}`. -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.exists_sliceTransition_regularChart_isometry
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (φ : F.RegularChart) {s : ℝ} (hsκ : s ∈ κ.times) (hsφ : s ∈ φ.times)
    (hb : ∀ p : κ.Carrier, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ ⟨s, hsκ⟩ a) (κ.regularPartSlice hτ ⟨s, hsκ⟩ b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    {y : κ.Carrier} {z : φ.Carrier}
    (hyz : ((κ (y, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = φ.toSpaceTime (z, ⟨s, hsφ⟩)) :
    κ.dim = φ.dim ∧ ∃ (χ : κ.Carrier → φ.Carrier) (U : Set κ.Carrier), IsOpen U ∧ y ∈ U ∧
      χ y = z ∧ (∀ a ∈ U, ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) =
        φ.toSpaceTime (χ a, ⟨s, hsφ⟩)) ∧ IsLocalDiffeomorphOn (𝓡 κ.dim) (𝓡 φ.dim) ∞ χ U ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 κ.dim) a,
        (φ.metric s).inner (χ a) (mfderiv (𝓡 κ.dim) (𝓡 φ.dim) χ a v)
          (mfderiv (𝓡 κ.dim) (𝓡 φ.dim) χ a w) = (κ.metric s).inner a v w := by
  obtain ⟨hdim, χ, U, hU, hyU, hχy, hχ, hdiff, hiso⟩ :=
    exists_sliceTransition_isometry_of_isOpenEmbedding (gN := φ.metric s)
      (κ.isOpenEmbedding_regularPartSlice hτ) φ.isOpenEmbedding hb
      (φ.localIsometry ⟨s, hsφ⟩) (κ.regularPartSlice_eq_of_coe_eq hτ hyz)
  refine ⟨hdim, χ, U, hU, hyU, hχy, fun a ha => ?_, hdiff, hiso⟩
  rw [← κ.mk_regularPartSlice hτ (a, ⟨s, hsκ⟩), ← hχ a ha]
  rfl

/-- **Mixed slice transitions, regular chart to competing chart** (journal Theorem 9.12, TeX
l.4975–4989, Definition 9.11 (3), l.4957; S-912U route F, item 1): in the setting of
`SpacetimeChart.exists_sliceTransition_regularChart_isometry`, `φ(z, s) = κ(y, s)` gives
`dim φ = dim κ`, and `κ_s⁻¹ ∘ φ_s` is, on an open `V ∋ z`, a `C^∞` local diffeomorphism with
`z ↦ y` pulling `g'_{κ,s}` back to `g'_{φ,s}`. -/
theorem RegularChart.exists_sliceTransition_spacetimeChart_isometry (φ : F.RegularChart)
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    {s : ℝ} (hsφ : s ∈ φ.times) (hsκ : s ∈ κ.times)
    (hb : ∀ p : κ.Carrier, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ ⟨s, hsκ⟩ a) (κ.regularPartSlice hτ ⟨s, hsκ⟩ b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    {z : φ.Carrier} {y : κ.Carrier}
    (hzy : φ.toSpaceTime (z, ⟨s, hsφ⟩) = ((κ (y, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime)) :
    φ.dim = κ.dim ∧ ∃ (χ : φ.Carrier → κ.Carrier) (V : Set φ.Carrier), IsOpen V ∧ z ∈ V ∧
      χ z = y ∧ (∀ b ∈ V, φ.toSpaceTime (b, ⟨s, hsφ⟩) =
        ((κ (χ b, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime)) ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 κ.dim) ∞ χ V ∧
      ∀ b ∈ V, ∀ v w : TangentSpace (𝓡 φ.dim) b,
        (κ.metric s).inner (χ b) (mfderiv (𝓡 φ.dim) (𝓡 κ.dim) χ b v)
          (mfderiv (𝓡 φ.dim) (𝓡 κ.dim) χ b w) = (φ.metric s).inner b v w := by
  obtain ⟨hdim, χ, V, hV, hzV, hχz, hχ, hdiff, hiso⟩ :=
    exists_sliceTransition_isometry_of_isOpenEmbedding (gM := φ.metric s) φ.isOpenEmbedding
      (κ.isOpenEmbedding_regularPartSlice hτ) (φ.localIsometry ⟨s, hsφ⟩) hb
      (κ.regularPartSlice_eq_of_coe_eq hτ hzy.symm).symm
  refine ⟨hdim, χ, V, hV, hzV, hχz, fun b hb => ?_, hdiff, hiso⟩
  rw [← κ.mk_regularPartSlice hτ (χ b, ⟨s, hsκ⟩), hχ b hb]
  rfl

/-- **Journal Theorem 9.12, closing sentence (TeX l.4989), the slice part: (b) determines the
smooth structures of the slices and the slice metrics** (P; S-912U route F, item 1). Let `𝓢` be a
Ricci flow spacetime structure on `R` (subspace topology) with the flow's time function
(`htime`) satisfying (b) (l.4975–4976) chart-wise in the form of Definition 9.11 (3) (l.4957,
`hb`). For an atlas chart `κ`, a regular chart `φ` and a time `s` of both with
`κ(y, s) = φ(z, s)`: `dim κ = dim φ`, `φ_s⁻¹ ∘ κ_s` is a `C^∞` local diffeomorphism near `y`
pulling `g'_{φ,s}` back to `g'_{κ,s}`, and `κ_s⁻¹ ∘ φ_s` is one near `z` pulling `g'_{κ,s}` back
to `g'_{φ,s}`. No `H`-concentration, (c) or (d) is used. `∂_𝔱` and the spacetime smooth structure
need (c), lane U2; the closing sentence stays O until then. -/
theorem _root_.RicciFlow.Geometry.RicciFlowSpacetime.exists_sliceTransition_regularChart_isometry
    (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    {κ : SpacetimeChart I F.regularPart 𝓢.time} (hκ : κ ∈ 𝓢.atlas) (φ : F.RegularChart)
    {s : ℝ} (hsκ : s ∈ κ.times) (hsφ : s ∈ φ.times) {y : κ.Carrier} {z : φ.Carrier}
    (hyz : ((κ (y, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = φ.toSpaceTime (z, ⟨s, hsφ⟩)) :
    κ.dim = φ.dim ∧
      (∃ (χ : κ.Carrier → φ.Carrier) (U : Set κ.Carrier), IsOpen U ∧ y ∈ U ∧ χ y = z ∧
        (∀ a ∈ U, ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) =
          φ.toSpaceTime (χ a, ⟨s, hsφ⟩)) ∧ IsLocalDiffeomorphOn (𝓡 κ.dim) (𝓡 φ.dim) ∞ χ U ∧
        ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 κ.dim) a,
          (φ.metric s).inner (χ a) (mfderiv (𝓡 κ.dim) (𝓡 φ.dim) χ a v)
            (mfderiv (𝓡 κ.dim) (𝓡 φ.dim) χ a w) = (κ.metric s).inner a v w) ∧
      ∃ (χ' : φ.Carrier → κ.Carrier) (V : Set φ.Carrier), IsOpen V ∧ z ∈ V ∧ χ' z = y ∧
        (∀ b ∈ V, φ.toSpaceTime (b, ⟨s, hsφ⟩) =
          ((κ (χ' b, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime)) ∧
        IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 κ.dim) ∞ χ' V ∧
        ∀ b ∈ V, ∀ v w : TangentSpace (𝓡 φ.dim) b,
          (κ.metric s).inner (χ' b) (mfderiv (𝓡 φ.dim) (𝓡 κ.dim) χ' b v)
            (mfderiv (𝓡 φ.dim) (𝓡 κ.dim) χ' b w) = (φ.metric s).inner b v w :=
  ⟨(κ.exists_sliceTransition_regularChart_isometry htime φ hsκ hsφ (hb κ hκ ⟨s, hsκ⟩) hyz).1,
    (κ.exists_sliceTransition_regularChart_isometry htime φ hsκ hsφ (hb κ hκ ⟨s, hsκ⟩) hyz).2,
    (φ.exists_sliceTransition_spacetimeChart_isometry κ htime hsφ hsκ (hb κ hκ ⟨s, hsκ⟩)
      hyz.symm).2⟩

end Bamler.MetricFlow

end
