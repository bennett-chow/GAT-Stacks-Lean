/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometry

/-!
# The heat equation along time-independent local isometries

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition
9.11(4) and the proof of Theorem 9.12: classical solutions of the heat equation
`∂_t v = Δ_{g_t} v` pull back along a **time-independent** local isometry `χ : M → N`,
`χ^* h_t = g_t`, and the equation is local in space and time. This is the heat analogue of
`RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometry`. The heat equation has no trace term,
so no time-differentiability of the metrics is needed anywhere.

The repository's classical solutions on `[c, d]`,
`IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v`, are global in space. This
file adds their local form.

## Main definitions

- `IsHeatWithin g c d U v`: classical solutions of `∂_t v = Δ_{g_t} v` on `[c, d] × U`.

## Main results

- `isHeatWithin_univ_iff`: for `U = univ` this is `IsHeatOn` on the closed interval with the
  Levi-Civita family of `g`.
- `IsHeatWithin.mono`, `IsHeatOn.isHeatWithin`, `IsHeatWithin.congr`: restriction, and for `U`
  open, dependence only on the values on `[c, d] × U`.
- `isHeatWithin_of_locally`, `isHeatOn_iff_locally`: **locality**. A function that solves the
  heat equation near every point of the closed slab, with relative time neighbourhoods at the
  ends `c`, `d`, solves it on the slab.
- `IsHeatWithin.comp`: **transfer**. If `w` solves the heat equation of `h` on `[c, d] × V` and
  `χ` is a `C^∞` local diffeomorphism on an open `U` with `χ(U) ⊆ V` and `χ^* h_r = g_r` on `U` for
  the open times `r`, then `w ∘ χ` solves the heat equation of `g` on `[c, d] × U`.
- `IsHeatWithin.of_comp`, `isHeatWithin_comp_iff`: **the converse**. Under the same hypotheses
  `w ∘ χ` solves on `U` iff `w` solves on `χ(U)`.
- `IsHeatOn.comp_isLocalDiffeomorph`, `isHeatOn_comp_iff`: the global forms for a local
  diffeomorphism of all of `M` (the iff needs `χ` surjective).
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

section Within

/-- **Classical solutions of the heat equation on a set** `U ⊆ M` over `[c, d]`: joint
smoothness on `(c, d) × U`, joint continuity on `[c, d] × U`, slices smooth on `U` at every time
of `[c, d]`, and `∂_t v = Δ_{g_t} v` at the open times and the points of `U`. For `U = univ` this
is `IsHeatOn` on the closed interval with the Levi-Civita family of `g`
(`isHeatWithin_univ_iff`). -/
structure IsHeatWithin (g : ℝ → SmoothRiemannianMetric I M) (c d : ℝ) (U : Set M)
    (v : ℝ → M → ℝ) : Prop where
  /-- Joint smoothness at open times. -/
  jointSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => v q.1 q.2)
    (Ioo c d ×ˢ U)
  /-- Joint continuity on the closed slab. -/
  jointCont : ContinuousOn (fun q : ℝ × M => v q.1 q.2) (Icc c d ×ˢ U)
  /-- Slices smooth on `U` at all times of the closed interval. -/
  sliceSmooth : ∀ t ∈ Icc c d, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v t) U
  /-- The heat equation at open times and points of `U`. -/
  equation : ∀ t ∈ Ioo c d, ∀ x ∈ U,
    HasDerivAt (fun r => v r x) (sliceLaplacian g t (v t) x) t

variable {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} {U : Set M} {v w : ℝ → M → ℝ}

/-- On the whole manifold, the local predicate is `IsHeatOn` on the closed interval with the
Levi-Civita family of `g`. -/
theorem isHeatWithin_univ_iff (hcd : c ≤ d) :
    IsHeatWithin g c d univ v ↔
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v :=
  ⟨fun hv => ⟨hv.jointSmooth, hv.jointCont, fun t ht => contMDiffOn_univ.1 (hv.sliceSmooth t ht),
      fun t ht x => (hv.equation t ht x (mem_univ x)).congr_deriv
        (by simp only [laplacianAt_leviCivitaFamily, zero_mul, add_zero])⟩,
    fun hv => ⟨hv.jointSmooth, hv.jointCont, fun t ht => (hv.sliceSmooth t ht).contMDiffOn,
      fun t ht x _ => (hv.equation t ht x).congr_deriv
        (by simp only [laplacianAt_leviCivitaFamily, zero_mul, add_zero])⟩⟩

/-- **Restriction** to a smaller closed interval and a smaller set. -/
theorem IsHeatWithin.mono (hv : IsHeatWithin g c d U v) {c' d' : ℝ} {U' : Set M} (hc : c ≤ c')
    (hd : d' ≤ d) (hU : U' ⊆ U) : IsHeatWithin g c' d' U' v where
  jointSmooth := hv.jointSmooth.mono (prod_mono (Ioo_subset_Ioo hc hd) hU)
  jointCont := hv.jointCont.mono (prod_mono (Icc_subset_Icc hc hd) hU)
  sliceSmooth t ht := (hv.sliceSmooth t (Icc_subset_Icc hc hd ht)).mono hU
  equation t ht x hx := hv.equation t (Ioo_subset_Ioo hc hd ht) x (hU hx)

/-- A classical solution of the heat equation on `[c, d] × M` is a classical solution on
`[c, d] × U` for every set `U`. -/
theorem IsHeatOn.isHeatWithin {hcd : c ≤ d}
    (hv : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v) (U : Set M) :
    IsHeatWithin g c d U v :=
  ((isHeatWithin_univ_iff hcd).2 hv).mono le_rfl le_rfl (subset_univ U)

/-- **Congruence.** On an open set `U` the predicate depends only on the values on
`[c, d] × U`. -/
theorem IsHeatWithin.congr (hv : IsHeatWithin g c d U v) (hU : IsOpen U)
    (hvw : ∀ t ∈ Icc c d, EqOn (v t) (w t) U) : IsHeatWithin g c d U w where
  jointSmooth := hv.jointSmooth.congr fun q hq =>
    (hvw q.1 (Ioo_subset_Icc_self hq.1) hq.2).symm
  jointCont := hv.jointCont.congr fun q hq => (hvw q.1 hq.1 hq.2).symm
  sliceSmooth t ht := (hv.sliceSmooth t ht).congr fun x hx => (hvw t ht hx).symm
  equation t ht x hx := by
    have htc := Ioo_subset_Icc_self ht
    have hxU := hU.mem_nhds hx
    have hev : v t =ᶠ[𝓝 x] w t :=
      Filter.eventually_of_mem hxU fun y hy => hvw t htc hy
    have hlap : sliceLaplacian g t (v t) x = sliceLaplacian g t (w t) x :=
      laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t)
        ((hv.sliceSmooth t htc).contMDiffAt hxU)
        (((hv.sliceSmooth t htc).congr fun y hy => (hvw t htc hy).symm).contMDiffAt hxU) hev
    have h1 := hv.equation t ht x hx
    rw [hlap] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hvw r (Ioo_subset_Icc_self hr) hx).symm

/-- **Locality of the heat equation.** If every point `(r, y)` of `[c, d] × U` has a spatial
neighbourhood `U'` and a closed time interval `[c', d']`, a neighbourhood of `r` relative to
`[c, d]`, on which `v` is a classical solution, then `v` is a classical solution on
`[c, d] × U`. -/
theorem isHeatWithin_of_locally
    (hloc : ∀ r ∈ Icc c d, ∀ y ∈ U, ∃ c' d' : ℝ, ∃ U' : Set M, Icc c' d' ∈ 𝓝[Icc c d] r ∧
      U' ∈ 𝓝 y ∧ IsHeatWithin g c' d' U' v) :
    IsHeatWithin g c d U v := by
  have hopen : ∀ {r c' d' : ℝ}, r ∈ Ioo c d → Icc c' d' ∈ 𝓝[Icc c d] r → r ∈ Ioo c' d' := by
    intro r c' d' hr hI
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hr.1 hr.2)] at hI
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.2 hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨r, y⟩ ⟨hr, hy⟩
    obtain ⟨c', d', U', hI, hU', hv⟩ := hloc r (Ioo_subset_Icc_self hr) y hy
    have hr' := hopen hr hI
    exact ((hv.jointSmooth (r, y) ⟨hr', mem_of_mem_nhds hU'⟩).contMDiffAt
      (prod_mem_nhds (Ioo_mem_nhds hr'.1 hr'.2) hU')).contMDiffWithinAt
  · rintro ⟨r, y⟩ ⟨hr, hy⟩
    obtain ⟨c', d', U', hI, hU', hv⟩ := hloc r hr y hy
    refine (hv.jointCont (r, y) ⟨mem_of_mem_nhdsWithin hr hI, mem_of_mem_nhds hU'⟩)
      |>.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hI (mem_nhdsWithin_of_mem_nhds hU')
  · intro t ht y hy
    obtain ⟨c', d', U', hI, hU', hv⟩ := hloc t ht y hy
    exact ((hv.sliceSmooth t (mem_of_mem_nhdsWithin ht hI) y
      (mem_of_mem_nhds hU')).contMDiffAt hU').contMDiffWithinAt
  · intro t ht x hx
    obtain ⟨c', d', U', hI, hU', hv⟩ := hloc t (Ioo_subset_Icc_self ht) x hx
    exact hv.equation t (hopen ht hI) x (mem_of_mem_nhds hU')

/-- **`IsHeatOn` is a local property** of the closed slab `[c, d] × M`: it holds iff every point
`(r, y)` has a spatial neighbourhood and a relative time neighbourhood `[c', d']` of `r` on which
the equation holds. -/
theorem isHeatOn_iff_locally (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v ↔
      ∀ r ∈ Icc c d, ∀ y : M, ∃ c' d' : ℝ, ∃ U' : Set M, Icc c' d' ∈ 𝓝[Icc c d] r ∧
        U' ∈ 𝓝 y ∧ IsHeatWithin g c' d' U' v :=
  ⟨fun hv _ _ _ => ⟨c, d, univ, self_mem_nhdsWithin, univ_mem, IsHeatOn.isHeatWithin hv univ⟩,
    fun hloc => (isHeatWithin_univ_iff hcd).1
      (isHeatWithin_of_locally fun r hr y _ => hloc r hr y)⟩

end Within

section Transfer

variable [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N]
  {g : ℝ → SmoothRiemannianMetric I M} {h : ℝ → SmoothRiemannianMetric J N} {c d : ℝ}
  {χ : M → N} {U : Set M}

/-- **Transfer of the heat equation along a time-independent local isometry.** Let `w` solve
the heat equation of `h` on `[c, d] × V`, `V` open, and let `χ : M → N` be a `C^∞` local
diffeomorphism on an open set `U` with `χ(U) ⊆ V` and `χ^* h_r = g_r` on `U` at the open times
`r ∈ (c, d)`. Then `w ∘ χ` solves the heat equation of `g` on `[c, d] × U`. -/
theorem IsHeatWithin.comp {V : Set N} {w : ℝ → N → ℝ} (hw : IsHeatWithin h c d V w)
    (hV : IsOpen V) (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U) (hUV : MapsTo χ U V)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂) :
    IsHeatWithin g c d U (fun t => w t ∘ χ) where
  jointSmooth := by
    have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
        (fun q : ℝ × M => (q.1, χ q.2)) (Ioo c d ×ˢ U) :=
      contMDiffOn_fst.prodMk (hχ.contMDiffOn.comp contMDiffOn_snd fun q hq => hq.2)
    exact hw.jointSmooth.comp hψ fun q hq => ⟨hq.1, hUV hq.2⟩
  jointCont := by
    have hψ : ContinuousOn (fun q : ℝ × M => (q.1, χ q.2)) (Icc c d ×ˢ U) :=
      continuousOn_fst.prodMk
        (hχ.contMDiffOn.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    exact hw.jointCont.comp hψ fun q hq => ⟨hq.1, hUV hq.2⟩
  sliceSmooth t ht := (hw.sliceSmooth t ht).comp hχ.contMDiffOn hUV
  equation t ht x hx := by
    have hlap := sliceLaplacian_comp_of_contMDiffAt g h t hU hχ (hinner t ht) hx
      ((hw.sliceSmooth t (Ioo_subset_Icc_self ht)).contMDiffAt (hV.mem_nhds (hUV hx)))
    exact (hw.equation t ht (χ x) (hUV hx)).congr_deriv hlap.symm

/-- **The converse transfer.** Under the hypotheses of `IsHeatWithin.comp` with `V = χ(U)`, if
`w ∘ χ` solves the heat equation of `g` on `[c, d] × U`, then `w` solves that of `h` on
`[c, d] × χ(U)`. -/
theorem IsHeatWithin.of_comp {w : ℝ → N → ℝ} (hv : IsHeatWithin g c d U (fun t => w t ∘ χ))
    (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂) :
    IsHeatWithin h c d (χ '' U) w := by
  have hsl : ∀ t ∈ Icc c d, ∀ a ∈ U, ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (w t) (χ a) := by
    intro t ht a ha
    obtain ⟨W, hW, haW, σ, hσ, hσU, -, hχσ⟩ :=
      exists_rightInverse_of_isLocalDiffeomorphOn hU hχ ha
    have hsm : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (w t) W :=
      ((hv.sliceSmooth t ht).comp hσ hσU).congr fun y hy => by
        change w t y = w t (χ (σ y))
        rw [hχσ y hy]
    exact hsm.contMDiffAt (hW.mem_nhds haW)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨r, _⟩ ⟨hr, a, ha, rfl⟩
    obtain ⟨W, hW, haW, σ, hσ, hσU, -, hχσ⟩ :=
      exists_rightInverse_of_isLocalDiffeomorphOn hU hχ ha
    have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => w q.1 q.2)
        (Ioo c d ×ˢ W) :=
      (hv.jointSmooth.comp (contMDiffOn_fst.prodMk (hσ.comp contMDiffOn_snd fun q hq => hq.2))
        fun q hq => ⟨hq.1, hσU hq.2⟩).congr fun q hq => by
          change w q.1 q.2 = w q.1 (χ (σ q.2))
          rw [hχσ q.2 hq.2]
    exact (hsm.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds hr.1 hr.2) (hW.mem_nhds haW)))
      |>.contMDiffWithinAt
  · rintro ⟨r, _⟩ ⟨hr, a, ha, rfl⟩
    obtain ⟨W, hW, haW, σ, hσ, hσU, -, hχσ⟩ :=
      exists_rightInverse_of_isLocalDiffeomorphOn hU hχ ha
    have hc : ContinuousOn (fun q : ℝ × N => w q.1 q.2) (Icc c d ×ˢ W) :=
      (hv.jointCont.comp
        (continuousOn_fst.prodMk (hσ.continuousOn.comp continuousOn_snd fun q hq => hq.2))
        fun q hq => ⟨hq.1, hσU hq.2⟩).congr fun q hq => by
          change w q.1 q.2 = w q.1 (χ (σ q.2))
          rw [hχσ q.2 hq.2]
    refine (hc (r, χ a) ⟨hr, haW⟩).mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds haW))
  · rintro t ht _ ⟨a, ha, rfl⟩
    exact (hsl t ht a ha).contMDiffWithinAt
  · rintro t ht _ ⟨a, ha, rfl⟩
    have hlap := sliceLaplacian_comp_of_contMDiffAt g h t hU hχ (hinner t ht) ha
      (hsl t (Ioo_subset_Icc_self ht) a ha)
    exact (hv.equation t ht a ha).congr_deriv hlap

/-- **Pullback along a time-independent local isometry, both directions.** For a `C^∞` local
diffeomorphism `χ` on an open set `U` with `χ^* h_r = g_r` on `U` at the open times of `[c, d]`:
`w ∘ χ` solves the heat equation of `g` on `[c, d] × U` iff `w` solves that of `h` on
`[c, d] × χ(U)`. -/
theorem isHeatWithin_comp_iff (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    {w : ℝ → N → ℝ} :
    IsHeatWithin g c d U (fun t => w t ∘ χ) ↔ IsHeatWithin h c d (χ '' U) w :=
  ⟨fun hv => hv.of_comp hU hχ hinner, fun hw =>
    hw.comp (isOpen_image_of_isLocalDiffeomorphOn hU hχ) hU hχ (mapsTo_image χ U) hinner⟩

/-- **Global transfer.** If `χ : M → N` is a `C^∞` local diffeomorphism with `χ^* h_r = g_r` at
the open times of `[c, d]` and `w` solves the heat equation of `h` on `[c, d]`, then `w ∘ χ`
solves that of `g`. -/
theorem IsHeatOn.comp_isLocalDiffeomorph {hcd : c ≤ d} {w : ℝ → N → ℝ}
    (hw : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w)
    (hχ : IsLocalDiffeomorph I J ∞ χ)
    (hinner : ∀ r ∈ Ioo c d, ∀ (a : M) (v₁ v₂ : TangentSpace I a),
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) (fun t => w t ∘ χ) :=
  (isHeatWithin_univ_iff hcd).1 <| (IsHeatOn.isHeatWithin hw univ).comp isOpen_univ
    isOpen_univ (hχ.isLocalDiffeomorphOn univ) (mapsTo_univ _ _) fun r hr a _ => hinner r hr a

/-- **Global pullback, both directions.** For a surjective `C^∞` local diffeomorphism
`χ : M → N` with `χ^* h_r = g_r` at the open times of `[c, d]`: `w ∘ χ` solves the heat equation
of `g` on `[c, d]` iff `w` solves that of `h`. -/
theorem isHeatOn_comp_iff (hcd : c ≤ d) (hχ : IsLocalDiffeomorph I J ∞ χ)
    (hsurj : Function.Surjective χ)
    (hinner : ∀ r ∈ Ioo c d, ∀ (a : M) (v₁ v₂ : TangentSpace I a),
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    {w : ℝ → N → ℝ} :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) (fun t => w t ∘ χ) ↔
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w := by
  rw [← isHeatWithin_univ_iff, ← isHeatWithin_univ_iff,
    isHeatWithin_comp_iff isOpen_univ (hχ.isLocalDiffeomorphOn univ)
      (fun r hr a _ => hinner r hr a), image_univ, hsurj.range_eq]

end Transfer

end RicciFlow.Analysis.Heat.SmoothKernel
