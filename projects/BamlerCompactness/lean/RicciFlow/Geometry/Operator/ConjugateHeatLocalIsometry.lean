/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Geometry.Operator.Laplacian.LocalIsometry
import RicciFlow.Geometry.Metric.Family.VolumeRateNaturality
import RicciFlow.Geometry.RicciFlow

/-!
# The conjugate heat equation along time-independent local isometries

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition
9.11(5) and the proof of Theorem 9.12: classical solutions of the conjugate heat equation (journal
(3.10)) `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` pull back along a **time-independent**
local isometry `χ : M → N`, `χ^* h_t = g_t`, and the equation is local in space and time.

The repository's `IsConjugateHeatOn g c d v` is global in space. This file adds its local form
and the two operator identities behind the pullback.

- `traceTimeDerivMetric_eq_of_isLocalDiffeomorphAt`: the trace term `tr_{g_t}(∂_t g_t)` is natural
  under a local diffeomorphism at `x` which is isometric at all times near `t`, provided the
  target metric family is differentiable in time at `t`. It is a consequence of the
  basis-free volume-rate naturality `volumeRateWithin_eq_of_fiber_equiv` on a small closed time
  slab around `t`.
- `sliceLaplacian_comp_of_contMDiffAt`: `Δ_{g_t}(f ∘ χ)(x) = (Δ_{h_t} f)(χ x)` when `f` is only
  smooth at `χ x` (the local form of `laplacianAt_leviCivitaFamily_comp`).
- `IsConjugateHeatWithin g c d U v`: classical solutions on `[c, d] × U`. It recovers
  `IsConjugateHeatOn` for `U = univ` (`isConjugateHeatWithin_univ_iff`), is monotone, and for `U`
  open depends only on `v` on `[c, d] × U` (`IsConjugateHeatWithin.congr`).
- `isConjugateHeatWithin_of_locally`, `isConjugateHeatOn_iff_locally`: **locality**. A function
  that solves the equation near every point of the closed slab, with relative time
  neighbourhoods at the ends `c`, `d`, solves it on the slab.
- `IsConjugateHeatWithin.comp`: **transfer**. If `w` solves the conjugate heat equation of `h` on
  `[c, d] × V` and `χ` is a `C^∞` local diffeomorphism on an open `U` with `χ(U) ⊆ V` and
  `χ^* h_r = g_r` on `U` for the open times `r`, then `w ∘ χ` solves that of `g` on `[c, d] × U`.
- `IsConjugateHeatWithin.of_comp`, `isConjugateHeatWithin_comp_iff`: **the converse**. Under the
  same hypotheses `w ∘ χ` solves on `U` iff `w` solves on `χ(U)`.
- `IsConjugateHeatOn.comp_isLocalDiffeomorph`, `isConjugateHeatOn_comp_iff`: the global forms
  for a local diffeomorphism of all of `M` (the iff needs `χ` surjective).
- `IsRicciFlowOn.differentiableAt_inner`, `IsConjugateHeatOn.isConjugateHeatWithin_comp`,
  `isConjugateHeatWithin_comp_iff_of_isRicciFlowOn`: if the target family `h` is a Ricci flow,
  the time-differentiability hypothesis is automatic (the case of regular charts and flow boxes);
  no Ricci flow hypothesis is put on `g`.

The time derivative commutes with `χ` because `χ` does not depend on time. The hypothesis on the
time derivative of `h` is used only for the trace term: `traceTimeDerivMetric` is built with the
two-sided `deriv` of chart Gram entries, whose junk value at non-differentiable times need not be
frame independent.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure (traceTimeDerivMetric)
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **The trace term is natural under time-independent local isometries.** Let `χ : M → N` be a
`C^∞` local diffeomorphism at `x` with `χ^* h_s = g_s` at `x` for all times `s` near `t`, and let
`s ↦ h_s` be differentiable at `t` at the point `χ x`. Then
`tr_{g_t}(∂_t g_t)(x) = tr_{h_t}(∂_t h_t)(χ x)`. -/
theorem traceTimeDerivMetric_eq_of_isLocalDiffeomorphAt (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℝ → SmoothRiemannianMetric J N) {χ : M → N} {x : M} {t : ℝ}
    (hχ : IsLocalDiffeomorphAt I J ∞ χ x)
    (hinner : ∀ᶠ s in 𝓝 t, ∀ v w : TangentSpace I x,
      (h s).inner (χ x) (mfderiv I J χ x v) (mfderiv I J χ x w) = (g s).inner x v w)
    (hdiff : ∀ v w : TangentSpace J (χ x),
      DifferentiableAt ℝ (fun s => (h s).inner (χ x) v w) t) :
    traceTimeDerivMetric I g t x = traceTimeDerivMetric J h t (χ x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hinner
  have ht : t ∈ Ioo (t - ε / 2) (t + ε / 2) := ⟨by linarith, by linarith⟩
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ Metric.ball t ε := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have hvol := RicciFlow.Geometry.Metric.Family.volumeRateWithin_eq_of_fiber_equiv g h
    (Ioo_subset_Icc_self ht) (by linarith) x (χ x)
    (hχ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (fun v w => (hdiff v w).differentiableWithinAt)
    (fun r hr v w => (hball r (hsub hr) v w).symm)
  rw [volumeRateWithin_eq_half_traceTimeDerivMetric g ht,
    volumeRateWithin_eq_half_traceTimeDerivMetric h ht] at hvol
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Near a point of `χ(U)`, a `C^∞` local diffeomorphism `χ` on an open set `U` has a smooth right
inverse with values in `U`. -/
theorem exists_rightInverse_of_isLocalDiffeomorphOn {χ : M → N} {U : Set M} (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U) {a : M} (ha : a ∈ U) :
    ∃ W : Set N, IsOpen W ∧ χ a ∈ W ∧ ∃ σ : N → M, ContMDiffOn J I ∞ σ W ∧ MapsTo σ W U ∧
      σ (χ a) = a ∧ ∀ y ∈ W, χ (σ y) = y := by
  obtain ⟨Φ, haΦ, hEq⟩ := hχ ⟨a, ha⟩
  have hΦa : Φ a = χ a := (hEq haΦ).symm
  refine ⟨Φ.target ∩ Φ.toPartialEquiv.symm ⁻¹' U,
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hU, ?_,
    Φ.toPartialEquiv.symm, Φ.contMDiffOn_invFun.mono inter_subset_left,
    fun y hy => hy.2, ?_, fun y hy => ?_⟩
  · rw [← hΦa]
    refine ⟨Φ.toPartialEquiv.map_source haΦ, ?_⟩
    rw [mem_preimage, Φ.toPartialEquiv.left_inv haΦ]
    exact ha
  · rw [← hΦa]
    exact Φ.toPartialEquiv.left_inv haΦ
  · rw [hEq (Φ.toPartialEquiv.map_target hy.1)]
    exact Φ.toPartialEquiv.right_inv hy.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A `C^∞` local diffeomorphism on an open set maps it to an open set. -/
theorem isOpen_image_of_isLocalDiffeomorphOn {χ : M → N} {U : Set M} (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U) : IsOpen (χ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨W, hW, haW, σ, -, hσU, -, hχσ⟩ := exists_rightInverse_of_isLocalDiffeomorphOn hU hχ ha
  exact Filter.mem_of_superset (hW.mem_nhds haW) fun y hy => ⟨σ y, hσU hy, hχσ y hy⟩

variable [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N]

/-- **The Laplacian commutes with local isometries, pointwise.** Let `χ : M → N` be a `C^∞` local
diffeomorphism on an open set `U` with `χ^* h_t = g_t` on `U`, and let `f : N → ℝ` be smooth at
`χ x` for some `x ∈ U`. Then `Δ_{g_t}(f ∘ χ)(x) = (Δ_{h_t} f)(χ x)`. Unlike
`laplacianAt_leviCivitaFamily_comp`, `f` need not be smooth away from `χ x`. -/
theorem sliceLaplacian_comp_of_contMDiffAt (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℝ → SmoothRiemannianMetric J N) (t : ℝ) {χ : M → N} {U : Set M} (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ a ∈ U, ∀ v w : TangentSpace I a,
      (h t).inner (χ a) (mfderiv I J χ a v) (mfderiv I J χ a w) = (g t).inner a v w)
    {f : N → ℝ} {x : M} (hx : x ∈ U) (hf : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f (χ x)) :
    sliceLaplacian g t (f ∘ χ) x = sliceLaplacian h t f (χ x) := by
  obtain ⟨Φ, hxΦ, hEq⟩ := hχ ⟨x, hx⟩
  have hsrc : Φ.source ∈ 𝓝 x := Φ.open_source.mem_nhds hxΦ
  have hχΦ : χ =ᶠ[𝓝 x] Φ := Filter.eventually_of_mem hsrc fun y hy => hEq hy
  have hΦx : Φ x = χ x := (hEq hxΦ).symm
  have hfΦx : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f (Φ x) := by
    rw [hΦx]
    exact hf
  have hΦsm : ContMDiffAt I J ∞ Φ x := Φ.contMDiffOn_toFun.contMDiffAt hsrc
  have hfΦ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ) x := hfΦx.comp x hΦsm
  have hfχ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ χ) x :=
    hfΦ.congr_of_eventuallyEq (hχΦ.fun_comp f)
  have hinnerΦ : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      (g t).inner y v w = (h t).inner (Φ y) (mfderiv I J Φ y v) (mfderiv I J Φ y w) := by
    filter_upwards [hsrc, hU.mem_nhds hx] with y hyΦ hyU
    intro v w
    have hev : χ =ᶠ[𝓝 y] Φ :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hyΦ) fun z hz => hEq hz
    have hd : ∀ v : TangentSpace I y,
        (mfderiv I J χ y v : F) = mfderiv I J (Φ : M → N) y v := by
      intro v
      rw [hev.mfderiv_eq]
      rfl
    have h1 := (hinner y hyU v w).symm
    rw [hd v, hd w, hEq hyΦ] at h1
    exact h1
  change laplacian (LeviCivita (g t)) (g t) (f ∘ χ) x =
    laplacian (LeviCivita (h t)) (h t) f (χ x)
  rw [laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) hfχ hfΦ (hχΦ.fun_comp f),
    ← hΦx]
  exact laplacian_eq_of_partialDiffeomorph_inner (g t) (h t) Φ hxΦ hinnerΦ
    (hfΦx.of_le (by decide))

end RicciFlow.Geometry

namespace RicciFlow.Analysis.Heat.SmoothKernel

open RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

section Within

/-- **Classical solutions of the conjugate heat equation on a set** `U ⊆ M` over `[c, d]`: joint
smoothness on `(c, d) × U`, joint continuity on `[c, d] × U`, slices smooth on `U` at every time
of `[c, d]`, and `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` at the open times and the
points of `U`. For `U = univ` this is `IsConjugateHeatOn` (`isConjugateHeatWithin_univ_iff`). -/
structure IsConjugateHeatWithin (g : ℝ → SmoothRiemannianMetric I M) (c d : ℝ) (U : Set M)
    (v : ℝ → M → ℝ) : Prop where
  /-- Joint smoothness at open times. -/
  jointSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => v q.1 q.2)
    (Ioo c d ×ˢ U)
  /-- Joint continuity on the closed slab. -/
  jointCont : ContinuousOn (fun q : ℝ × M => v q.1 q.2) (Icc c d ×ˢ U)
  /-- Slices smooth on `U` at all times of the closed interval. -/
  sliceSmooth : ∀ t ∈ Icc c d, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v t) U
  /-- The conjugate heat equation at open times and points of `U`. -/
  equation : ∀ t ∈ Ioo c d, ∀ x ∈ U, HasDerivAt (fun r => v r x)
    (-sliceLaplacian g t (v t) x - (1 / 2) * traceTimeDerivMetric I g t x * v t x) t

variable {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} {U : Set M} {v w : ℝ → M → ℝ}

/-- On the whole manifold, the local predicate is `IsConjugateHeatOn`. -/
theorem isConjugateHeatWithin_univ_iff :
    IsConjugateHeatWithin g c d univ v ↔ IsConjugateHeatOn g c d v :=
  ⟨fun hv => ⟨hv.jointSmooth, hv.jointCont, fun t ht => contMDiffOn_univ.1 (hv.sliceSmooth t ht),
      fun t ht x => hv.equation t ht x (mem_univ x)⟩,
    fun hv => ⟨hv.jointSmooth, hv.jointCont, fun t ht => (hv.sliceSmooth t ht).contMDiffOn,
      fun t ht x _ => hv.equation t ht x⟩⟩

/-- **Restriction** to a smaller closed interval and a smaller set. -/
theorem IsConjugateHeatWithin.mono (hv : IsConjugateHeatWithin g c d U v) {c' d' : ℝ}
    {U' : Set M} (hc : c ≤ c') (hd : d' ≤ d) (hU : U' ⊆ U) :
    IsConjugateHeatWithin g c' d' U' v where
  jointSmooth := hv.jointSmooth.mono (prod_mono (Ioo_subset_Ioo hc hd) hU)
  jointCont := hv.jointCont.mono (prod_mono (Icc_subset_Icc hc hd) hU)
  sliceSmooth t ht := (hv.sliceSmooth t (Icc_subset_Icc hc hd ht)).mono hU
  equation t ht x hx := hv.equation t (Ioo_subset_Ioo hc hd ht) x (hU hx)

/-- A classical solution on `M` is a classical solution on every set `U`. -/
theorem IsConjugateHeatOn.isConjugateHeatWithin (hv : IsConjugateHeatOn g c d v) (U : Set M) :
    IsConjugateHeatWithin g c d U v :=
  (isConjugateHeatWithin_univ_iff.2 hv).mono le_rfl le_rfl (subset_univ U)

/-- **Congruence.** On an open set `U` the predicate depends only on the values on
`[c, d] × U`. -/
theorem IsConjugateHeatWithin.congr (hv : IsConjugateHeatWithin g c d U v) (hU : IsOpen U)
    (hvw : ∀ t ∈ Icc c d, EqOn (v t) (w t) U) : IsConjugateHeatWithin g c d U w where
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
    rw [hlap, hvw t htc hx] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hvw r (Ioo_subset_Icc_self hr) hx).symm

/-- **Locality of the conjugate heat equation.** If every point `(r, y)` of `[c, d] × U` has a
spatial neighbourhood `U'` and a closed time interval `[c', d']`, a neighbourhood of `r` relative
to `[c, d]`, on which `v` is a classical solution, then `v` is a classical solution on
`[c, d] × U`. -/
theorem isConjugateHeatWithin_of_locally
    (hloc : ∀ r ∈ Icc c d, ∀ y ∈ U, ∃ c' d' : ℝ, ∃ U' : Set M, Icc c' d' ∈ 𝓝[Icc c d] r ∧
      U' ∈ 𝓝 y ∧ IsConjugateHeatWithin g c' d' U' v) :
    IsConjugateHeatWithin g c d U v := by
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

/-- **`IsConjugateHeatOn` is a local property** of the closed slab `[c, d] × M`: it holds iff every
point `(r, y)` has a spatial neighbourhood and a relative time neighbourhood `[c', d']` of `r` on
which the equation holds. -/
theorem isConjugateHeatOn_iff_locally : IsConjugateHeatOn g c d v ↔
    ∀ r ∈ Icc c d, ∀ y : M, ∃ c' d' : ℝ, ∃ U' : Set M, Icc c' d' ∈ 𝓝[Icc c d] r ∧ U' ∈ 𝓝 y ∧
      IsConjugateHeatWithin g c' d' U' v :=
  ⟨fun hv _ _ _ => ⟨c, d, univ, self_mem_nhdsWithin, univ_mem, hv.isConjugateHeatWithin univ⟩,
    fun hloc => isConjugateHeatWithin_univ_iff.1
      (isConjugateHeatWithin_of_locally fun r hr y _ => hloc r hr y)⟩

end Within

section Transfer

variable [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N]
  {g : ℝ → SmoothRiemannianMetric I M} {h : ℝ → SmoothRiemannianMetric J N} {c d : ℝ}
  {χ : M → N} {U : Set M}

/-- **Transfer of the conjugate heat equation along a time-independent local isometry.** Let `w`
solve the conjugate heat equation of `h` on `[c, d] × V`, `V` open, and let `χ : M → N` be a
`C^∞` local diffeomorphism on an open set `U` with `χ(U) ⊆ V` and `χ^* h_r = g_r` on `U` at the
open times `r ∈ (c, d)`, `h` differentiable in time at the points of `χ(U)`. Then `w ∘ χ` solves
the conjugate heat equation of `g` on `[c, d] × U`. -/
theorem IsConjugateHeatWithin.comp {V : Set N} {w : ℝ → N → ℝ}
    (hw : IsConjugateHeatWithin h c d V w) (hV : IsOpen V) (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U) (hUV : MapsTo χ U V)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    (hdiff : ∀ t ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace J (χ a),
      DifferentiableAt ℝ (fun s => (h s).inner (χ a) v₁ v₂) t) :
    IsConjugateHeatWithin g c d U (fun t => w t ∘ χ) where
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
    have htr := traceTimeDerivMetric_eq_of_isLocalDiffeomorphAt g h
      (hχ ⟨x, hx⟩ : IsLocalDiffeomorphAt I J ∞ χ x)
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hinner s hs x hx)
      (hdiff t ht x hx)
    refine (hw.equation t ht (χ x) (hUV hx)).congr_deriv ?_
    change _ = -sliceLaplacian g t (w t ∘ χ) x -
      (1 / 2) * traceTimeDerivMetric I g t x * w t (χ x)
    rw [hlap, htr]

/-- **The converse transfer.** Under the hypotheses of `IsConjugateHeatWithin.comp` with
`V = χ(U)`, if `w ∘ χ` solves the conjugate heat equation of `g` on `[c, d] × U`, then `w` solves
that of `h` on `[c, d] × χ(U)`. -/
theorem IsConjugateHeatWithin.of_comp {w : ℝ → N → ℝ}
    (hv : IsConjugateHeatWithin g c d U (fun t => w t ∘ χ)) (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    (hdiff : ∀ t ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace J (χ a),
      DifferentiableAt ℝ (fun s => (h s).inner (χ a) v₁ v₂) t) :
    IsConjugateHeatWithin h c d (χ '' U) w := by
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
    have htr := traceTimeDerivMetric_eq_of_isLocalDiffeomorphAt g h
      (hχ ⟨a, ha⟩ : IsLocalDiffeomorphAt I J ∞ χ a)
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hinner s hs a ha)
      (hdiff t ht a ha)
    refine (hv.equation t ht a ha).congr_deriv ?_
    change -sliceLaplacian g t (w t ∘ χ) a -
      (1 / 2) * traceTimeDerivMetric I g t a * w t (χ a) = _
    rw [hlap, htr]

/-- **Pullback along a time-independent local isometry, both directions.** For a `C^∞` local
diffeomorphism `χ` on an open set `U` with `χ^* h_r = g_r` on `U` at the open times of `[c, d]`,
and `h` differentiable in time at the points of `χ(U)`: `w ∘ χ` solves the conjugate heat equation
of `g` on `[c, d] × U` iff `w` solves that of `h` on `[c, d] × χ(U)`. -/
theorem isConjugateHeatWithin_comp_iff (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    (hdiff : ∀ t ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace J (χ a),
      DifferentiableAt ℝ (fun s => (h s).inner (χ a) v₁ v₂) t) {w : ℝ → N → ℝ} :
    IsConjugateHeatWithin g c d U (fun t => w t ∘ χ) ↔ IsConjugateHeatWithin h c d (χ '' U) w :=
  ⟨fun hv => hv.of_comp hU hχ hinner hdiff, fun hw =>
    hw.comp (isOpen_image_of_isLocalDiffeomorphOn hU hχ) hU hχ (mapsTo_image χ U) hinner hdiff⟩

/-- **Global transfer.** If `χ : M → N` is a `C^∞` local diffeomorphism with `χ^* h_r = g_r` at
the open times of `[c, d]`, `h` differentiable in time at those times, and `w` solves the
conjugate heat equation of `h` on `[c, d]`, then `w ∘ χ` solves that of `g`. -/
theorem IsConjugateHeatOn.comp_isLocalDiffeomorph {w : ℝ → N → ℝ}
    (hw : IsConjugateHeatOn h c d w) (hχ : IsLocalDiffeomorph I J ∞ χ)
    (hinner : ∀ r ∈ Ioo c d, ∀ (a : M) (v₁ v₂ : TangentSpace I a),
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    (hdiff : ∀ t ∈ Ioo c d, ∀ (y : N) (v₁ v₂ : TangentSpace J y),
      DifferentiableAt ℝ (fun s => (h s).inner y v₁ v₂) t) :
    IsConjugateHeatOn g c d (fun t => w t ∘ χ) :=
  isConjugateHeatWithin_univ_iff.1 <| (hw.isConjugateHeatWithin univ).comp isOpen_univ
    isOpen_univ (hχ.isLocalDiffeomorphOn univ) (mapsTo_univ _ _)
    (fun r hr a _ => hinner r hr a) fun t ht a _ => hdiff t ht (χ a)

/-- **Global pullback, both directions.** For a surjective `C^∞` local diffeomorphism
`χ : M → N` with `χ^* h_r = g_r` at the open times of `[c, d]`, and `h` differentiable in time at
those times: `w ∘ χ` solves the conjugate heat equation of `g` on `[c, d]` iff `w` solves that of
`h`. -/
theorem isConjugateHeatOn_comp_iff (hχ : IsLocalDiffeomorph I J ∞ χ)
    (hsurj : Function.Surjective χ)
    (hinner : ∀ r ∈ Ioo c d, ∀ (a : M) (v₁ v₂ : TangentSpace I a),
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    (hdiff : ∀ t ∈ Ioo c d, ∀ (y : N) (v₁ v₂ : TangentSpace J y),
      DifferentiableAt ℝ (fun s => (h s).inner y v₁ v₂) t) {w : ℝ → N → ℝ} :
    IsConjugateHeatOn g c d (fun t => w t ∘ χ) ↔ IsConjugateHeatOn h c d w := by
  rw [← isConjugateHeatWithin_univ_iff, ← isConjugateHeatWithin_univ_iff,
    isConjugateHeatWithin_comp_iff isOpen_univ (hχ.isLocalDiffeomorphOn univ)
      (fun r hr a _ => hinner r hr a) (fun t ht a _ => hdiff t ht (χ a)),
    image_univ, hsurj.range_eq]

end Transfer

section RicciFlow

variable [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless]
  {g : ℝ → SmoothRiemannianMetric I M} {h : ℝ → SmoothRiemannianMetric J N} {c d : ℝ}
  {χ : M → N} {U : Set M}

/-- Along a Ricci flow on `T`, the metric is differentiable in time at every open time of a
closed interval `[c, d]` with `(c, d) ⊆ T`. -/
theorem _root_.RicciFlow.Geometry.IsRicciFlowOn.differentiableAt_inner {T : Set ℝ}
    (hh : IsRicciFlowOn h T) (hT : Ioo c d ⊆ T) {t : ℝ} (ht : t ∈ Ioo c d) (y : N)
    (v w : TangentSpace J y) : DifferentiableAt ℝ (fun s => (h s).inner y v w) t :=
  (hh.hasDerivAt (interior_maximal hT isOpen_Ioo ht) y v w).differentiableAt

/-- **Pullback of a conjugate heat solution of a Ricci flow along a time-independent local
isometry.** Let `h` be a Ricci flow on `T ⊇ (c, d)` and `w` a classical solution of its conjugate
heat equation on `[c, d]`. If `χ` is a `C^∞` local diffeomorphism on an open set `U` with
`χ^* h_r = g_r` on `U` at the open times `r ∈ (c, d)`, then `w ∘ χ` solves the conjugate heat
equation of `g` on `[c, d] × U`. No Ricci flow hypothesis on `g` is needed. -/
theorem IsConjugateHeatOn.isConjugateHeatWithin_comp {T : Set ℝ} {w : ℝ → N → ℝ}
    (hw : IsConjugateHeatOn h c d w) (hh : IsRicciFlowOn h T) (hT : Ioo c d ⊆ T)
    (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂) :
    IsConjugateHeatWithin g c d U (fun t => w t ∘ χ) :=
  (hw.isConjugateHeatWithin univ).comp isOpen_univ hU hχ (mapsTo_univ _ _) hinner
    fun _ ht a _ => hh.differentiableAt_inner hT ht (χ a)

/-- **The Ricci flow form of the two-sided pullback.** If `h` is a Ricci flow on `T ⊇ (c, d)`,
`χ` a `C^∞` local diffeomorphism on an open set `U` with `χ^* h_r = g_r` on `U` at the open times
of `[c, d]`, then `w ∘ χ` solves the conjugate heat equation of `g` on `[c, d] × U` iff `w` solves
that of `h` on `[c, d] × χ(U)`. -/
theorem isConjugateHeatWithin_comp_iff_of_isRicciFlowOn {T : Set ℝ} (hh : IsRicciFlowOn h T)
    (hT : Ioo c d ⊆ T) (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ r ∈ Ioo c d, ∀ a ∈ U, ∀ v₁ v₂ : TangentSpace I a,
      (h r).inner (χ a) (mfderiv I J χ a v₁) (mfderiv I J χ a v₂) = (g r).inner a v₁ v₂)
    {w : ℝ → N → ℝ} :
    IsConjugateHeatWithin g c d U (fun t => w t ∘ χ) ↔ IsConjugateHeatWithin h c d (χ '' U) w :=
  isConjugateHeatWithin_comp_iff hU hχ hinner fun _ ht a _ =>
    hh.differentiableAt_inner hT ht (χ a)

end RicciFlow

end RicciFlow.Analysis.Heat.SmoothKernel
