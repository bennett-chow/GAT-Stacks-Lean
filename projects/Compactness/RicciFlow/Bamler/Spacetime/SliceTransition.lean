/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import RicciFlow.Geometry.Manifold.IsolatedPoints

/-!
# Slice transitions of regular charts (Claim 9.12.1, slice part)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1, and the remark after journal Definition 9.11.

Let `φ`, `ψ` be regular charts (journal Definition 9.11, `RegularChart`) of a metric flow and
`t` a time of both chart intervals. Where the slice maps `φ_t : M'_φ → X_t` and
`ψ_t : M'_ψ → X_t` have overlapping images, the **slice transition** `χ_t = ψ_t⁻¹ ∘ φ_t` is
defined on the open set of `y` with `φ(y, t) ∈ ψ(M'_ψ × I'_ψ)`.

## Main results

- `exists_sliceTransition`: `χ_t` exists on an open set, is continuous, and is locally
  distance-preserving from `(M'_φ, d_{g'_{φ,t}})` to `(M'_ψ, d_{g'_{ψ,t}})` (both slice maps are
  local isometries, Definition 9.11 (3)).
- `dim_eq_of_toSpaceTime_eq`: **`dim x` is well defined** (remark after Definition 9.11): two
  regular charts through a common point have the same dimension. Positive dimensions are compared
  by the local Myers–Steenrod theorem (`finrank_le_of_riemannianEDistOf_eq`); dimension `0` is
  separated from positive dimension by isolated points (`isOpen_singleton_of_eq_zero`,
  `not_isOpen_singleton_of_ne_zero`, module `RicciFlow.Geometry.Manifold.IsolatedPoints`).
- `exists_sliceTransition_isometry`: **each slice transition is a smooth isometry**: `χ_t` is a
  `C^∞` local diffeomorphism on its open domain with `χ_t^* g'_{ψ,t} = g'_{φ,t}` ("`χ''_t` is a
  family of isometries … so `χ''_t` is smooth" in the proof of Claim 9.12.1).
- `TransitionsTimeIndependent`: the remaining content of Claim 9.12.1, that the slice transitions
  do not depend on time near every point (`χ_t` constant in `t`; Bamler proves it with heat flows
  whose initial data form coordinates, Definition 9.11 (4), and parabolic regularity up to the
  initial time).
- `compatible_toRegularPartChart_of_transitionsTimeIndependent`: given this time independence, any
  two restricted regular charts are compatible product charts; hence
  `regularPartSpacetimeOfTransitionsTimeIndependent`: **journal Theorem 9.12(a) modulo the time
  independence of slice transitions**, which discharges the hypothesis `hcompat` of
  `regularPartSpacetime` (smoothness, isometry and local diffeomorphy of the transitions are
  proved here).
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

/-- **Slice transitions.** If `φ(y, t) = ψ(z, t)`, the slice transition `χ_t = ψ_t⁻¹ ∘ φ_t` is
defined and continuous on an open neighbourhood `U` of `y`, sends `y` to `z`, and is locally
distance-preserving from `d_{g'_{φ,t}}` to `d_{g'_{ψ,t}}` at every point of `U`. -/
theorem exists_sliceTransition (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    (htψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (hyz : φ.toSpaceTime (y, ⟨t, htφ⟩) = ψ.toSpaceTime (z, ⟨t, htψ⟩)) :
    ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier), IsOpen U ∧ y ∈ U ∧ χ y = z ∧
      ContinuousOn χ U ∧
      (∀ a ∈ U, φ.toSpaceTime (a, ⟨t, htφ⟩) = ψ.toSpaceTime (χ a, ⟨t, htψ⟩)) ∧
      ∀ a ∈ U, ∃ V ∈ 𝓝 a, ∀ b ∈ V, ∀ c ∈ V,
        riemannianEDistOf (ψ.metric t) (χ b) (χ c) = riemannianEDistOf (φ.metric t) b c := by
  classical
  have : Nonempty (ψ.Carrier × ψ.times) := ⟨(z, ⟨t, htψ⟩)⟩
  have hψe := ψ.isOpenEmbedding_toSpaceTime
  set e := hψe.toOpenPartialHomeomorph ψ.toSpaceTime with he
  set ι : φ.Carrier → F.SpaceTime := fun a => φ.toSpaceTime (a, ⟨t, htφ⟩) with hι
  have hιc : Continuous ι :=
    φ.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set U := ι ⁻¹' range ψ.toSpaceTime with hUdef
  have hU : IsOpen U := ψ.isOpen_range_toSpaceTime.preimage hιc
  set χ : φ.Carrier → ψ.Carrier := fun a => (e.symm (ι a)).1 with hχdef
  have hχe : ∀ a ∈ U, ψ.toSpaceTime (χ a, ⟨t, htψ⟩) = ι a := by
    intro a ha
    have h1 : ψ.toSpaceTime (e.symm (ι a)) = ι a := hψe.toOpenPartialHomeomorph_right_inv _ ha
    have h2 : (e.symm (ι a)).2 = ⟨t, htψ⟩ := by
      apply Subtype.ext
      exact congrArg (fun x : F.SpaceTime => (x.time : ℝ)) h1
    calc ψ.toSpaceTime (χ a, ⟨t, htψ⟩) = ψ.toSpaceTime (e.symm (ι a)) := by
          rw [← h2]
      _ = ι a := h1
  have hyU : y ∈ U := ⟨(z, ⟨t, htψ⟩), hyz.symm⟩
  have hχy : χ y = z := by
    change (e.symm (φ.toSpaceTime (y, ⟨t, htφ⟩))).1 = z
    rw [hyz, hψe.toOpenPartialHomeomorph_left_inv]
  have hχc : ContinuousOn χ U := by
    refine continuous_fst.comp_continuousOn (e.continuousOn_symm.comp hιc.continuousOn ?_)
    intro a ha
    rw [he, hψe.toOpenPartialHomeomorph_target]
    exact ha
  have hslice : ∀ a ∈ U, ψ.slice ⟨t, htψ⟩ (χ a) = φ.slice ⟨t, htφ⟩ a := by
    intro a ha
    have h := hχe a ha
    simp only [hι, toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  refine ⟨χ, U, hU, hyU, hχy, hχc, fun a ha => (hχe a ha).symm, fun a ha => ?_⟩
  obtain ⟨Vφ, hVφ, hisoφ⟩ := φ.localIsometry ⟨t, htφ⟩ a
  obtain ⟨Vψ, hVψ, hisoψ⟩ := ψ.localIsometry ⟨t, htψ⟩ (χ a)
  have hχa : ContinuousAt χ a := hχc.continuousAt (hU.mem_nhds ha)
  refine ⟨Vφ ∩ U ∩ χ ⁻¹' Vψ, inter_mem (inter_mem hVφ (hU.mem_nhds ha))
    (hχa.preimage_mem_nhds hVψ), fun b hb c hc => ?_⟩
  have h1 := hisoψ _ hb.2 _ hc.2
  have h2 := hisoφ _ hb.1.1 _ hc.1.1
  rw [hslice b hb.1.2, hslice c hc.1.2] at h1
  exact h1.symm.trans h2

/-- If `ψ` has dimension `0`, every regular chart through a point of `ψ` has dimension `0`: the
slice transition is continuous into a discrete space and injective, so the point is isolated. -/
theorem dim_eq_zero_of_toSpaceTime_eq (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    (htψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (hyz : φ.toSpaceTime (y, ⟨t, htφ⟩) = ψ.toSpaceTime (z, ⟨t, htψ⟩)) (hψ : ψ.dim = 0) :
    φ.dim = 0 := by
  obtain ⟨χ, U, hU, hyU, hχy, hχc, hχ, -⟩ := exists_sliceTransition φ ψ htφ htψ hyz
  by_contra hφ
  apply not_isOpen_singleton_of_ne_zero hφ y
  have hz : IsOpen ({z} : Set ψ.Carrier) := isOpen_singleton_of_eq_zero hψ z
  have hW : U ∩ χ ⁻¹' {z} ∈ 𝓝 y := inter_mem (hU.mem_nhds hyU)
    ((hχc.continuousAt (hU.mem_nhds hyU)).preimage_mem_nhds (hχy ▸ hz.mem_nhds rfl))
  have hsub : U ∩ χ ⁻¹' {z} ⊆ {y} := by
    rintro b ⟨hbU, hbz⟩
    have h1 := hχ b hbU
    rw [show χ b = z from hbz, ← hyz] at h1
    exact congrArg Prod.fst (φ.injective_toSpaceTime h1)
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  rw [mem_singleton_iff.1 hb]
  exact mem_of_superset hW hsub

/-- Positive-dimensional regular charts through a common point: `dim φ ≤ dim ψ` (local
Myers–Steenrod applied to the slice transition). -/
theorem dim_le_of_toSpaceTime_eq (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    (htψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (hyz : φ.toSpaceTime (y, ⟨t, htφ⟩) = ψ.toSpaceTime (z, ⟨t, htψ⟩)) (hφ : φ.dim ≠ 0)
    (hψ : ψ.dim ≠ 0) : φ.dim ≤ ψ.dim := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hφ⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hψ⟩
  obtain ⟨χ, U, -, hyU, -, -, -, hloc⟩ := exists_sliceTransition φ ψ htφ htψ hyz
  obtain ⟨V, hV, hd⟩ := hloc y hyU
  have h := finrank_le_of_riemannianEDistOf_eq (φ.metric t) (ψ.metric t) hV hd
  simpa only [finrank_euclideanSpace_fin] using h

/-- **`dim x` is well defined** (remark after journal Definition 9.11): two regular charts
through a common point have the same dimension. -/
theorem dim_eq_of_toSpaceTime_eq (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    (htψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (hyz : φ.toSpaceTime (y, ⟨t, htφ⟩) = ψ.toSpaceTime (z, ⟨t, htψ⟩)) : φ.dim = ψ.dim := by
  by_cases hψ : ψ.dim = 0
  · rw [hψ, dim_eq_zero_of_toSpaceTime_eq φ ψ htφ htψ hyz hψ]
  by_cases hφ : φ.dim = 0
  · exact absurd (dim_eq_zero_of_toSpaceTime_eq ψ φ htψ htφ hyz.symm hφ) hψ
  exact le_antisymm (dim_le_of_toSpaceTime_eq φ ψ htφ htψ hyz hφ hψ)
    (dim_le_of_toSpaceTime_eq ψ φ htψ htφ hyz.symm hψ hφ)

/-- **Slice transitions are smooth isometries** (proof of Claim 9.12.1, first step, with the
local Myers–Steenrod theorem). If `φ(y, t) = ψ(z, t)`, then `dim φ = dim ψ` and the slice
transition `χ_t = ψ_t⁻¹ ∘ φ_t` is, on an open neighbourhood `U` of `y`, a `C^∞` local
diffeomorphism with `χ_t(y) = z` and `χ_t^* g'_{ψ,t} = g'_{φ,t}`. -/
theorem exists_sliceTransition_isometry (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    (htψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (hyz : φ.toSpaceTime (y, ⟨t, htφ⟩) = ψ.toSpaceTime (z, ⟨t, htψ⟩)) :
    φ.dim = ψ.dim ∧ ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier), IsOpen U ∧ y ∈ U ∧
      χ y = z ∧ (∀ a ∈ U, φ.toSpaceTime (a, ⟨t, htφ⟩) = ψ.toSpaceTime (χ a, ⟨t, htψ⟩)) ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) a,
        (ψ.metric t).inner (χ a) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a w) = (φ.metric t).inner a v w := by
  have hdim := dim_eq_of_toSpaceTime_eq φ ψ htφ htψ hyz
  obtain ⟨χ, U, hU, hyU, hχy, hχc, hχ, hloc⟩ := exists_sliceTransition φ ψ htφ htψ hyz
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
  -- smoothness, isometry and injectivity of the differential on `U`
  have key : ContMDiffOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      (∀ a ∈ U, Function.Injective (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a)) ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) a,
        (ψ.metric t).inner (χ a) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a w) = (φ.metric t).inner a v w := by
    by_cases hφ : φ.dim = 0
    · have hsub := subsingleton_euclideanSpace_of_eq_zero hφ
      refine ⟨fun a _ => ?_, fun a _ => ?_, fun a _ v w => ?_⟩
      · have hev : χ =ᶠ[𝓝 a] fun _ => χ a :=
          Filter.eventually_of_mem ((isOpen_singleton_of_eq_zero hφ a).mem_nhds rfl)
            fun b hb => by rw [mem_singleton_iff.1 hb]
        exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
      · intro v w _
        exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin φ.dim)) v w
      · have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin φ.dim)) _ _
        subst hv
        simp only [map_zero, zero_apply]
    · have hψ : ψ.dim ≠ 0 := hdim ▸ hφ
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hφ⟩
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hψ⟩
      obtain ⟨hsm, hiso⟩ :=
        contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq (φ.metric t)
          (ψ.metric t) hloc
      refine ⟨hsm, fun a ha => ?_, hiso⟩
      obtain ⟨V, hV, hd⟩ := hloc a ha
      exact injective_mfderiv_of_riemannianEDistOf_eq (φ.metric t) (ψ.metric t) hV hd
  obtain ⟨hsm, hinj, hiso⟩ := key
  refine ⟨hdim, χ, U, hU, hyU, hχy, hχ, ?_, hiso⟩
  rintro ⟨a, ha⟩
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU ha hsm (isInvertible_of_injective_of_finrank_eq hrank (hinj a ha))

end RegularChart

/-- **The remaining content of Claim 9.12.1: slice transitions do not depend on time.** For any
two regular charts with `φ(y, t) = ψ(z, t)`, `t` in the relative interiors (`openTimes`) of both
chart intervals, there are a map `χ`, a neighbourhood `U` of `y` and a neighbourhood `J` of `t`
in `I` such that `φ(a, s) = ψ(χ(a), s)` for all `a ∈ U` and all
`s ∈ J` in both chart intervals ("`χ_t` is constant in `t`"). Bamler derives this from
Definition 9.11 (4): heat flows whose initial data are coordinates pull back, by both charts, to
smooth solutions up to the initial time (parabolic regularity), so `∂_t (u_{2,t} ∘ χ_t) =
(∂_t u_{2,t}) ∘ χ_t`. -/
def TransitionsTimeIndependent (F : MetricFlow.{u} I) : Prop :=
  ∀ (φ ψ : F.RegularChart) (y : φ.Carrier) (z : ψ.Carrier) (t : ℝ) (htφ : t ∈ φ.openTimes)
    (htψ : t ∈ ψ.openTimes), φ.toSpaceTime (y, ⟨t, htφ.1⟩) = ψ.toSpaceTime (z, ⟨t, htψ.1⟩) →
    ∃ χ : φ.Carrier → ψ.Carrier, ∃ U ∈ 𝓝 y, ∃ J ∈ 𝓝[I] t, ∀ a ∈ U, ∀ (s : ℝ)
      (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), s ∈ J →
        φ.toSpaceTime (a, ⟨s, hsφ⟩) = ψ.toSpaceTime (χ a, ⟨s, hsψ⟩)

namespace RegularChart

/-- **Claim 9.12.1 from the time independence of slice transitions.** If slice transitions do not
depend on time, any two restricted regular charts are compatible product charts: the transition
is `(y, s) ↦ (χ_t(y), s)` with `χ_t` a `C^∞` local diffeomorphism pulling `g'_{ψ,s}` back to
`g'_{φ,s}` at every nearby time `s` (`exists_sliceTransition_isometry` at each time `s`). -/
theorem compatible_toRegularPartChart_of_transitionsTimeIndependent
    (hF : F.TransitionsTimeIndependent) (φ ψ : F.RegularChart) :
    φ.toRegularPartChart.Compatible ψ.toRegularPartChart := by
  rintro ⟨y, ⟨t, htφ', htφI⟩⟩ ⟨z, ⟨t', htψ', htψI⟩⟩ hpq
  have hpq' : φ.toSpaceTime (y, ⟨t, htφ'⟩) = ψ.toSpaceTime (z, ⟨t', htψ'⟩) :=
    congrArg Subtype.val hpq
  have htt' : t' = t := (congrArg (fun x : F.SpaceTime => (x.time : ℝ)) hpq').symm
  subst htt'
  obtain ⟨-, χ, U₀, hU₀, hyU₀, hχy, hχ, hdiff, -⟩ :=
    exists_sliceTransition_isometry φ ψ htφ' htψ' hpq'
  obtain ⟨χ', U', hU', J, hJ, hχ'⟩ := hF φ ψ y z t' ⟨htφ', htφI⟩ ⟨htψ', htψI⟩ hpq'
  have htJ : t' ∈ J := mem_of_mem_nhdsWithin (φ.times_subset htφ') hJ
  -- `χ'` agrees with the slice transition at time `t'` on `U' ∩ U₀`
  have hagree : ∀ a ∈ U' ∩ U₀, χ' a = χ a := by
    intro a ha
    have h := (hχ' a ha.1 t' htφ' htψ' htJ).symm.trans (hχ a ha.2)
    exact congrArg Prod.fst (ψ.injective_toSpaceTime h)
  set U := interior U' ∩ U₀ with hUdef
  have hUopen : IsOpen U := isOpen_interior.inter hU₀
  have hyU : y ∈ U := ⟨mem_interior_iff_mem_nhds.2 hU', hyU₀⟩
  have hUsub : U ⊆ U' ∩ U₀ := fun a ha => ⟨interior_subset ha.1, ha.2⟩
  set J' := J ∩ φ.openTimes ∩ ψ.openTimes with hJ'def
  have hJ' : J' ∈ 𝓝[I] t' :=
    inter_mem (inter_mem hJ (φ.openTimes_mem_nhdsWithin t' ⟨htφ', htφI⟩))
      (ψ.openTimes_mem_nhdsWithin t' ⟨htψ', htψI⟩)
  have hform : ∀ a ∈ U, ∀ (s : ℝ) (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), s ∈ J →
      φ.toSpaceTime (a, ⟨s, hsφ⟩) = ψ.toSpaceTime (χ a, ⟨s, hsψ⟩) := by
    intro a ha s hsφ hsψ hsJ
    rw [← hagree a (hUsub ha)]
    exact hχ' a (hUsub ha).1 s hsφ hsψ hsJ
  refine ⟨χ, U, J', hUopen, hyU, hχy, hJ', fun s hs => hs.1.2, fun s hs => hs.2,
    fun x => hdiff ⟨x.1, (hUsub x.2).2⟩, ?_, ?_⟩
  · intro s hs
    have main : ∀ a : φ.Carrier, a ∈ U → ∀ v w : TangentSpace (𝓡 φ.dim) a,
        (ψ.metric s).inner (χ a) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a w) = (φ.metric s).inner a v w := by
      intro a ha v w
      obtain ⟨-, χs, Us, hUs, haUs, hχsa, hχs, -, hisos⟩ :=
        exists_sliceTransition_isometry φ ψ hs.1.2.1 hs.2.1 (hform a ha s _ _ hs.1.1)
      have hev : χ =ᶠ[𝓝 a] χs := by
        filter_upwards [hUopen.mem_nhds ha, hUs.mem_nhds haUs] with b hbU hbUs
        have h := (hform b hbU s hs.1.2.1 hs.2.1 hs.1.1).symm.trans (hχs b hbUs)
        exact congrArg Prod.fst (ψ.injective_toSpaceTime h)
      have hmv : mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v = mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χs a v := by
        rw [hev.mfderiv_eq]
        rfl
      have hmw : mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a w = mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χs a w := by
        rw [hev.mfderiv_eq]
        rfl
      have h := hisos a haUs v w
      rw [hχsa] at h
      rw [hmv, hmw]
      exact h
    exact main
  · intro a ha s hsφ hsψ hsJ
    exact Subtype.ext (hform a ha s hsφ.1 hsψ.1 hsJ.1.1)

end RegularChart

/-- **Journal Theorem 9.12(a) modulo the time independence of slice transitions.** If slice
transitions of regular charts do not depend on time (`TransitionsTimeIndependent`, the remaining
content of Claim 9.12.1), the regular part `R` of a metric flow over a non-degenerate interval,
with the restricted regular charts as atlas, is a Ricci flow spacetime. The smoothness, the
isometry property and the local diffeomorphy of the transitions are proved
(`RegularChart.exists_sliceTransition_isometry`).

Second countability of `R`, which journal Theorem 9.12(a) also asserts, is not part of
`RicciFlowSpacetime` and is not encoded here. It is proved separately, under the same hypotheses
`hI` and `hIn` and without time independence, by
`secondCountableTopology_regularPart_of_ordConnected` (module `RegularPartSecondCountable`). -/
def regularPartSpacetimeOfTransitionsTimeIndependent (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (hF : F.TransitionsTimeIndependent) :
    RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetime hI hIn
    (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hF)

/-- The atlas of the conditional regular-part spacetime: the restricted regular charts. -/
theorem regularPartSpacetimeOfTransitionsTimeIndependent_atlas {hI : I.OrdConnected}
    {hIn : I.Nontrivial} {hF : F.TransitionsTimeIndependent} :
    (F.regularPartSpacetimeOfTransitionsTimeIndependent hI hIn hF).atlas =
      range RegularChart.toRegularPartChart :=
  rfl

end Bamler.MetricFlow

end
