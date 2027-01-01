/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Claim229aPrime
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Geometry.Manifold.IsolatedPoints
import DifferentialGeometry.Geometry.Measure.LocalIsometryOn

/-! # The regular slice volume is at most the `g_X`-volume of the image in `ℛ*_X`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 22.9(a), l.7597, reading
the volume bound (22.5′) of Lemma 22.2 (l.7491–7527) through `ℛ_s ≅ ℛ*_X` (l.7562–7566).

* `box216RegSliceVolumeTransfer` (**proved**): `Box216RegSliceVolumeTransferStatement`.

The proof: every chart `φ_j` of the regular atlas defined at `s` has a lift `ψ_j : M'_j → ℛ*_X`
with `ι ∘ ψ_j = φ_s ∘ φ_j(·, s)`, locally distance-preserving (`regular_metric`). The right
side is an open embedding into `X` (the chart slice map is one at the left-accumulation time
`s`), so `ψ_j` is an open embedding into `ℛ*_X`. Its dimension is `n`: `≤` by local
Myers–Steenrod applied to `ψ_j`, `≥` by the same applied to its inverse on the open image, and a
`0`-dimensional chart would give an open point of the `n`-manifold `ℛ*_X`. So `ψ_j` is a smooth
injective local isometry and preserves volume. The images `ψ_j(U_j)` are pairwise disjoint and
lie in `ι⁻¹(φ_s(A))`. The hypothesis `Ric = 0` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- A lift `ψ : C → R` of an open embedding `θ : C → X` through an open embedding `ι : R → X`,
locally distance-preserving, into a manifold of positive dimension `n`, preserves the volume of
open sets, and maps open sets to open sets. -/
private theorem volume_eq_image_of_lift {m n : ℕ} {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] {R : Type*} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) R] [IsManifold (𝓡 n) ∞ R] [T2Space R]
    [SigmaCompactSpace R] {X : Type*} [TopologicalSpace X]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (hn : n ≠ 0)
    {θ : C → X} (hθ : IsOpenEmbedding θ) {ι : R → X} (hι : IsOpenEmbedding ι) {ψ : C → R}
    (hψ : ∀ y, ι (ψ y) = θ y)
    (hloc : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = riemannianEDistOf g (ψ a) (ψ b))
    {V : Set C} (hV : IsOpen V) :
    riemannianVolumeMeasure (𝓡 m) C g' V = riemannianVolumeMeasure (𝓡 n) R g (ψ '' V) ∧
      IsOpen (ψ '' V) := by
  have hinj : Function.Injective ψ := fun a b h => hθ.injective (by rw [← hψ, ← hψ, h])
  have himg : ∀ W, ψ '' W = ι ⁻¹' (θ '' W) := by
    intro W
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (hψ w).symm⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, hι.injective ((hψ w).trans hx)⟩
  have hψo : IsOpenMap ψ := fun W hW =>
    (himg W) ▸ (hθ.isOpenMap W hW).preimage hι.continuous
  refine ⟨?_, hψo V hV⟩
  rcases isEmpty_or_nonempty C with hC | hC
  · rw [Set.eq_empty_of_isEmpty V, image_empty]
    simp
  have hmn : m = n := by
    by_cases hm : m = 0
    · have a : C := hC.some
      have h := hψo _ (isOpen_singleton_of_eq_zero (X := C) hm a)
      rw [image_singleton] at h
      exact absurd h (not_isOpen_singleton_of_ne_zero (X := R) hn (ψ a))
    · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hm⟩
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
      have a : C := hC.some
      obtain ⟨U, hU, hd⟩ := hloc a
      have h1 := finrank_le_of_riemannianEDistOf_eq g' g hU
        (fun x hx y hy => (hd x hx y hy).symm)
      classical
      let χ : R → C := Function.invFun ψ
      have hχ : ∀ y, χ (ψ y) = y := Function.leftInverse_invFun hinj
      have hU' : ψ '' interior U ∈ 𝓝 (ψ a) :=
        (hψo _ isOpen_interior).mem_nhds ⟨a, mem_interior_iff_mem_nhds.2 hU, rfl⟩
      have h2 := finrank_le_of_riemannianEDistOf_eq g g' (f := χ) hU' (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hχ, hχ]
        exact hd x (interior_subset hx) y (interior_subset hy))
      simp only [finrank_euclideanSpace_fin] at h1 h2
      omega
  subst hmn
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  have hloc' : ∀ x ∈ (univ : Set C), ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W,
      riemannianEDistOf g (ψ a) (ψ b) = riemannianEDistOf g' a b := fun x _ => by
    obtain ⟨U, hU, hd⟩ := hloc x
    exact ⟨U, hU, fun a ha b hb => (hd a ha b hb).symm⟩
  have hdiff := isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq g' g rfl isOpen_univ hloc'
  have hiso := (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq g' g hloc').2
  let _ : MeasurableSpace C := borel C
  have _ : BorelSpace C := ⟨rfl⟩
  exact
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry
    g' g ψ ⊤ (by simpa using hdiff) hinj.injOn (fun x _ v w => (hiso x trivial v w).symm)
    hV.measurableSet (subset_univ _)

/-- **The lift of one regular chart at time `s`**: a map `ψ : M' → ℛ*_X` with
`φ(y, s) = (s, φ_s⁻¹(ι(ψ y)))`, which preserves the volume of the open set `U` and maps it to an
open set. -/
private theorem exists_chart_lift {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (S : Box216Star L) (s : L.limit.times)
    {φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time}
    (hφ : φ ∈ L.regSpacetime.atlas) (ht : (s : ℝ) ∈ φ.times) {U : Set φ.Carrier}
    (hU : IsOpen U) :
    ∃ ψ : φ.Carrier → S.R,
      (∀ y, ((φ (y, ⟨s, ht⟩) : L.flow.regularPart) : L.flow.SpaceTime) =
        ⟨s, (S.Sm.slice s).symm (S.ι (ψ y))⟩) ∧
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) U =
        riemannianVolumeMeasure (𝓡 n) S.R S.g (ψ '' U) ∧ IsOpen (ψ '' U) := by
  obtain ⟨ψ, hψι, hψloc⟩ := S.regular_metric φ hφ ⟨s, ht⟩
  change φ ∈ range RegularChart.toRegularPartChart at hφ
  obtain ⟨c, rfl⟩ := hφ
  have hIl : ∀ r ∈ L.limit.times, ∃ r' ∈ L.limit.times, r' < r := by
    intro r hr
    obtain ⟨r', hr', hlt⟩ := limitTimes_leftOpen Tinf r (L.limit.subset hr)
    exact ⟨r', L.fullyDefined hr', hlt⟩
  have hacc : IsLeftAccumulationTime L.limit.times (s : ℝ) :=
    isLeftAccumulationTime_of_leftOpen L.ordConnected hIl s.2
  let θ : c.Carrier → S.X := fun y => S.Sm.slice s (c.slice ⟨s, ht.1⟩ y)
  have hθ : IsOpenEmbedding θ :=
    (S.Sm.slice s).toHomeomorph.isOpenEmbedding.comp
      (c.isOpenEmbedding_slice_of_leftAccumulation ⟨s, ht.1⟩ hacc)
  have hψθ : ∀ y, S.ι (ψ y) = θ y := fun y => hψι y
  refine ⟨ψ, fun y => ?_, volume_eq_image_of_lift (c.metric s) S.g (NeZero.ne n) hθ
    S.isOpenEmbedding hψθ hψloc hU⟩
  rw [hψθ y]
  change (⟨s, c.slice ⟨s, ht.1⟩ y⟩ : L.flow.SpaceTime) = _
  simp [θ]

/-- **Claim 22.9(a), volume transfer** (`Box216RegSliceVolumeTransferStatement`): for every
`A ⊆ 𝒳_s`, `|A ∩ ℛ_s|_{g_s} ≤ |ι⁻¹(φ_s(A))|_{g_X}`. -/
theorem box216RegSliceVolumeTransfer : Box216RegSliceVolumeTransferStatement := by
  intro n _ Y₀ τ₀ Tinf L _ S s A
  classical
  let _ : MeasurableSpace S.R := borel S.R
  have _ : BorelSpace S.R := ⟨rfl⟩
  unfold NoncollapsedRFLimit.regSliceVolume RicciFlowSpacetime.sliceVolume
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hS => iSup_le fun hd => ?_
  choose ψ hrel hvol hopen using fun j => exists_chart_lift S s (hφ j) (ht j) (hU j)
  have hdisj : Pairwise fun i j => Disjoint (ψ i '' U i) (ψ j '' U j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine disjoint_left.mp (hd hij) ⟨a, ha, ht i, rfl⟩ ⟨b, hb, ht j, ?_⟩
    exact Subtype.ext (by rw [hrel j b, hab, hrel i a])
  have hsub : (⋃ j, ψ j '' U j) ⊆ S.ι ⁻¹' (S.Sm.slice s '' A) := by
    rintro _ hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨w, hw, hwe⟩ := hS j ⟨y, hy, ht j, rfl⟩
    rw [hrel j y] at hwe
    simp only [SpaceTime.mk.injEq, heq_eq_eq, true_and] at hwe
    exact ⟨w, hw, by rw [← hwe, IsometryEquiv.apply_symm_apply]⟩
  calc
    (∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric s) (U j)) =
        ∑ j, riemannianVolumeMeasure (𝓡 n) S.R S.g (ψ j '' U j) :=
      Finset.sum_congr rfl fun j _ => hvol j
    _ = riemannianVolumeMeasure (𝓡 n) S.R S.g (⋃ j, ψ j '' U j) := by
      rw [measure_iUnion hdisj fun j => (hopen j).measurableSet, tsum_fintype]
    _ ≤ _ := measure_mono hsub

end RicciFlow.Bamler.Structure
