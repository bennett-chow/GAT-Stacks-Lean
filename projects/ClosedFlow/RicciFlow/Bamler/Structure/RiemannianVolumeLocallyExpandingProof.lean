/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxLiouvilleSplit
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LipschitzImagePortC11X
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenRestrictionVolume
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Topology.SigmaCompactOpen

/-! # (b-ii-3) a locally expanding open embedding does not decrease Riemannian volume

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
This file proves the generic node (b-ii-3) `RiemannianVolumeLeImageOfLocallyExpandingStatement`
(`Thm1569FlowBoxLiouvilleSplit.lean`) in positive dimension and reduces dimension `0` to one
named child:

* compact sets, positive dimension (PROVED, `riemannianVolume_le_image_of_locallyExpanding_pos`):
  `Φ` is a homeomorphism of `V` onto the open set `W = Φ(V)`, and `Φ⁻¹ : W → M` is locally
  nonexpanding from the restricted metric `h|_W` (whose distance dominates `d_h`,
  `riemannianEDistOf_le_restrictOpen`) to `g`; the nonexpanding image bound
  `riemannianVolumeMeasure_image_le_of_locally_nonexpanding` gives
  `|K|_g ≤ |Φ(K)|_{h|_W} = |Φ(K)|_h` (`riemannianVolumeMeasure_restrictOpen_apply`).
* compact sets, dimension `0` (child `RiemannianVolumeLeImageDimZeroStatement`).
* Borel sets (PROVED, `riemannianVolumeLeImageOfLocallyExpanding_of_dimZero`): inner regularity
  of the σ-finite volume measure on the σ-compact metrizable manifold `M`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Compact sets, positive dimension.** A map which is continuous, injective and open on the
open set `V ⊆ M` and locally distance-expanding there does not decrease the Riemannian volume of
compact subsets of `V`, when `M` and `N` have the same positive dimension. -/
theorem riemannianVolume_le_image_of_locallyExpanding_pos {m : ℕ} [NeZero m] {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 m) M)
    (h : SmoothRiemannianMetric (𝓡 m) N) {V : Set M} {Φ : M → N} (hV : IsOpen V)
    (hΦ : ContinuousOn Φ V) (hinj : InjOn Φ V) (hopen : ∀ U ⊆ V, IsOpen U → IsOpen (Φ '' U))
    (hexp : ∀ p ∈ V, ∃ U ∈ 𝓝 p, U ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (I := 𝓡 m) g a b ≤ riemannianEDistOf (I := 𝓡 m) h (Φ a) (Φ b))
    {K : Set M} (hKV : K ⊆ V) (hK : IsCompact K) :
    riemannianVolumeMeasure (𝓡 m) M g K ≤ riemannianVolumeMeasure (𝓡 m) N h (Φ '' K) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | ⟨p₀, -⟩
  · rw [hKe, measure_empty]
    exact zero_le
  have _ : Nonempty M := ⟨p₀⟩
  have _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne m⟩
  let W : Opens N := ⟨Φ '' V, hopen V subset_rfl hV⟩
  have _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 m) W.isOpen)
  let ψ : N → M := Function.invFunOn Φ V
  have hψΦ (x : M) (hx : x ∈ V) : ψ (Φ x) = x := hinj.leftInvOn_invFunOn hx
  have hψV (y : N) (hy : y ∈ Φ '' V) : ψ y ∈ V := Function.invFunOn_mem hy
  have hΦψ (y : N) (hy : y ∈ Φ '' V) : Φ (ψ y) = y := Function.invFunOn_eq hy
  have hcont : Continuous (fun y : W => ψ y) := by
    rw [continuous_def]
    intro O hO
    have hpre : (fun y : W => ψ y) ⁻¹' O = Subtype.val ⁻¹' (Φ '' (O ∩ V)) := by
      ext ⟨y, hy⟩
      simp only [mem_preimage]
      constructor
      · intro hyO
        exact ⟨ψ y, ⟨hyO, hψV y hy⟩, hΦψ y hy⟩
      · rintro ⟨x, ⟨hxO, hxV⟩, rfl⟩
        rw [hψΦ x hxV]
        exact hxO
    rw [hpre]
    exact (hopen _ inter_subset_right (hO.inter hV)).preimage continuous_subtype_val
  let f : C(W, M) := ⟨fun y => ψ y, hcont⟩
  let K' : Set W := Subtype.val ⁻¹' (Φ '' K)
  have hvalK' : Subtype.val '' K' = Φ '' K := by
    ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · intro hy
      exact ⟨⟨y, image_mono hKV hy⟩, hy, rfl⟩
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff, hvalK']
    exact hK.image_of_continuousOn (hΦ.mono hKV)
  have hfK' : f '' K' = K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨z, hzK, hzy⟩, rfl⟩
      change ψ y ∈ K
      have hzy' : Φ z = y := hzy
      rw [← hzy', hψΦ z (hKV hzK)]
      exact hzK
    · intro hx
      refine ⟨⟨Φ x, x, hKV hx, rfl⟩, ⟨x, hx, rfl⟩, ?_⟩
      exact hψΦ x (hKV hx)
  have key := Integral.Measure.riemannianVolumeMeasure_image_le_of_locally_nonexpanding
    (h.restrictOpen (I := 𝓡 m) W) g f hK' ?_
  · rw [hfK', PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_restrictOpen_apply,
      hvalK'] at key
    exact key
  rintro ⟨y, hyW⟩ ⟨x, hxK, rfl⟩
  obtain ⟨U, hU, hUV, hUexp⟩ := hexp x (hKV hxK)
  have hOV : interior U ⊆ V := interior_subset.trans hUV
  have hO : IsOpen (Φ '' interior U) := hopen _ hOV isOpen_interior
  refine ⟨Subtype.val ⁻¹' (Φ '' interior U), (hO.preimage continuous_subtype_val).mem_nhds
    ⟨x, mem_interior_iff_mem_nhds.mpr hU, rfl⟩, ?_⟩
  rintro ⟨_, hya⟩ ⟨a, haO, rfl⟩ ⟨_, hyb⟩ ⟨b, hbO, rfl⟩
  change riemannianEDistOf (I := 𝓡 m) g (ψ (Φ a)) (ψ (Φ b)) ≤ _
  rw [hψΦ a (hOV haO), hψΦ b (hOV hbO)]
  exact (hUexp a (interior_subset haO) b (interior_subset hbO)).trans
    (riemannianEDistOf_le_restrictOpen h W ⟨Φ a, hya⟩ ⟨Φ b, hyb⟩)

/-- **(b-ii-3-0) child: dimension `0`.** For `0`-dimensional manifolds `M`, `N` (discrete, every
chart source a single point) with Riemannian metrics `g`, `h`, a map `Φ : M → N` injective on a
compact `K ⊆ M` satisfies `|K|_g ≤ |Φ(K)|_h`.

*Why true.* The model space `EuclideanSpace ℝ (Fin 0)` is a point, so each chart source is a
singleton, `M` and `N` are discrete and the compact `K` is finite. The density of a `0 × 0` Gram
matrix is `1` and the partition of unity sums to `1`, so every singleton has the same volume
`c = modelHaar {0}` in `(M, g)` and in `(N, h)`; hence `|K|_g = c · #K = c · #Φ(K) = |Φ(K)|_h`.
Est. 60–100 lines (`riemannianVolumeMeasure_apply_eq_chart_of_subset_source`, chart-local measure
of a point). -/
def RiemannianVolumeLeImageDimZeroStatement : Prop :=
  ∀ (M N : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [IsManifold (𝓡 0) ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 0) M)
    (h : SmoothRiemannianMetric (𝓡 0) N) (Φ : M → N) (K : Set M),
    IsCompact K → InjOn Φ K →
      riemannianVolumeMeasure (𝓡 0) M g K ≤ riemannianVolumeMeasure (𝓡 0) N h (Φ '' K)

/-- **Compact sets, all dimensions, over the dimension-`0` child.** -/
theorem riemannianVolume_le_image_of_locallyExpanding_compact
    (h0 : RiemannianVolumeLeImageDimZeroStatement.{u}) {m : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 m) M)
    (h : SmoothRiemannianMetric (𝓡 m) N) {V : Set M} {Φ : M → N} (hV : IsOpen V)
    (hΦ : ContinuousOn Φ V) (hinj : InjOn Φ V) (hopen : ∀ U ⊆ V, IsOpen U → IsOpen (Φ '' U))
    (hexp : ∀ p ∈ V, ∃ U ∈ 𝓝 p, U ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (I := 𝓡 m) g a b ≤ riemannianEDistOf (I := 𝓡 m) h (Φ a) (Φ b))
    {K : Set M} (hKV : K ⊆ V) (hK : IsCompact K) :
    riemannianVolumeMeasure (𝓡 m) M g K ≤ riemannianVolumeMeasure (𝓡 m) N h (Φ '' K) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact h0 M N g h Φ K hK (hinj.mono hKV)
  · have _ : NeZero m := ⟨hm.ne'⟩
    exact riemannianVolume_le_image_of_locallyExpanding_pos g h hV hΦ hinj hopen hexp hKV hK

/-- **(b-ii-3) over the dimension-`0` child.** Inner regularity of the σ-finite Riemannian
volume on the σ-compact metrizable manifold `M` reduces Borel `D ⊆ V` to compact `K ⊆ D`. -/
theorem riemannianVolumeLeImageOfLocallyExpanding_of_dimZero
    (h0 : RiemannianVolumeLeImageDimZeroStatement.{u}) :
    RiemannianVolumeLeImageOfLocallyExpandingStatement.{u} := by
  intro m₁ m₂ hm M N _ _ _ _ _ _ _ _ _ _ g h V Φ hV hΦ hinj hopen hexp D hDV hD
  subst hm
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : MetrizableSpace M := Manifold.metrizableSpace (𝓡 m₁) M
  have _ : SigmaFinite (riemannianVolumeMeasure (𝓡 m₁) M g) :=
    Integral.Measure.riemannianVolumeMeasure_sigmaFinite g
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨K, hKD, hKc, hrK⟩ := hD.exists_lt_isCompact hr
  exact hrK.trans_le ((riemannianVolume_le_image_of_locallyExpanding_compact h0 g h hV hΦ hinj
    hopen hexp (hKD.trans hDV) hKc).trans (measure_mono (image_mono hKD)))

end RicciFlow.Bamler.Structure
