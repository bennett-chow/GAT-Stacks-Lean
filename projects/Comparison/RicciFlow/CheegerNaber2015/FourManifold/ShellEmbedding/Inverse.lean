/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.InverseMetric

/-! Smooth local inverses over compact sets of an arbitrary smooth regular model. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ}
local notation "E" => Coordinates n
variable {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {J : Type*} {C : RegularChartFamily J N M g} {P : ∀ i, M i → N} {O L : Set N}

omit [IsManifold (𝓡 n) ∞ N] in
theorem RegularChartFamily.IsLocalComparison.eventually_invertible_on_window [Finite J]
    (h : C.IsLocalComparison P O) (hL : IsCompact L) (hLO : L ⊆ O) :
    ∀ᶠ i in atTop, ∀ j, ∀ z ∈ C.compactWindow L j,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (P i) (C.chart j i z) ∧
        (mfderiv (𝓡 n) (𝓡 n) (P i) (C.chart j i z)).IsInvertible := by
  apply eventually_all.mpr
  intro j
  let K := C.compactWindow L j
  let e : PartialDiffeomorph (𝓡 n) (𝓡 n) E N ∞ :=
    { C.model j with contMDiffOn_toFun := C.smooth j, contMDiffOn_invFun := C.smooth_inverse j }
  obtain ⟨hsm,_,_,hD⟩ := h.estimates j K (C.isCompact_compactWindow hL j)
    (C.compactWindow_subset j) (fun _ hz => hLO hz.2)
  have hI : (ContinuousLinearMap.id ℝ E).IsInvertible := ⟨.refl ℝ E,rfl⟩
  obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.mp hI.eventually_nhds
  filter_upwards [hsm,Metric.tendstoUniformlyOn_iff.mp hD ε hε] with i hi hDi
  intro z hz
  let φ := C.chart j i
  let p := P i
  have hφ := (C.harmonic j i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) (C.compactWindow_subset j hz)))
  have hp := (hi z hz).1
  have hψ := e.symm.isLocalDiffeomorphAt _ _ _ (hi z hz).2
  have he := mfderiv_comp z
    ((hψ.mdifferentiableAt (by simp)).comp _ (hp.mdifferentiableAt (by simp)))
    (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,mfderiv_comp _ (hψ.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))] at he
  have ht : (fderiv ℝ ((C.model j).symm ∘ p ∘ φ) z).IsInvertible :=
    hεI (mem_ball.mpr (by simpa only [dist_comm] using hDi z hz))
  have hs : Surjective (mfderiv (𝓡 n) (𝓡 n) p (φ z)) := by
    intro w
    let B := mfderiv (𝓡 n) (𝓡 n) e.symm (p (φ z))
    obtain ⟨a,ha⟩ := ht.bijective.surjective (B w)
    refine ⟨mfderiv (𝓡 n) (𝓡 n) φ z a, (hψ.isInvertible_mfderiv (by simp)).bijective.injective ?_⟩
    exact (DFunLike.congr_fun he a).symm.trans ha
  exact ⟨hp,(show (mfderiv (𝓡 n) (𝓡 n) p (φ z)).IsInvertible from
    ⟨(LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
      ).toContinuousLinearEquiv,rfl⟩)⟩

omit [IsManifold (𝓡 n) ∞ N] [∀ i, IsManifold (𝓡 n) ∞ (M i)] in
private theorem smooth_inverse_of_local_comparison {i : ℕ} {e : OpenPartialHomeomorph N (M i)}
    {p : M i → N} (hp : (e.symm : M i → N) = p) {y : N} (hy : y ∈ e.source)
    (h : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ p (e y)) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ e y := by
  have heq (t : N) (ht : t ∈ e.source) : p (e t) = t := hp ▸ e.left_inv ht
  have hsm := h.contMDiffOn_localInverse.contMDiffAt
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  rw [heq y hy] at hsm
  apply hsm.congr_of_eventuallyEq
  filter_upwards [(e.continuousAt hy).preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target), e.open_source.mem_nhds hy]
    with t ht hts
  exact (h.localInverse_left_inv ht).symm.trans (congrArg h.localInverse (heq t hts))

variable [Finite J] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]

/-- On the entire buffered window the common comparison is a smooth partial diffeomorphism.
Its inverse is the single original-to-model map, including across chart overlaps. -/
theorem RegularChartFamily.IsLocalComparison.eventually_diffeomorph_on_window
    (h : C.IsLocalComparison P O) (ho : IsOpen O) (hL : IsCompact L) {S : Set N}
    (hSL : S ⊆ interior L) (hLO : L ⊆ O) (hS : IsCompact S)
    (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph (𝓡 n) (𝓡 n) N (M i) ∞,
      e.target = C.sourceWindow L i ∧ (e.symm : M i → N) = P i ∧ S ⊆ e.source ∧
      ∀ y ∈ S, ∃ j z, z ∈ closedBall 0 (C.inner j) ∧ e y = C.chart j i z ∧
        dist (C.model j z) y < ε := by
  filter_upwards [h.eventually_inverse_on_window ho hL hSL hLO hS hcov hε,
    h.eventually_invertible_on_window hL hLO] with i hi ht
  obtain ⟨e,he,hinv,hs,hsym,htrack⟩ := hi
  have hforward : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    intro y hy
    have hyt := e.map_source hy
    obtain ⟨j,z,hz,hzy⟩ := mem_iUnion.mp (he ▸ hyt : e y ∈ C.sourceWindow L i)
    have hD := (ht j z (C.openWindow_subset j hz)).2
    rw [hzy] at hD
    exact (smooth_inverse_of_local_comparison hinv hy
      (Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv e.open_target hyt
        (hinv ▸ hsym) hD)).contMDiffWithinAt
  exact ⟨{ e with contMDiffOn_toFun := hforward, contMDiffOn_invFun := hsym },he,hinv,hs,htrack⟩

end DifferentialGeometry.HarmonicRadius
