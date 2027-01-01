/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatApproximations
import RicciFlow.VolumeDichotomy.ClosedForwardHeatComparison
import RicciFlow.VolumeDichotomy.ClosedForwardHeatLocalLimit
import RicciFlow.VolumeDichotomy.ClosedForwardHeatInitialExtension

/-! # Bounded forward limits from the assigned closed Ricci-flow comparisons -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [ConnectedSpace N]
  [CompactSpace N]

/-- Actual compact closed-source solutions, the prescribed metric comparisons,
and compactness construct a bounded model forward solution with its exact
initial datum. Neither a model forward solver nor initial continuity of a
postulated model solution is assumed. -/
theorem InnerKernelComparison.closedForward_exists_bounded_solution
    {L H a h b : ℝ} (hah : a < h) (hhb : h < b)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison L H G g Φ) (hw : Icc a b ⊆ Ioo L H)
    (hG : IsRicciFlowOn G (Icc L H)) (hg : ∀ j, IsRicciFlowOn (g j) (Icc L H))
    (p : M) {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφRange : ∀ x, φ x ∈ Icc 0 1)
    {C : Set M} (hC : IsCompact C) (hzero : ∀ x ∉ C, φ x = 0) :
    ∃ U : ℝ → M → ℝ,
      ContinuousOn (uncurry U) (Icc a h ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry U) (Ioo a h ×ˢ univ) ∧
      U a = φ ∧ (∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 1) ∧
      ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
        (laplacian (LeviCivita (G t)) (G t) (U t) x) t := by
  have hab : a < b := hah.trans hhb
  have hsub : Icc a b ⊆ Icc L H := hw.trans Ioo_subset_Icc_self
  have ha : a ∈ Icc L H := hsub ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc L H := hsub ⟨hab.le,le_rfl⟩
  have hGsm := hG.locallySmooth a ha b hb hab.le
  have hgsm (j : ℕ) := (hg j).locallySmooth a ha b hb hab.le
  obtain ⟨D,_,hrows⟩ := cmp.eventually_closedForward_solutions hab hw hGsm hgsm
    hφ hφRange hC hzero
  obtain ⟨offset,hoffset⟩ := eventually_atTop.mp hrows
  let σ : ℕ → ℕ := fun j => j+offset
  have hσ : StrictMono σ := fun _ _ hij => Nat.add_lt_add_right hij offset
  have hchoose (j : ℕ) := hoffset (σ j) (Nat.le_add_left offset j)
  choose u hu using hchoose
  let cmp₀ := cmp.closedForward_restrictTime hsub
  let cmp₁ := cmp₀.closedForward_reindex σ hσ.tendsto_atTop
  have hG₀ := hG.mono hsub
  have hg₀ (j : ℕ) := (hg (σ j)).mono hsub
  have hus (j : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry (u j)) (Ioo a b ×ˢ univ) :=
    (hu j).2.1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have huEq (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : N) :
      HasDerivAt (fun s => u j s x)
        (laplacian (LeviCivita (g (σ j) t)) (g (σ j) t) (u j t) x) t :=
    (hu j).1.equation t ht x
  have huRange (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : N) :
      u j t x ∈ Icc 0 1 := (hu j).2.2.1 t (Ioo_subset_Icc_self ht) x
  let frow : ℕ → ℝ × M → ℝ := fun j z => u j z.1 (Φ (σ j) z.2)
  obtain ⟨τ,hτ,k,hks,hkr,hkEq,hconv⟩ :=
    closedForward_exists_global_limit_of_local_limits G a b p frow (by
      intro V hV hVC r hr
      let : Nonempty V := hV
      obtain ⟨t,w,ht,hws,hwc,hwEq,hwRange⟩ :=
        cmp₁.closedForward_exists_local_limit hab hG₀ hg₀ u hus huEq huRange p r hr V hVC
      exact ⟨t,ht,w,hws,fun K hK hKV => hwc K hKV hK,hwEq,hwRange⟩)
  have hmod (t : ℝ) (ht : t ∈ Ioo a b) (x : M) : |k t x-φ x| ≤ D*(t-a) := by
    have hpt : Tendsto (fun j => frow (τ j) (t,x)) atTop (𝓝 (k t x)) := by
      exact (hconv {(t,x)} isCompact_singleton
        (singleton_subset_iff.mpr ⟨ht,mem_univ x⟩)).tendsto_at (mem_singleton (t,x))
    apply closedForward_initial_estimate_of_tendsto hpt
    filter_upwards [hτ.tendsto_atTop.eventually (cmp₁.agrees {x} isCompact_singleton)]
      with j hj
    obtain ⟨V,_,hxV,hVsrc,_⟩ := hj
    have hx : x ∈ (Φ (σ (τ j))).source := hVsrc (hxV (mem_singleton x))
    have he := (hu (τ j)).2.2.2 t (Ioo_subset_Icc_self ht) (Φ (σ (τ j)) x)
    rw [closedForwardDatum_eq (Φ (σ (τ j))) φ t,
      transportedScalar_apply (Φ (σ (τ j))) (fun _ => φ) hx t] at he
    exact he
  exact closedForward_extend_initial_slice hah hhb G (uncurry k) φ hφ.continuous
    hφRange hks hkEq hkr hmod

end RicciFlow.VolumeDichotomy
