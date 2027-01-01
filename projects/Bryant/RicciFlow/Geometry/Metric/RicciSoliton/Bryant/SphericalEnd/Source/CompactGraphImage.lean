/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Regular

/-! # Upper bounds on projected graph images under compact uniform convergence -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- The limiting image of a compact marked core controls all physical images
in a fixed closed sampling window. Uniform convergence on the core is enough. -/
theorem eventually_inter_image_subset_open {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    {l : Filter ι} {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {F : ι → X → Y} (hF : TendstoUniformlyOn F f l K) {A U : Set Y} (hA : IsClosed A)
    (hU : IsOpen U) (hsub : (f '' K) ∩ A ⊆ U) :
    ∀ᶠ i in l, (F i '' K) ∩ A ⊆ U := by
  have hs : f '' K ⊆ U ∪ Aᶜ := fun y hy => by
    by_cases ha : y ∈ A
    · exact Or.inl (hsub ⟨hy,ha⟩)
    · exact Or.inr ha
  obtain ⟨δ,hδ,hbuf⟩ := (hK.image_of_continuousOn hf).exists_thickening_subset_open
    (hU.union hA.isOpen_compl) hs
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF δ hδ] with i hi y hy
  obtain ⟨⟨x,hx,rfl⟩,ha⟩ := hy
  have hmem : F i x ∈ thickening δ (f '' K) := mem_thickening_iff.mpr
    ⟨f x,mem_image_of_mem f hx,by rw [dist_comm]; exact hi x hx⟩
  exact (hbuf hmem).resolve_right (fun e => e ha)

/-- Strict outer-measure upper bounds for the true compact graph image hold
eventually for all of its uniformly convergent stage approximations. -/
theorem eventually_measure_inter_image_lt {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure Y} [μ.OuterRegular] {l : Filter ι}
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {F : ι → X → Y} (hF : TendstoUniformlyOn F f l K) {A : Set Y} (hA : IsClosed A)
    {c : ℝ≥0∞} (hc : μ ((f '' K) ∩ A) < c) :
    ∀ᶠ i in l, μ ((F i '' K) ∩ A) < c := by
  obtain ⟨U,hsub,hU,hm⟩ := ((f '' K) ∩ A).exists_isOpen_lt_of_lt c hc
  exact (eventually_inter_image_subset_open hK hf hF hA hU hsub).mono
    fun _ h => (measure_mono h).trans_lt hm

end BryantBlueprint.SphericalEnd
