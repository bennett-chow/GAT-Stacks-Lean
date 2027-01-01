/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence
/-! # Equicontinuous maps converging on a dense set

The extension step of journal Claim 9.23.3 (Bamler, *Compactness theory of the space of super
Ricci flows*, Lemma 9.23): maps `φ^i_t ∘ ϕ_{i,t} : M' → Z_t` that are uniformly locally Lipschitz
and converge on a countable dense subset of `M'` converge everywhere, uniformly on compact sets.

All six statements are in the project namespace `RicciFlow.Topology` (review R-923m, advisory
A4: Mathlib plans dense-set statements for equicontinuous families in `Equicontinuous`), so with
`open RicciFlow.Topology` the names below resolve as written.

- `Equicontinuous.isClosed_setOf_cauchySeq`: for an equicontinuous sequence of maps into a
  pseudometric space, the set of points with a Cauchy orbit is closed. This is the Cauchy form of
  Mathlib's `Equicontinuous.isClosed_setOfPred_tendsto`, which needs a continuous limit map.
- `Equicontinuous.cauchySeq_of_dense`: Cauchy on a dense set is Cauchy everywhere.
- `Equicontinuous.exists_tendstoUniformlyOn_of_cauchySeq_dense`: into a complete space, Cauchy on
  a dense set gives a continuous limit map, pointwise convergence everywhere and uniform
  convergence on every compact set.
- `equicontinuous_of_uniformlyLocallyLipschitz`: maps that are `K`-Lipschitz on a common
  neighbourhood of every point form an equicontinuous family.
- `LipschitzWith.exists_tendstoUniformlyOn_of_cauchySeq_dense` and
  `exists_tendstoUniformlyOn_of_uniformlyLocallyLipschitz`: the equi-Lipschitz and uniformly
  locally Lipschitz forms, whose limit map is Lipschitz (locally Lipschitz) with the same
  constant.

The target need not be complete for the closedness and Cauchy statements; in Claim 9.23.3 the
target `Z_t` is only a metric space and the limits are taken in its completion.
-/
open Set Filter Topology Metric
open scoped NNReal

namespace RicciFlow.Topology

section Topological

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- **For an equicontinuous sequence of maps into a pseudometric space, the set of points with a
Cauchy orbit is closed.** -/
theorem Equicontinuous.isClosed_setOf_cauchySeq {F : ℕ → X → Y} (hF : Equicontinuous F) :
    IsClosed {x | CauchySeq fun n => F n x} := by
  refine closure_subset_iff_isClosed.mp fun x hx => ?_
  change CauchySeq fun n => F n x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hU : ∀ᶠ y in 𝓝 x, ∀ i, dist (F i x) (F i y) < ε / 3 :=
    Metric.equicontinuousAt_iff_right.mp (hF x) (ε / 3) hε3
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.mp hx _ hU
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy (ε / 3) hε3
  refine ⟨N, fun m hm n hn => ?_⟩
  have h₃ : dist (F n y) (F n x) < ε / 3 := by
    rw [dist_comm]
    exact hyU n
  calc dist (F m x) (F n x)
      ≤ dist (F m x) (F m y) + dist (F m y) (F n y) + dist (F n y) (F n x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (hyU m) (hN m hm n hn)) h₃
    _ = ε := by ring

/-- **An equicontinuous sequence of maps that is Cauchy on a dense set is Cauchy everywhere.** -/
theorem Equicontinuous.cauchySeq_of_dense {F : ℕ → X → Y} (hF : Equicontinuous F) {D : Set X}
    (hD : Dense D) (h : ∀ x ∈ D, CauchySeq fun n => F n x) (x : X) :
    CauchySeq fun n => F n x :=
  closure_minimal h (Equicontinuous.isClosed_setOf_cauchySeq hF) (hD x)

/-- **Dense-set extension into a complete space**: an equicontinuous sequence of maps into a
complete pseudometric space that is Cauchy on a dense set converges at every point to a
continuous map, uniformly on every compact set. -/
theorem Equicontinuous.exists_tendstoUniformlyOn_of_cauchySeq_dense [CompleteSpace Y]
    {F : ℕ → X → Y} (hF : Equicontinuous F) {D : Set X} (hD : Dense D)
    (h : ∀ x ∈ D, CauchySeq fun n => F n x) :
    ∃ g : X → Y, Continuous g ∧ (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn F g atTop K := by
  choose g hg using fun x =>
    cauchySeq_tendsto_of_complete (Equicontinuous.cauchySeq_of_dense hF hD h x)
  have hpi : Tendsto F atTop (𝓝 g) := tendsto_pi_nhds.mpr hg
  refine ⟨g, hpi.continuous_of_equicontinuous hF, hg, fun K hK => ?_⟩
  have hcov : ⋃₀ {K : Set X | IsCompact K} = univ :=
    eq_univ_of_forall fun x => mem_sUnion.mpr ⟨{x}, isCompact_singleton, rfl⟩
  have hu := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (𝔖 := {K : Set X | IsCompact K})
    (fun _ hK => hK) hcov (fun K _ => hF.equicontinuousOn K) atTop g).mpr hpi
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp hu K hK

/-- **Uniformly locally Lipschitz maps are equicontinuous**: if every point has a neighbourhood
on which every map of the family is `K`-Lipschitz, the family is equicontinuous. -/
theorem equicontinuous_of_uniformlyLocallyLipschitz {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {F : ι → X → Y} {K : ℝ≥0}
    (hF : ∀ x, ∃ U ∈ 𝓝 x, ∀ i, LipschitzOnWith K (F i) U) : Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨U, hU, hL⟩ := hF x
  have hδ : 0 < ε / (K + 1) := by positivity
  filter_upwards [hU, ball_mem_nhds x hδ] with y hyU hyb i
  calc dist (F i x) (F i y) ≤ K * dist x y := (hL i).dist_le_mul x (mem_of_mem_nhds hU) y hyU
    _ ≤ K * (ε / (K + 1)) := by
        gcongr
        rw [dist_comm]
        exact (mem_ball.mp hyb).le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end Topological

section Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompleteSpace Y]

/-- **Equi-Lipschitz dense-set extension**: `K`-Lipschitz maps into a complete pseudometric space
that are Cauchy on a dense set converge everywhere to a `K`-Lipschitz map, uniformly on every
compact set. -/
theorem LipschitzWith.exists_tendstoUniformlyOn_of_cauchySeq_dense {F : ℕ → X → Y} {K : ℝ≥0}
    (hF : ∀ n, LipschitzWith K (F n)) {D : Set X} (hD : Dense D)
    (h : ∀ x ∈ D, CauchySeq fun n => F n x) :
    ∃ g : X → Y, LipschitzWith K g ∧ (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
      ∀ s : Set X, IsCompact s → TendstoUniformlyOn F g atTop s := by
  obtain ⟨g, -, hg, hu⟩ := Equicontinuous.exists_tendstoUniformlyOn_of_cauchySeq_dense
    (LipschitzWith.uniformEquicontinuous F K hF).equicontinuous hD h
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y => ?_, hg, hu⟩
  exact le_of_tendsto' ((hg x).dist (hg y)) fun n => (hF n).dist_le_mul x y

/-- **Uniformly locally Lipschitz dense-set extension** (the form used in journal Claim 9.23.3):
maps into a complete pseudometric space that are `K`-Lipschitz on a common neighbourhood of every
point and Cauchy on a dense set converge everywhere, uniformly on every compact set, to a map that
is `K`-Lipschitz on the same neighbourhoods. -/
theorem exists_tendstoUniformlyOn_of_uniformlyLocallyLipschitz {F : ℕ → X → Y} {K : ℝ≥0}
    (hF : ∀ x, ∃ U ∈ 𝓝 x, ∀ n, LipschitzOnWith K (F n) U) {D : Set X} (hD : Dense D)
    (h : ∀ x ∈ D, CauchySeq fun n => F n x) :
    ∃ g : X → Y, (∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith K g U) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
      ∀ s : Set X, IsCompact s → TendstoUniformlyOn F g atTop s := by
  obtain ⟨g, -, hg, hu⟩ := Equicontinuous.exists_tendstoUniformlyOn_of_cauchySeq_dense
    (equicontinuous_of_uniformlyLocallyLipschitz hF) hD h
  refine ⟨g, fun x => ?_, hg, hu⟩
  obtain ⟨U, hU, hL⟩ := hF x
  refine ⟨U, hU, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  exact le_of_tendsto' ((hg y).dist (hg z)) fun n => (hL n).dist_le_mul y hy z hz

end Metric

end RicciFlow.Topology
