/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingKernelUniqueness

/-!
# Restriction and gluing of the evolving heat-kernel contract

Let `K` satisfy the evolving heat-kernel contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel g a b K` for a family `g` that is smooth
on `[a, b]`. Then the same `K` satisfies the contract on every slab `[c, d] ⊆ [a, b]`
(`IsEvolvingHeatKernel.mono`). This is the restriction law used to glue kernels over an
exhaustion of a left-open time interval by compact slabs.

Most fields restrict by monotonicity of sets and filters. Two need an argument:
- the adjoint equation contains the endpoint-safe volume rate `volumeRateWithin g a b s y`, a
  derivative within `[a, b]`. At `s ∈ [c, d)` it agrees with the rate within `[c, d]`
  (`volumeRateWithin_eq_of_subset`); at a new endpoint `s = c > a` this uses differentiability
  of the metric at the interior time `c`;
- the uniqueness field covers solutions on `[s, d]` only, not on `[s, b]`. It follows from the
  compact comparison principle `eq_of_heat_of_heat`, with the existence field as the comparison
  solution.

The contract only constrains `K` on its domain `a ≤ s < t ≤ b`: `IsEvolvingHeatKernel.congr`
transfers it to any kernel agreeing with `K` there. With uniqueness
(`IsEvolvingHeatKernel.eqOn_kernelDomain`) this glues kernels over compact slabs:
`exists_isEvolvingHeatKernel_of_ordConnected`. On an order-connected set of times `J` (any
interval, e.g. a left-open `(a, b]` on which `g` need not extend to `a`, or `(-∞, 0]`), if `g` is
smooth and has a heat kernel on every compact slab `[c, d] ⊆ J`, then ONE kernel satisfies the
contract on every such slab.
-/

open Set Filter Function
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix chartGramMatrix_apply
  chartBasisVecFiber)
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- **The volume rate on a smaller slab.** For a family smooth on `[a, b]` and `[c, d] ⊆ [a, b]`,
the endpoint-safe volume rates within `[c, d]` and within `[a, b]` agree at every `s ∈ [c, d)`. -/
theorem volumeRateWithin_eq_of_subset {hab : a ≤ b}
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {c d s : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hcs : c ≤ s) (hsd : s < d) (y : M) :
    volumeRateWithin g c d s y = volumeRateWithin g a b s y := by
  have key : ∀ i j, derivWithin (fun r => chartGramMatrix (g r) y y i j) (Icc c d) s =
      derivWithin (fun r => chartGramMatrix (g r) y y i j) (Icc a b) s := by
    intro i j
    rcases (hac.trans hcs).lt_or_eq with has | has
    · have hsab : s ∈ Ioo a b := ⟨has, hsd.trans_le hdb⟩
      have hf : DifferentiableAt ℝ (fun r => (g r).inner y (chartBasisVecFiber (I := I) y i y)
          (chartBasisVecFiber (I := I) y j y)) s :=
        ((hg.coeff y _ _).differentiableOn (by simp)).differentiableAt
          (Ioo_mem_nhds hsab.1 hsab.2)
      simp only [chartGramMatrix_apply]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hsab.1 hsab.2),
        hf.hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (hcs.trans_lt hsd) s ⟨hcs, hsd.le⟩)]
    · obtain rfl : c = a := le_antisymm (hcs.trans_eq has.symm) hac
      have hset : Icc c d = Icc c b ∩ Iic d := by
        ext r
        simp only [mem_Icc, mem_inter_iff, mem_Iic]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2.trans hdb⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
      rw [hset, derivWithin_inter (Iic_mem_nhds hsd)]
  unfold volumeRateWithin
  simp only [key]

/-- A solution in the contract's uniqueness class on `[s, b]` is one on `[s, d]` for `d ≤ b`. -/
theorem IsHeatSolution.mono {s d : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (h : IsHeatSolution g s b φ u) (hdb : d ≤ b) : IsHeatSolution g s d φ u where
  continuous := h.continuous.mono (prod_mono (Icc_subset_Icc_right hdb) subset_rfl)
  spatialC2 t ht := h.spatialC2 t ⟨ht.1, ht.2.trans_le hdb⟩
  equation t ht := h.equation t ⟨ht.1, ht.2.trans_le hdb⟩
  initial := h.initial

/-- A solution in the contract's uniqueness class may be changed outside `[s, b] × M`. -/
theorem IsHeatSolution.congr {s : ℝ} {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (h : IsHeatSolution g s b φ u) (hsb : s ≤ b) (huv : ∀ t ∈ Icc s b, ∀ x, v t x = u t x) :
    IsHeatSolution g s b φ v where
  continuous := h.continuous.congr fun p hp => huv p.1 hp.1 p.2
  spatialC2 t ht := by
    rw [show v t = u t from funext (huv t (Ioo_subset_Icc_self ht))]
    exact h.spatialC2 t ht
  equation t ht x := by
    rw [show v t = u t from funext (huv t (Ioo_subset_Icc_self ht))]
    refine (h.equation t ht x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact huv r (Ioo_subset_Icc_self hr) x
  initial x := (huv s (left_mem_Icc.mpr hsb) x).trans (h.initial x)

variable [T2Space M] [CompactSpace M] [I.Boundaryless] {K : KernelFunction M}

/-- **Restriction of the evolving heat-kernel contract.** If `K` satisfies the contract for a
family `g` smooth on `[a, b]`, then `K` satisfies it on every slab `[c, d] ⊆ [a, b]`. -/
theorem IsEvolvingHeatKernel.mono (hK : IsEvolvingHeatKernel g a b K) {hab : a ≤ b}
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {c d : ℝ} (hac : a ≤ c)
    (hdb : d ≤ b) : IsEvolvingHeatKernel g c d K where
  smooth p hp := by
    obtain ⟨U, hU, F, hF, hEq⟩ := hK.smooth p ⟨hac.trans hp.1, hp.2.1, hp.2.2.trans hdb⟩
    exact ⟨U, hU, F, hF, fun q hq =>
      hEq ⟨hq.1, hac.trans hq.2.1, hq.2.2.1, hq.2.2.2.trans hdb⟩⟩
  positive s t hcs hst htd := hK.positive s t (hac.trans hcs) hst (htd.trans hdb)
  forward s t hcs hst htd x y :=
    (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono (Icc_subset_Icc_right hdb)
  adjoint s t hcs hst htd x y := by
    have h := (hK.adjoint s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc_left hac)
    rwa [← volumeRateWithin_eq_of_subset hg hac hdb hcs (hst.trans_le htd) y] at h
  integrableEarlier s t hcs hst htd :=
    hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  integrableLater s t hcs hst htd := hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  mass s t hcs hst htd := hK.mass s t (hac.trans hcs) hst (htd.trans hdb)
  composition s r t hcs hsr hrt htd :=
    hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  solvesContinuousData s hs φ hφ :=
    (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono hdb
  uniqueContinuousData s hs φ hφ u hu t ht x := by
    have hsol := (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono hdb
    exact eq_of_heat_of_heat (leviCivitaFamily g) (u := u) (w := kernelEvolution g K s φ)
      hu.continuous hsol.continuous hu.spatialC2 hsol.spatialC2 hu.equation hsol.equation
      (fun x => (hu.initial x).trans (hsol.initial x).symm) t ht x
  smoothPositiveTimeData s hs φ hφ :=
    (hK.smoothPositiveTimeData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (prod_mono (Ioc_subset_Ioc_right hdb) subset_rfl)
  uniformInitial s hs φ hφ :=
    tendstoUniformly_iff_tendstoUniformlyOnFilter.mpr
      ((tendstoUniformly_iff_tendstoUniformlyOnFilter.mp
        (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ)).mono_left
          (nhdsWithin_mono _ (Ioc_subset_Ioc_right hdb)))
  smoothInitial s hs φ hφ :=
    (hK.smoothInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (prod_mono (Icc_subset_Icc_right hdb) subset_rfl)
  weakEarlier t ht x φ hφ :=
    (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ).mono_left
      (nhdsWithin_mono _ (Ico_subset_Ico_left hac))
  weakLater s hs y φ hφ :=
    (hK.weakLater s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ y φ hφ).mono_left
      (nhdsWithin_mono _ (Ioc_subset_Ioc_right hdb))

omit [I.Boundaryless] in
/-- **The contract only sees the kernel domain.** A kernel that agrees with a kernel satisfying
the evolving heat-kernel contract at all `a ≤ s < t ≤ b` satisfies the contract. -/
theorem IsEvolvingHeatKernel.congr (hK : IsEvolvingHeatKernel g a b K) {K' : KernelFunction M}
    (h : EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b)) :
    IsEvolvingHeatKernel g a b K' := by
  have hpt : ∀ {s t : ℝ}, a ≤ s → s < t → t ≤ b → ∀ x y, K' x t y s = K x t y s :=
    fun {s t} has hst htb x y =>
      h (show ((t, x), (s, y)) ∈ kernelDomain M a b from ⟨has, hst, htb⟩)
  have hev : ∀ {s : ℝ}, a ≤ s → ∀ (φ : M → ℝ) {t : ℝ}, s ≤ t → t ≤ b → ∀ x,
      kernelEvolution g K' s φ t x = kernelEvolution g K s φ t x := by
    intro s has φ t hst htb x
    unfold kernelEvolution
    split_ifs with hts
    · rfl
    · refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y => ?_)
      simp only [hpt has (lt_of_le_of_ne hst (Ne.symm hts)) htb x y]
  exact
  { smooth := fun p hp => by
      obtain ⟨U, hU, F, hF, hEq⟩ := hK.smooth p hp
      exact ⟨U, hU, F, hF, fun q hq => (hEq hq).trans (h hq.2).symm⟩
    positive := fun s t has hst htb x y => by
      rw [hpt has hst htb x y]
      exact hK.positive s t has hst htb x y
    forward := fun s t has hst htb x y => by
      rw [show (fun z => K' z t y s) = fun z => K z t y s from
        funext fun z => hpt has hst htb z y]
      refine (hK.forward s t has hst htb x y).congr_of_eventuallyEq ?_ (hpt has hst htb x y)
      filter_upwards [inter_mem_nhdsWithin (Icc s b) (Ioi_mem_nhds hst)] with r hr
      exact hpt has hr.2 hr.1.2 x y
    adjoint := fun s t has hst htb x y => by
      rw [show (fun z => K' x t z s) = fun z => K x t z s from
        funext fun z => hpt has hst htb x z, hpt has hst htb x y]
      refine (hK.adjoint s t has hst htb x y).congr_of_eventuallyEq ?_ (hpt has hst htb x y)
      filter_upwards [inter_mem_nhdsWithin (Icc a t) (Iio_mem_nhds hst)] with r hr
      exact hpt hr.1.1 hr.2 htb x y
    integrableEarlier := fun s t has hst htb x φ hφ => by
      rw [show (fun y => K' x t y s * φ y) = fun y => K x t y s * φ y from
        funext fun y => by rw [hpt has hst htb x y]]
      exact hK.integrableEarlier s t has hst htb x φ hφ
    integrableLater := fun s t has hst htb y φ hφ => by
      rw [show (fun x => K' x t y s * φ x) = fun x => K x t y s * φ x from
        funext fun x => by rw [hpt has hst htb x y]]
      exact hK.integrableLater s t has hst htb y φ hφ
    mass := fun s t has hst htb x => by
      rw [show (fun y => K' x t y s) = fun y => K x t y s from
        funext fun y => hpt has hst htb x y]
      exact hK.mass s t has hst htb x
    composition := fun s r t has hsr hrt htb x y => by
      rw [hpt has (hsr.trans hrt) htb x y, hK.composition s r t has hsr hrt htb x y]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun z => ?_)
      simp only [hpt (has.trans hsr.le) hrt htb x z, hpt has hsr (hrt.le.trans htb) z y]
    solvesContinuousData := fun s hs φ hφ =>
      (hK.solvesContinuousData s hs φ hφ).congr hs.2.le fun t ht x => hev hs.1 φ ht.1 ht.2 x
    uniqueContinuousData := fun s hs φ hφ u hu t ht x =>
      (hK.uniqueContinuousData s hs φ hφ u hu t ht x).trans (hev hs.1 φ ht.1 ht.2 x).symm
    smoothPositiveTimeData := fun s hs φ hφ =>
      (hK.smoothPositiveTimeData s hs φ hφ).congr fun p hp => hev hs.1 φ hp.1.1.le hp.1.2 p.2
    uniformInitial := fun s hs φ hφ => by
      intro u hu
      filter_upwards [hK.uniformInitial s hs φ hφ u hu, self_mem_nhdsWithin] with t ht hts x
      rw [hev hs.1 φ hts.1.le hts.2 x]
      exact ht x
    smoothInitial := fun s hs φ hφ =>
      (hK.smoothInitial s hs φ hφ).congr fun p hp => hev hs.1 φ hp.1.1 hp.1.2 p.2
    weakEarlier := fun t ht x φ hφ => by
      refine (hK.weakEarlier t ht x φ hφ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y => ?_)
      simp only [hpt hs.1 hs.2 ht.2 x y]
    weakLater := fun s hs y φ hφ => by
      refine (hK.weakLater s hs y φ hφ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x => ?_)
      simp only [hpt hs.1 ht.1 ht.2 x y] }

/-- **Gluing heat kernels over compact slabs.** Let `J` be an order-connected set of times (an
interval of any kind, for instance a left-open `(a, b]` or `(-∞, 0]`). If `g` is smooth and has a
heat kernel on every compact slab `[c, d] ⊆ J`, then a single kernel `K` satisfies the evolving
heat-kernel contract on every such slab. -/
theorem exists_isEvolvingHeatKernel_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hex : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → ∃ K : KernelFunction M, IsEvolvingHeatKernel g c d K) :
    ∃ K : KernelFunction M, ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K := by
  classical
  let K : KernelFunction M := fun x t y s =>
    if h : s ∈ J ∧ t ∈ J ∧ s ≤ t then (hex s h.1 t h.2.1 h.2.2).choose x t y s else 0
  refine ⟨K, fun c hc d hd hcd => ?_⟩
  obtain ⟨Kcd, hKcd⟩ := hex c hc d hd hcd
  refine hKcd.congr ?_
  intro p hp
  obtain ⟨⟨t, x⟩, ⟨s, y⟩⟩ := p
  have hp' : c ≤ s ∧ s < t ∧ t ≤ d := hp
  obtain ⟨hcs, hst, htd⟩ := hp'
  have hsJ : s ∈ J := hJ.out hc hd ⟨hcs, hst.le.trans htd⟩
  have htJ : t ∈ J := hJ.out hc hd ⟨hcs.trans hst.le, htd⟩
  have hspec := (hex s hsJ t htJ hst.le).choose_spec
  have heq := (hKcd.mono (hg c hc d hd hcd) hcs htd).eqOn_kernelDomain hspec
    (show ((t, x), (s, y)) ∈ kernelDomain M s t from ⟨le_rfl, hst, le_rfl⟩)
  change K x t y s = Kcd x t y s
  simp only [K, hsJ, htJ, hst.le, and_self, ↓reduceDIte]
  exact heq

end RicciFlow.Analysis.Heat.Evolving
