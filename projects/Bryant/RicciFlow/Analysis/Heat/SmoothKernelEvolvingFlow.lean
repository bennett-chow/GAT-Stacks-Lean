/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelContract
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Heat evolutions of an evolving heat kernel

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
for an evolving family `g_t` on a compact boundaryless manifold. Let `K` satisfy the
heat-kernel contract `RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel g a b K`, which
remains unproved. This file transfers the contract's analytic content to integrals against the
conjugate heat-kernel measures `timeKernel (sliceVolume g) K s t`:
- `integral_timeKernel_eq_kernelEvolution`: `∫ φ dν_{x,t;s}` is the contract's evolution
  `kernelEvolution g K s φ t x`, including `t = s`;
- `contMDiffOn_integral_timeKernel_shift`: for smooth `φ`, the evolution is jointly smooth in
  `(r, x)` on `[0, b - s] × M`, from the contract field `smoothInitial`;
- `hasDerivAt_integral_timeKernel_shift`: it solves `∂_r U = Δ_{g_{s+r}} U` at
  `0 < r < b - s`, from the contract field `solvesContinuousData` and `laplacian_levi_eq`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

omit [I.Boundaryless] in
/-- Integrals against the evolving conjugate heat-kernel measures are the contract's heat
evolutions, at all times `a ≤ s ≤ t ≤ b`. -/
theorem integral_timeKernel_eq_kernelEvolution {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (φ : M → ℝ) (x : M) :
    ∫ y, φ y ∂timeKernel (sliceVolume g) K s t x = kernelEvolution g K s φ t x := by
  have := borelSpace_borelOf M
  rcases hst.eq_or_lt with rfl | hlt
  · rw [timeKernel_self, Kernel.id_apply, integral_dirac, kernelEvolution_self]
  have hm := (isReproducingDensity_of_isEvolvingHeatKernel hK).measurable s ⟨has, hlt.le.trans htb⟩
    t ⟨has.trans hlt.le, htb⟩ hlt
  have hk1 : timeKernel (sliceVolume g) K s t = densityKernel (sliceVolume g s)
      (fun x y => K x t y s) := timeKernel_of_lt _ _ hlt
  have hk : timeKernel (sliceVolume g) K s t x = (sliceVolume g s).withDensity
      (fun y => ENNReal.ofReal (K x t y s)) := by
    rw [hk1, densityKernel]
    exact Kernel.withDensity_apply _ (measurable_uncurry_ofReal hm) x
  have hrow : Measurable fun y => ENNReal.ofReal (K x t y s) :=
    (measurable_uncurry_ofReal hm).of_uncurry_left
  rw [hk, integral_withDensity_eq_integral_toReal_smul hrow
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [kernelEvolution, hlt.ne', ↓reduceIte]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal (K x t y s)).toReal • φ y = K x t y s * φ y
  rw [ENNReal.toReal_ofReal (hK.positive s t has hlt htb x y).le, smul_eq_mul]

omit [I.Boundaryless] in
/-- **Joint smoothness up to the initial time** of the evolving heat evolution of smooth data,
in elapsed time `r ∈ [0, b - s]`, from the contract field `smoothInitial`. -/
theorem contMDiffOn_integral_timeKernel_shift {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + p.1) p.2)
      (Icc 0 (b - s) ×ˢ univ) := by
  have hsm := hK.smoothInitial s hs φ hφ
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (s + p.1, p.2)) :=
    ((contMDiff_const.add contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd
  have hcomp := hsm.comp hshift.contMDiffOn
    (fun (p : ℝ × M) (hp : p ∈ Icc 0 (b - s) ×ˢ (univ : Set M)) =>
      (⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩ :
        (s + p.1, p.2) ∈ Icc s b ×ˢ (univ : Set M)))
  refine hcomp.congr fun p hp => ?_
  exact integral_timeKernel_eq_kernelEvolution hK hs.1 (by linarith [hp.1.1])
    (by linarith [hp.1.2]) φ p.2

omit [I.Boundaryless] in
/-- The slices of the evolving heat evolution of smooth data are smooth. -/
theorem contMDiff_integral_timeKernel_slice {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {r : ℝ}
    (hr : r ∈ Icc 0 (b - s)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + r) x := by
  intro x
  have hj := contMDiffOn_integral_timeKernel_shift hK hs hφ (r, x) ⟨hr, mem_univ _⟩
  have hin : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun y : M => (r, y) :=
    contMDiff_const.prodMk contMDiff_id
  exact (hj.comp x (hin x).contMDiffWithinAt (fun y _ => ⟨hr, mem_univ _⟩)).contMDiffAt univ_mem

/-- **The heat equation** for the evolving heat evolution of smooth data, in elapsed time,
with the Laplacian of `g_{s+r}`. -/
theorem hasDerivAt_integral_timeKernel_shift {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {r : ℝ}
    (hr : r ∈ Ioo 0 (b - s)) (x : M) :
    HasDerivAt (fun r' => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + r') x)
      (ΔG (I := I) (g (s + r)) ⟨fun z => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + r) z,
        contMDiff_integral_timeKernel_slice hK hs hφ ⟨hr.1.le, hr.2.le⟩⟩ x) r := by
  have hsol := (hK.solvesContinuousData s hs φ hφ.continuous).equation (s + r)
    ⟨by linarith [hr.1], by linarith [hr.2]⟩ x
  have hslice := contMDiff_integral_timeKernel_slice hK hs hφ ⟨hr.1.le, hr.2.le⟩
  have hfun : (fun z => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + r) z) =
      kernelEvolution g K s φ (s + r) :=
    funext fun z => integral_timeKernel_eq_kernelEvolution hK hs.1 (by linarith [hr.1])
      (by linarith [hr.2]) φ z
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s φ (s + r)) := hfun ▸ hslice
  have hlap : sliceLaplacian g (s + r) (kernelEvolution g K s φ (s + r)) x =
      ΔG (I := I) (g (s + r)) ⟨fun z => ∫ y, φ y ∂timeKernel (sliceVolume g) K s (s + r) z,
        hslice⟩ x := by
    rw [sliceLaplacian, laplacian_levi_eq (g (s + r)) hsm x]
    congr 1
    exact Subtype.ext hfun.symm
  rw [hlap] at hsol
  have hshift : HasDerivAt (fun r' => kernelEvolution g K s φ (s + r') x)
      (ΔG (I := I) (g (s + r)) ⟨_, hslice⟩ x) r := by
    have := hsol.comp r ((hasDerivAt_id r).const_add s)
    rw [mul_one] at this
    exact this
  refine hshift.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr'
  exact integral_timeKernel_eq_kernelEvolution hK hs.1 (by linarith [hr'.1])
    (by linarith [hr'.2]) φ x

end RicciFlow.Analysis.Heat.SmoothKernel

end
