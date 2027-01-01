/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Spatial and one-sided temporal regularity from intrinsic kernel smoothness -/
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {K : KernelFunction M} {a b s t : ℝ}

/-- Every later spatial slice is intrinsically smooth, including the final time. -/
theorem contMDiff_kernel_later_slice
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => K x t y s) := by
  apply contMDiffOn_univ.mp
  exact hK.comp (s := univ) (((contMDiffOn_const (c := t)).prodMk contMDiffOn_id).prodMk
    (contMDiffOn_const (c := (s, y))))
    (fun _ _ => ⟨has, hst, htb⟩)

/-- Every earlier spatial slice is intrinsically smooth, including the initial time. -/
theorem contMDiff_kernel_earlier_slice
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) := by
  apply contMDiffOn_univ.mp
  exact hK.comp (s := univ) ((contMDiffOn_const (c := (t, x))).prodMk
    ((contMDiffOn_const (c := s)).prodMk contMDiffOn_id))
    (fun _ _ => ⟨has, hst, htb⟩)

/-- The actual later-time scalar path is smooth up to the terminal face, away
from its diagonal pole. -/
theorem contDiffOn_kernel_later_time
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (x y : M) :
    ContDiffOn ℝ ∞ (fun r => K x r y s) (Ioc s b) := by
  apply ContMDiffOn.contDiffOn
  exact hK.comp (s := Ioc s b) ((contMDiffOn_id.prodMk (contMDiffOn_const (c := x))).prodMk
    (contMDiffOn_const (c := (s, y))))
    (fun _ hr => ⟨has, hr.1, hr.2⟩)

/-- The actual earlier-time path is smooth up to the initial face, away from
its diagonal pole. -/
theorem contDiffOn_kernel_earlier_time
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (htb : t ≤ b) (x y : M) :
    ContDiffOn ℝ ∞ (fun r => K x t y r) (Ico a t) := by
  apply ContMDiffOn.contDiffOn
  exact hK.comp (s := Ico a t) ((contMDiffOn_const (c := (t, x))).prodMk
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := y))))
    (fun _ hr => ⟨hr.1, hr.2, htb⟩)

/-- The later path has actual smooth within-derivatives on the full original
closed forward interval at every positive-gap time. -/
theorem contDiffWithinAt_kernel_later_time
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    ContDiffWithinAt ℝ ∞ (fun r => K x r y s) (Icc s b) t := by
  apply (contDiffOn_kernel_later_time hK has x y t ⟨hst, htb⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r hr hrs
  exact ⟨hrs, hr.2⟩

/-- The earlier path has actual smooth within-derivatives on the full original
closed backward interval at every positive-gap time. -/
theorem contDiffWithinAt_kernel_earlier_time
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    ContDiffWithinAt ℝ ∞ (fun r => K x t y r) (Icc a t) s := by
  apply (contDiffOn_kernel_earlier_time hK htb x y s ⟨has, hst⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with r hr hrt
  exact ⟨hr.1, hrt⟩

end RicciFlow.Analysis.Heat.Evolving
