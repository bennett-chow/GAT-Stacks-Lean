/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineWeakKernelVelocity

/-! # Pointwise kernel velocity on an open later-pole trajectory -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The derivative identity for every compact signed test gives the pointwise
derivative of the very same kernel on the trajectory. Only joint continuity
of the kernel and of the proposed velocity enters this step. -/
theorem closedLine_kernel_derivative_of_tests (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    [SFinite μ] [μ.IsOpenPosMeasure] {J : Set ℝ} (hJ : IsOpen J) (K A : ℝ → M → ℝ)
    (hK : ContinuousOn (uncurry K) (J ×ˢ univ)) (hA : ContinuousOn (uncurry A) (J ×ˢ univ))
    (hweak : ∀ ψ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∀ t ∈ J, HasDerivAt (fun s => ∫ y, ψ y * K s y ∂μ) (∫ y, ψ y * A t y ∂μ) t)
    {t : ℝ} (ht : t ∈ J) (y : M) : HasDerivAt (fun s => K s y) (A t y) t := by
  obtain ⟨l,r,hin,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds ht)
  obtain ⟨a,hla,hat⟩ := exists_between hin.1
  obtain ⟨b,htb,hbr⟩ := exists_between hin.2
  have hab := hat.le.trans htb.le
  let F (s : ℝ) := A (projIcc a b hab s) y
  have hband : Icc a b ⊆ J := fun _ hs => hsub ⟨hla.trans_le hs.1,hs.2.trans_lt hbr⟩
  have hf : Continuous F := hA.comp_continuous
    (f := fun s : ℝ => ((projIcc a b hab s : ℝ),y))
    ((continuous_subtype_val.comp (continuous_projIcc (h := hab))).prodMk continuous_const)
    (fun s => ⟨hband (projIcc a b hab s).property,mem_univ _⟩)
  have H := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add (K a y)
  have hid : F t = A t y := by
    dsimp only [F]
    rw [projIcc_of_mem hab ⟨hat.le,htb.le⟩]
  rw [hid] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo a b from ⟨hat,htb⟩)] with s hs
  have hsub' : Icc a s ⊆ J := fun _ h => hband ⟨h.1,h.2.trans hs.2.le⟩
  have inc := closedLine_tested_kernel_increment μ hs.1.le K A
    (hK.mono (prod_mono hsub' Subset.rfl)) (hA.mono (prod_mono hsub' Subset.rfl))
    (fun ψ hψ hc q hq => hweak ψ hψ hc q (hsub' hq)) y
  have e : (∫ q in a..s, F q) = ∫ q in a..s, A q y := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hs.1.le] at hq
    dsimp only [F]
    rw [projIcc_of_mem hab ⟨hq.1,hq.2.trans hs.2.le⟩]
  change K s y = K a y + ∫ q in a..s, F q
  rw [e, ← inc]
  ring

end RicciFlow.VolumeDichotomy
