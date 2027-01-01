/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointSmoothing

/-! # Joint positivity at a locally uniform limit of potentials -/

open Filter Function Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Set E} {R : ℝ} {J : E → E} {b : E → E → ℝ} {u : E → ℝ → ℝ}

/-- Pass to the selected limit on an open regular chart. Background
convergence is only needed for one fixed direction at a time. -/
theorem HasPositiveJointCurrent.of_tendstoLocallyUniformlyOn {ι : Type*}
    {p : Filter ι} [p.NeBot] {b' : ι → E → E → ℝ} {u' : ι → E → ℝ → ℝ}
    (ho : IsOpen U) (hu : Continuous (uncurry u)) (hb : ∀ v, Continuous (fun x => b x v))
    (pos : ∀ᶠ i in p, HasPositiveJointCurrent μ U R J (b' i) (u' i))
    (pot : TendstoLocallyUniformlyOn (fun i => uncurry (u' i)) (uncurry u) p
      (U ×ˢ Ioo (-R) R))
    (bg : ∀ v, TendstoLocallyUniformlyOn (fun i x => b' i x v) (fun x => b x v) p U) :
    HasPositiveJointCurrent μ U R J b u := by
  apply HasPositiveJointCurrent.of_smooth_approximation hu hb
  intro K hc hs v a c δ hd
  have pd := half_pos hd
  let π := fun z : E × ℝ × ℝ => (z.1, z.2.1)
  have cp : Continuous π := continuous_fst.prodMk continuous_snd.fst
  have s : π '' K ⊆ U ×ˢ Ioo (-R) R := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hs hz).1, (hs hz).2.1⟩
  have t : Prod.fst '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hs hz).1
  have pp := (tendstoLocallyUniformlyOn_iff_forall_isCompact (ho.prod isOpen_Ioo)).mp
    pot _ s (hc.image cp)
  have bb := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (bg v) _ t (hc.image continuous_fst)
  obtain ⟨i, hi, ep, eb⟩ := (pos.and ((Metric.tendstoUniformlyOn_iff.mp pp _ pd).and
    (Metric.tendstoUniformlyOn_iff.mp bb _ hd))).exists
  obtain ⟨F, hf, ef⟩ := hi.smooth_approximation ho hc hs v pd
  refine ⟨F, hf, ?_⟩
  intro z hz
  obtain ⟨val, le⟩ := ef z hz
  have hv := ep _ (mem_image_of_mem π hz)
  have hg := eb _ (mem_image_of_mem Prod.fst hz)
  rw [Real.dist_eq] at hv hg
  change |u z.1 z.2.1 - u' i z.1 z.2.1| < δ / 2 at hv
  exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp val).1, (abs_lt.mp hv).2],
    by linarith [(abs_le.mp val).2, (abs_lt.mp hv).1]⟩,
    by linarith [le a c, (abs_lt.mp hg).1]⟩

end MeasureTheory
