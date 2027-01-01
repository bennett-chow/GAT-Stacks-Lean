/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # Pointwise heat comparison from compact mass on the prescribed maps

A vanishing original-row integral of an absolute difference forces its
locally uniform chart limit to vanish at every point of positive
neighborhood mass. Every compact test uses the original embeddings and
the one subsequence of the metric comparison.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [ConnectedSpace N] [CompactSpace N] in
/-- A compact test with possibly positive boundary mass detects a nonzero
limit discrepancy at the center. Applied to the difference of the evolved
directional derivative and the later gradient pairing, this identifies
their values on the actual regular chart. -/
theorem RegularSliceComparison.zero_at_center_of_vanishing_integral_abs
    {g : SmoothRiemannianMetric (𝓡 d) M} {p : M}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set M → ℝ}
    (c : RegularSliceComparison g p G ν m)
    (hm : ∀ B ∈ 𝓝 p, 0 < m B) (f : ℕ → N → ℝ) (u : c.domain → ℝ)
    (hu : ContinuousAt u ⟨p, c.contains⟩)
    (hf : TendstoLocallyUniformly (fun i x => f (c.seq i) (c.embed i x)) u atTop)
    (hi : ∀ᶠ n in atTop, Integrable (fun y => |f n y|) (ν n))
    (hzero : Tendsto (fun n => ∫ y, |f n y| ∂ν n) atTop (𝓝 0)) :
    u ⟨p, c.contains⟩ = 0 := by
  let : LocallyCompactSpace c.domain :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) c.domain
  let x : c.domain := ⟨p, c.contains⟩
  by_contra hbad
  have hpos : 0 < |u x| := abs_pos.mpr hbad
  let a := |u x| / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have h2 : 2 * a < |u x| := by dsimp [a]; linarith
  obtain ⟨B, hBx, hB, hBc⟩ := local_compact_nhds (hu.abs (Ioi_mem_nhds h2))
  have hsign : ∀ y ∈ B, 2 * a < |u y| := hB
  let b := m (Subtype.val '' B) / 2
  have hmass := hm (Subtype.val '' B) (c.domain.isOpen.isOpenMap_subtype_val.image_mem_nhds hBx)
  have hb : 0 < b := half_pos hmass
  have mev := (c.compactMass B hBc).eventually (Ioi_mem_nhds (half_lt_self hmass))
  have fit := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hf B hBc) a ha
  have ev := (hzero.comp c.strict.tendsto_atTop).eventually (Iio_mem_nhds (mul_pos ha hb))
  obtain ⟨i, hm', hf', hi', he⟩ := (mev.and (fit.and
    ((c.strict.tendsto_atTop.eventually hi).and ev))).exists
  let A := c.embed i '' B
  have hA : MeasurableSet A := (hBc.image (c.localDiffeo i).contMDiff.continuous).measurableSet
  change b < (ν (c.seq i)).real A at hm'
  have hfin : ν (c.seq i) A ≠ ⊤ := by
    intro hinf
    rw [measureReal_def, hinf, ENNReal.toReal_top] at hm'
    exact (hb.trans hm').false
  have hApos : ∀ y ∈ A, a ≤ |f (c.seq i) y| := by
    rintro _ ⟨y, hy, rfl⟩
    have near := hf' y hy
    rw [Real.dist_eq] at near
    have tri := abs_sub_abs_le_abs_sub (u y) (f (c.seq i) (c.embed i y))
    linarith only [hsign y hy, near, tri]
  have lower := setIntegral_ge_of_const_le_real hA hfin hApos hi'.integrableOn
  have upper := setIntegral_le_integral (s := A) hi' (ae_of_all _ fun y => abs_nonneg _)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm'.le ha.le).trans (lower.trans upper))) he

end RicciFlow.VolumeDichotomy
