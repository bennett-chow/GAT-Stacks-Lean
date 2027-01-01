import IndexTheory.Analysis.HeatTimeExtension

/-! # Common zero and constant continuation of small-time heat data

All kernel fields use the same extension: zero at nonpositive time, unchanged
before the cap, and constant afterwards. The heat equation is retained only
at positive times strictly before the cap.
-/
noncomputable section
open Set Filter Topology
namespace IndexTheory

/-- Extend a family by zero to nonpositive time and constantly after a common cap. -/
def heatTimeExtend {A : Type*} [Zero A] (c : ℝ) (f : ℝ → A) (t : ℝ) : A :=
  if 0 < t then f (min t c) else 0

@[simp]
theorem heatTimeExtend_of_nonpos {A : Type*} [Zero A] (c : ℝ) (f : ℝ → A)
    {t : ℝ} (ht : t ≤ 0) : heatTimeExtend c f t = 0 := by
  simp only [heatTimeExtend, not_lt.mpr ht, ↓reduceIte]

@[simp]
theorem heatTimeExtend_of_pos_of_le {A : Type*} [Zero A] (f : ℝ → A)
    {t c : ℝ} (ht : 0 < t) (htc : t ≤ c) : heatTimeExtend c f t = f t := by
  simp only [heatTimeExtend, ht, ↓reduceIte, min_eq_left htc]

/-- The extension agrees with the original family near every positive time below the cap. -/
theorem eventuallyEq_heatTimeExtend {A : Type*} [Zero A] (f : ℝ → A)
    {t c : ℝ} (ht : 0 < t) (htc : t < c) : heatTimeExtend c f =ᶠ[𝓝 t] f := by
  filter_upwards [Ioo_mem_nhds ht htc] with s hs
  exact heatTimeExtend_of_pos_of_le f hs.1 hs.2.le

/-- Zero continuation does not alter joint continuity at positive times. -/
theorem continuousOn_heatTimeExtend {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [Zero Z] {f : ℝ → X → Z} {S : Set X} {c U : ℝ}
    (hc : 0 < c) (hcU : c < U)
    (hf : ContinuousOn (fun z : ℝ × X => f z.1 z.2) (Ioo 0 U ×ˢ S)) :
    ContinuousOn (fun z : ℝ × X => heatTimeExtend c f z.1 z.2) (Ioi 0 ×ˢ S) := by
  refine (continuousOn_comp_min_time hc hcU hf).congr fun z hz => ?_
  simp only [heatTimeExtend, show 0 < z.1 from hz.1, ↓reduceIte]

/-- The extension preserves a derivative at positive times strictly below the cap. -/
theorem hasDerivAt_heatTimeExtend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {t c : ℝ} (hf : HasDerivAt f f' t) (ht : 0 < t) (htc : t < c) :
    HasDerivAt (heatTimeExtend c f) f' t :=
  hf.congr_of_eventuallyEq (eventuallyEq_heatTimeExtend f ht htc)

/-- The extension preserves every right limit at zero. -/
theorem tendsto_heatTimeExtend_iff {A : Type*} [Zero A] (f : ℝ → A)
    {l : Filter A} {c : ℝ} (hc : 0 < c) :
    Tendsto (heatTimeExtend c f) (𝓝[>] 0) l ↔ Tendsto f (𝓝[>] 0) l := by
  apply tendsto_congr'
  filter_upwards [Ioo_mem_nhdsGT hc] with t ht
  exact heatTimeExtend_of_pos_of_le f ht.1 ht.2.le

end IndexTheory
