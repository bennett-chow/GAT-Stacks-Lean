import IndexTheory.Analysis.VolterraParametrix

/-!
# Constant continuation of small-time heat data

Composing every kernel field with the same `t ↦ min t c` produces globally
positive-time continuous data from data continuous before an upper time `U > c`.
Every field is unchanged for `t ≤ c`; derivative identities are retained only
strictly before `c`. This extension does not assert a heat equation after `c`.
-/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexTheory

/-- A time cap leaves an entire family unchanged on a neighbourhood of each earlier time.
The target can itself be a product or a function type, so one cap preserves all fields together. -/
theorem eventuallyEq_comp_min_time {A : Type*} (f : ℝ → A) {t c : ℝ} (ht : t < c) :
    (fun s => f (min s c)) =ᶠ[𝓝 t] f := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  rw [min_eq_left hs.le]

/-- Joint continuity of a family continued constantly beyond a positive interior time. -/
theorem continuousOn_comp_min_time {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : ℝ × X → Z} {S : Set X} {c U : ℝ} (hc : 0 < c) (hcU : c < U)
    (hf : ContinuousOn f (Ioo 0 U ×ˢ S)) :
    ContinuousOn (fun z : ℝ × X => f (min z.1 c, z.2)) (Ioi 0 ×ˢ S) := by
  refine hf.comp ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn ?_
  intro z hz
  exact ⟨⟨lt_min hz.1 hc, (min_le_right _ _).trans_lt hcU⟩, hz.2⟩

/-- A time cap preserves the derivative at every time strictly before the cap. -/
theorem hasDerivAt_comp_min_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {t c : ℝ} (hf : HasDerivAt f f' t) (ht : t < c) :
    HasDerivAt (fun s => f (min s c)) f' t :=
  hf.congr_of_eventuallyEq (eventuallyEq_comp_min_time f ht)

/-- Constant continuation does not change a right limit at zero. -/
theorem tendsto_comp_min_time_iff {A : Type*} (f : ℝ → A) {l : Filter A} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s => f (min s c)) (𝓝[>] 0) l ↔ Tendsto f (𝓝[>] 0) l :=
  tendsto_congr' ((eventuallyEq_comp_min_time f hc).filter_mono nhdsWithin_le_nhds)

namespace Volterra
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β c U : ℝ}

/-- Local-time parametrix estimates give the existing global-continuity interface after a
common constant continuation. The residual and both kernel bounds are unchanged on `(0,T]`. -/
theorem parametrixHyp_min_time (hT : 0 < T) (hTc : T ≤ c) (hcU : c < U)
    (hA : 0 ≤ A) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hQc : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hR : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a)
    (hrow : ∀ t ∈ Ioc 0 T, ∀ x, ∫ z, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β))
    (hcol : ∀ t ∈ Ioc 0 T, ∀ z, ∫ x, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β)) :
    ParametrixHyp μ (fun t => Q (min t c)) (fun t => R (min t c)) T A a β where
  hT := hT
  hA := hA
  ha := ha
  hβ0 := hβ0
  hβ1 := hβ1
  hQc := continuousOn_comp_min_time (hT.trans_le hTc) hcU hQc
  hRc := continuousOn_comp_min_time (hT.trans_le hTc) hcU hRc
  hR := fun t ht x y => by simpa only [min_eq_left (ht.2.trans hTc)] using hR t ht x y
  hrow := fun t ht x => by simpa only [min_eq_left (ht.2.trans hTc)] using hrow t ht x
  hcol := fun t ht z => by simpa only [min_eq_left (ht.2.trans hTc)] using hcol t ht z

/-- Applying one common time cap to the parametrix and residual preserves the actual weak
heat-test identity and initial limit, on their original time interval. -/
theorem WeakHeatTest.min_time {h Lh : X → V} (H : WeakHeatTest μ P Q R T h Lh)
    (hc : 0 < c) (hTc : T ≤ c) :
    WeakHeatTest μ P (fun t => Q (min t c)) (fun t => R (min t c)) T h Lh where
  hh := H.hh
  hLh := H.hLh
  hW := by
    intro y b t ht
    have htc := ht.2.trans_le hTc
    change HasDerivAt (fun r => colPair μ P Q h (min r c) y b)
      (colPair μ P R h (min t c) y b - colPair μ P Q Lh (min t c) y b) t
    rw [min_eq_left htc.le]
    exact hasDerivAt_comp_min_time (H.hW y b t ht) htc
  hI := by
    intro y b
    change Tendsto (fun r => colPair μ P Q h (min r c) y b) (𝓝[>] 0) (𝓝 (P y b (h y)))
    exact (tendsto_comp_min_time_iff _ hc).mpr (H.hI y b)

end Volterra
end IndexTheory
