import IndexTheory.Analysis.VolterraParametrix
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative

/-! # Differentiating weak column pairings of continuous kernels -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexTheory.Volterra

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X) [IsFiniteMeasure μ]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {k : X → V}
  {Q Qd : ℝ → X → X → (V →L[ℝ] V)} {J : Set ℝ}

/-- Joint continuity of a kernel and its time derivative permits differentiation
of its column paired against a continuous test on a compact space. -/
theorem hasDerivAt_colPair_of_pointwise (hJ : IsOpen J)
    (hP : Continuous P) (hk : Continuous k)
    (hQ : ContinuousOn (fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) (J ×ˢ univ))
    (hQd : ContinuousOn (fun p : ℝ × X × X => Qd p.1 p.2.1 p.2.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x y, HasDerivAt (fun r => Q r x y) (Qd t x y) t)
    {t : ℝ} (ht : t ∈ J) (y : X) (b : V) :
    HasDerivAt (fun r => colPair μ P Q k r y b) (colPair μ P Qd k t y b) t := by
  have hc {F : ℝ → X → X → (V →L[ℝ] V)}
      (hF : ContinuousOn (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2) (J ×ˢ univ)) :
      ContinuousOn (fun p : ℝ × X => P p.2 (F p.1 p.2 y b) (k p.2)) (J ×ˢ univ) := by
    have h : ContinuousOn (fun p : ℝ × X => F p.1 p.2 y) (J ×ˢ univ) := hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact ((hP.comp continuous_snd).continuousOn.clm_apply
      (h.clm_apply continuousOn_const)).clm_apply (hk.comp continuous_snd).continuousOn
  apply DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support hJ
    (isCompact_univ : IsCompact (univ : Set X)) (fun _ x _ hx => False.elim (hx (mem_univ x)))
    (hc hQ) (hc hQd) _ ht
  intro r hr x
  simpa only [Function.comp_apply, map_zero, add_zero] using
    (((P x).hasFDerivAt.comp_hasDerivAt r
    ((hd r hr x y).clm_apply (hasDerivAt_const r b))).clm_apply
      (hasDerivAt_const r (k x)))

/-- A strongly differentiable kernel obeys the corresponding weak equation when
its Laplacian columns satisfy Green symmetry with the chosen test. -/
theorem hasDerivAt_colPair_of_green
    {R QL : ℝ → X → X → (V →L[ℝ] V)} {l : X → V}
    (hJ : IsOpen J) (hP : Continuous P) (hk : Continuous k)
    (hQ : ContinuousOn (fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) (J ×ˢ univ))
    (hR : ContinuousOn (fun p : ℝ × X × X => R p.1 p.2.1 p.2.2) (J ×ˢ univ))
    (hQL : ContinuousOn (fun p : ℝ × X × X => QL p.1 p.2.1 p.2.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x y, HasDerivAt (fun r => Q r x y) (R t x y - QL t x y) t)
    (hgreen : ∀ t ∈ J, ∀ y b, colPair μ P QL k t y b = colPair μ P Q l t y b)
    {t : ℝ} (ht : t ∈ J) (y : X) (b : V) :
    HasDerivAt (fun r => colPair μ P Q k r y b)
      (colPair μ P R k t y b - colPair μ P Q l t y b) t := by
  have H := hasDerivAt_colPair_of_pointwise μ hJ hP hk hQ (hR.sub hQL) hd ht y b
  have hi {F : ℝ → X → X → (V →L[ℝ] V)}
      (hF : ContinuousOn (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2) (J ×ˢ univ)) :
      Integrable (fun x => P x (F t x y b) (k x)) μ := by
    have hc : Continuous (fun x => F t x y) := hF.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun _ => ⟨ht, mem_univ _⟩)
    exact ((hP.clm_apply (hc.clm_apply continuous_const)).clm_apply hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : colPair μ P (fun r x z => R r x z - QL r x z) k t y b =
      colPair μ P R k t y b - colPair μ P QL k t y b := by
    simp only [colPair, sub_apply, map_sub]
    exact integral_sub (hi hR) (hi hQL)
  rw [he, hgreen t ht] at H
  exact H

end IndexTheory.Volterra
