import IndexTheory.Analysis.HeatKernelTimeExtension
import IndexTheory.Geometry.InteriorHeatPackage

/-! # Extending small-time geometric parametrix pieces

The same zero/cap extension is used for every paired kernel. The heat equation
is retained on the supplied interval below the cap; no global evolution law
is asserted for the constant continuation.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
namespace IndexTheory.LeviHeat
open KernelBCF
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A compatible family of small-time geometric kernels defines an `InteriorPiece`
by one common zero/cap extension. Pointwise smooth graph representatives supply
both core columns and annihilation after extension. -/
def InteriorPiece.of_smallTime (μ : Measure X) (P : X → V →L[ℝ] V →L[ℝ] ℝ)
    (S : Set ((X →ᵇ V) × (X →ᵇ V))) {T A a β cap U : ℝ}
    (hTc : T < cap) (hc : 0 < cap) (hcU : cap < U)
    (Q QL R RL QT RT : ℝ → X → X → V →L[ℝ] V)
    (w : X → ℝ) (N : X → V →L[ℝ] V) (Zt : Set X)
    (hQc : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hQLc : ContinuousOn (fun q : ℝ × X × X => QL q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hRLc : ContinuousOn (fun q : ℝ × X × X => RL q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hQTc : ContinuousOn (fun q : ℝ × X × X => QT q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hRTc : ContinuousOn (fun q : ℝ × X × X => RT q.1 q.2.1 q.2.2) (Ioo 0 U ×ˢ univ))
    (hR : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a)
    (hRL0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x y, ‖RL t x y‖ ≤ ε)
    (hrow : ∀ t ∈ Ioc 0 T, ∀ x, ∫ z, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β))
    (hcol : ∀ t ∈ Ioc 0 T, ∀ z, ∫ x, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β))
    (hQd : ∀ t ∈ Ioo 0 T, ∀ x y, HasDerivAt (fun τ => Q τ x y) (R t x y - QL t x y) t)
    (hQS : ∀ t ∈ Ioo 0 U, ∀ z v, ∃ p ∈ S, ∀ x, p.1 x = Q t x z v ∧ p.2 x = QL t x z v)
    (hRS : ∀ t ∈ Ioo 0 U, ∀ z v, ∃ p ∈ S, ∀ x, p.1 x = R t x z v ∧ p.2 x = RL t x z v)
    (hW : ∀ p ∈ S, ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun r => Volterra.colPair μ P Q p.1 r y b)
        (Volterra.colPair μ P R p.1 t y b - Volterra.colPair μ P Q p.2 t y b) t)
    (hI : ∀ p ∈ S, ∀ (y : X) (b : V),
      Tendsto (fun r => Volterra.colPair μ P Q p.1 r y b) (𝓝[>] 0) (𝓝 (w y * P y b (p.1 y))))
    (hWT : ∀ p ∈ S, ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun r => Volterra.colPair μ P QT p.1 r y b)
        (Volterra.colPair μ P RT p.1 t y b - Volterra.colPair μ P QT p.2 t y b) t)
    (hdual : ∀ τ ∈ Ioo 0 U, ∀ x z a b, P x a (Q τ x z b) = P z (QT τ z x a) b)
    (hNS : ∀ p ∈ S, ∀ x, N x (p.1 x) = 0)
    (hRZ : ∀ τ ∈ Ioo 0 U, ∀ z ∈ Zt, ∀ y, R τ z y = 0)
    (hRTZ : ∀ τ ∈ Ioo 0 U, ∀ z, z ∉ Zt → ∀ x, RT τ z x = 0) :
    InteriorPiece μ P S T A a β (heatTimeExtend cap Q) w N Zt where
  GiL := heatTimeExtend cap QL
  R := heatTimeExtend cap R
  RL := heatTimeExtend cap RL
  GT := heatTimeExtend cap QT
  RT := heatTimeExtend cap RT
  hGc := continuousOn_heatTimeExtend_kernel hc hcU hQc
  hGiLc := continuousOn_heatTimeExtend_kernel hc hcU hQLc
  hRc := continuousOn_heatTimeExtend_kernel hc hcU hRc
  hRLc := continuousOn_heatTimeExtend_kernel hc hcU hRLc
  hGTc := continuousOn_heatTimeExtend_kernel hc hcU hQTc
  hRTc := continuousOn_heatTimeExtend_kernel hc hcU hRTc
  hR := by
    intro t ht x y
    rw [heatTimeExtend_of_pos_of_le R ht.1 (ht.2.trans hTc.le)]
    exact hR t ht x y
  hRL0 := by
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := hRL0 ε hε
    refine ⟨min δ cap,lt_min hδ hc,fun t ht x y => ?_⟩
    rw [heatTimeExtend_of_pos_of_le RL ht.1 (ht.2.le.trans (min_le_right _ _))]
    exact H t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩ x y
  hrow := by
    intro t ht x
    rw [heatTimeExtend_of_pos_of_le Q ht.1 (ht.2.trans hTc.le)]
    exact hrow t ht x
  hcol := by
    intro t ht z
    rw [heatTimeExtend_of_pos_of_le Q ht.1 (ht.2.trans hTc.le)]
    exact hcol t ht z
  hGd := by
    intro t ht x y
    have htc := ht.2.trans hTc
    rw [heatTimeExtend_of_pos_of_le R ht.1 htc.le,
      heatTimeExtend_of_pos_of_le QL ht.1 htc.le]
    refine (hQd t ht x y).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_heatTimeExtend Q ht.1 htc] with r hr
    exact congrFun (congrFun hr x) y
  hGS := by
    intro t ht z v
    obtain ⟨p,hp,H⟩ := hQS t ⟨ht.1,(ht.2.trans hTc).trans hcU⟩ z v
    have he : (kcol (Volterra.kernelHat (heatTimeExtend cap Q)
        (continuousOn_heatTimeExtend_kernel hc hcU hQc) t) z v,
      kcol (Volterra.kernelHat (heatTimeExtend cap QL)
        (continuousOn_heatTimeExtend_kernel hc hcU hQLc) t) z v) = p := by
      apply Prod.ext
      · ext x
        simpa only [kcol_apply,Volterra.kernelHat_apply ht.1,
          heatTimeExtend_of_pos_of_le Q ht.1 (ht.2.trans hTc).le] using (H x).1.symm
      · ext x
        simpa only [kcol_apply,Volterra.kernelHat_apply ht.1,
          heatTimeExtend_of_pos_of_le QL ht.1 (ht.2.trans hTc).le] using (H x).2.symm
    exact he ▸ hp
  hRS := by
    intro t ht z v
    obtain ⟨p,hp,H⟩ := hRS t ⟨ht.1,(ht.2.trans hTc).trans hcU⟩ z v
    have he : (kcol (Volterra.kernelHat (heatTimeExtend cap R)
        (continuousOn_heatTimeExtend_kernel hc hcU hRc) t) z v,
      kcol (Volterra.kernelHat (heatTimeExtend cap RL)
        (continuousOn_heatTimeExtend_kernel hc hcU hRLc) t) z v) = p := by
      apply Prod.ext
      · ext x
        simpa only [kcol_apply,Volterra.kernelHat_apply ht.1,
          heatTimeExtend_of_pos_of_le R ht.1 (ht.2.trans hTc).le] using (H x).1.symm
      · ext x
        simpa only [kcol_apply,Volterra.kernelHat_apply ht.1,
          heatTimeExtend_of_pos_of_le RL ht.1 (ht.2.trans hTc).le] using (H x).2.symm
    exact he ▸ hp
  hW := by
    intro p hp y b t ht
    simp_rw [Volterra.colPair_heatTimeExtend]
    rw [heatTimeExtend_of_pos_of_le _ ht.1 (ht.2.trans hTc).le,
      heatTimeExtend_of_pos_of_le _ ht.1 (ht.2.trans hTc).le]
    exact hasDerivAt_heatTimeExtend (hW p hp y b t ht) ht.1 (ht.2.trans hTc)
  hI := by
    intro p hp y b
    simp_rw [Volterra.colPair_heatTimeExtend]
    exact (tendsto_heatTimeExtend_iff _ hc).mpr (hI p hp y b)
  hWT := by
    intro p hp y b t ht
    simp_rw [Volterra.colPair_heatTimeExtend]
    rw [heatTimeExtend_of_pos_of_le _ ht.1 (ht.2.trans hTc).le,
      heatTimeExtend_of_pos_of_le _ ht.1 (ht.2.trans hTc).le]
    exact hasDerivAt_heatTimeExtend (hWT p hp y b t ht) ht.1 (ht.2.trans hTc)
  hdual := by
    intro τ x z a b
    by_cases ht : 0 < τ
    · simp only [heatTimeExtend,ht,↓reduceIte]
      exact hdual (min τ cap) ⟨lt_min ht hc,(min_le_right _ _).trans_lt hcU⟩ x z a b
    · simp only [heatTimeExtend,ht,↓reduceIte,Pi.zero_apply,
        _root_.zero_apply,map_zero]
  hN := by
    intro τ hτ x z
    have htc : min τ cap ∈ Ioo 0 U := ⟨lt_min hτ hc,(min_le_right _ _).trans_lt hcU⟩
    constructor
    · ext v
      obtain ⟨p,hp,H⟩ := hQS (min τ cap) htc z v
      change N x (heatTimeExtend cap Q τ x z v) = 0
      simp only [heatTimeExtend,hτ,↓reduceIte]
      rw [← (H x).1]
      exact hNS p hp x
    · ext v
      obtain ⟨p,hp,H⟩ := hRS (min τ cap) htc z v
      change N x (heatTimeExtend cap R τ x z v) = 0
      simp only [heatTimeExtend,hτ,↓reduceIte]
      rw [← (H x).1]
      exact hNS p hp x
  hRZ := by
    intro τ z hz y
    by_cases ht : 0 < τ
    · simp only [heatTimeExtend,ht,↓reduceIte]
      exact hRZ (min τ cap) ⟨lt_min ht hc,(min_le_right _ _).trans_lt hcU⟩ z hz y
    · simp only [heatTimeExtend,ht,↓reduceIte,Pi.zero_apply]
  hRTZ := by
    intro τ z hz x
    by_cases ht : 0 < τ
    · simp only [heatTimeExtend,ht,↓reduceIte]
      exact hRTZ (min τ cap) ⟨lt_min ht hc,(min_le_right _ _).trans_lt hcU⟩ z hz x
    · simp only [heatTimeExtend,ht,↓reduceIte,Pi.zero_apply]

end IndexTheory.LeviHeat
