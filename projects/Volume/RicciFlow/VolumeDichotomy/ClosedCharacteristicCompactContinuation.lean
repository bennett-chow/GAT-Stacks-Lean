/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffEscape

/-! # Two-sided continuation inside a compact physical band -/
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- If the portion of a maximal trajectory inside a closed time band containing zero
stays in a compact subset of the smooth spacetime, the trajectory exists on the entire
band, including both endpoints. The compact set may depend on the point and the band. -/
theorem maximal_characteristic_continues_on_compact_band
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent 1 (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (x : M) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {K : Set M} (compact : IsCompact K)
    (stay : MapsTo (maximalIntegralCurve Z x) (Icc a b ∩ maximalIntegralCurveInterval Z x) K) :
    Icc a b ⊆ maximalIntegralCurveInterval Z x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J := maximalIntegralCurveInterval Z x
  have zero : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (smooth x)
  have left : a ∈ J := by
    by_contra bad
    have lb (q : ℝ) (hq : q ∈ J) : a ≤ q := by
      by_contra! no
      exact bad (ordConnected_maximalIntegralCurveInterval.out hq zero ⟨no.le,ha⟩)
    have glb := isGLB_csInf (s := J) ⟨0,zero⟩ ⟨a,lb⟩
    obtain ⟨c,cp,neg,span⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB zero glb
    have escape := eventually_notMem_nhdsGT_maximalIntegralCurve smooth zero glb compact
    have nearEnd : ∀ᶠ q in 𝓝[>] (sInf J), q ∈ Ioo (sInf J) 0 := Ioo_mem_nhdsGT neg
    obtain ⟨q,near,outside⟩ := (nearEnd.and escape).exists
    exact outside (stay ⟨⟨(glb.2 lb).trans near.1.le,near.2.le.trans hb⟩,
      span ⟨near.1,near.2.trans cp⟩⟩)
  have right : b ∈ J := by
    by_contra bad
    have ub (q : ℝ) (hq : q ∈ J) : q ≤ b := by
      by_contra! no
      exact bad (ordConnected_maximalIntegralCurveInterval.out zero hq ⟨hb,no.le⟩)
    have lub := isLUB_csSup (s := J) ⟨0,zero⟩ ⟨b,ub⟩
    obtain ⟨c,cn,pos,span⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB zero lub
    have escape := eventually_notMem_nhdsLT_maximalIntegralCurve smooth zero lub compact
    have nearEnd : ∀ᶠ q in 𝓝[<] (sSup J), q ∈ Ioo 0 (sSup J) := Ioo_mem_nhdsLT pos
    obtain ⟨q,near,outside⟩ := (nearEnd.and escape).exists
    exact outside (stay ⟨⟨ha.trans near.1.le,near.2.le.trans (lub.2 ub)⟩,
      span ⟨cn.trans near.1,near.2⟩⟩)
  exact ordConnected_maximalIntegralCurveInterval.out left right

end RicciFlow.VolumeDichotomy
