/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSuspendedCharacteristicClock

/-! # Compact cutoff exit on a nonsurviving maximal characteristic

Bamler III v2, `Lem_eta_r_on_RR` (b6) and the argument following
`eq_int_t1_int_t2`. Compactness is in the actual smooth state space,
not completeness of its Riemannian metric.
-/
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- If the actual maximal characteristic fails to reach an earlier time,
it leaves every compact cutoff before reaching its backward lifetime.
The exit time remains inside the original observation band and inside
that very same maximal trajectory's existence interval. -/
theorem exists_maximal_backward_cutoff_exit
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent 1 (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (η : M → ℝ) (compact : HasCompactSupport η) (x : M) {a : ℝ}
    (ha : a ≤ 0) (bad : a ∉ maximalIntegralCurveInterval Z x) :
    ∃ q ∈ Icc a 0, q ∈ maximalIntegralCurveInterval Z x ∧
      η (maximalIntegralCurve Z x q) = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J := maximalIntegralCurveInterval Z x
  have zero : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (smooth x)
  have lower (u : ℝ) (hu : u ∈ J) : a < u := by
    by_contra no
    exact bad (ordConnected_maximalIntegralCurveInterval.out hu zero
      ⟨le_of_not_gt no, ha⟩)
  have bounded : BddBelow J := ⟨a, fun u hu => (lower u hu).le⟩
  have glb := isGLB_csInf ⟨0, zero⟩ bounded
  obtain ⟨b, hb, negative, span⟩ :=
    exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB zero glb
  have escape := eventually_notMem_nhdsGT_maximalIntegralCurve smooth zero glb compact.isCompact
  have vanish : ∀ᶠ r in 𝓝[>] (sInf J), η (maximalIntegralCurve Z x r) = 0 :=
    escape.mono fun r hr => image_eq_zero_of_notMem_tsupport hr
  have near : ∀ᶠ r in 𝓝[>] (sInf J), r ∈ Ioo (sInf J) 0 :=
    Ioo_mem_nhdsGT negative
  obtain ⟨q, hq, hzero⟩ := (near.and vanish).exists
  have al : a ≤ sInf J := le_csInf ⟨0, zero⟩ (fun u hu => (lower u hu).le)
  exact ⟨q, ⟨al.trans hq.1.le, hq.2.le⟩, span ⟨hq.1, hq.2.trans hb⟩, hzero⟩

end RicciFlow.VolumeDichotomy
