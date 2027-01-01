/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # The literal mixed-time transport premise in almost splitting

In Bamler III `Prop_almost_split_Rk`, the mixed-time bound is assumed
for every pole, including index zero. Both measures at the comparison
time are thus close to the same earlier reference measure. A triangle
at the single stated metric gives the common-time bound with factor two.
No replacement of the earlier reference time or metric is made.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two actual mixed-time bounds imply a common-time bound at the
same metric. The earlier reference measure is retained literally. -/
theorem kernel_common_time_wasserstein_le_of_mixed_time_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b w v T U A B : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (haw : a ≤ w) (hav : a ≤ v) (hwT : w ≤ T) (hvT : v ≤ T) (hwU : w ≤ U)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q : M)
    (hA : (riemannianWassersteinOne (g w)
      (conjugateKernelProbability g K hK haw hwT hTb p)
      (conjugateKernelProbability g K hK hav hvT hTb p)).toReal ≤ A)
    (hB : (riemannianWassersteinOne (g w)
      (conjugateKernelProbability g K hK haw hwU hUb q)
      (conjugateKernelProbability g K hK hav hvT hTb p)).toReal ≤ B) :
    (riemannianWassersteinOne (g w)
      (conjugateKernelProbability g K hK haw hwT hTb p)
      (conjugateKernelProbability g K hK haw hwU hUb q)).toReal ≤ A + B := by
  have ht := riemannianWassersteinOne_toReal_triangle (g w)
    (conjugateKernelProbability g K hK haw hwT hTb p)
    (conjugateKernelProbability g K hK hav hvT hTb p)
    (conjugateKernelProbability g K hK haw hwU hUb q)
  rw [riemannianWassersteinOne_comm (g w)
    (conjugateKernelProbability g K hK hav hvT hTb p)] at ht
  exact ht.trans (add_le_add hA hB)

/-- At the paper's exact comparison and reference times, the index-zero
and index-i premises give the required common-time bound 2Dr. This
transport passage needs no Ricci-flow equation or selfsimilarity. -/
theorem splitting_common_time_wasserstein_le_of_source_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T U r D : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (ha : a ≤ T - 10 * r ^ 2) (horder : T ≤ U) (hTb : T ≤ b) (hUb : U ≤ b)
    (p q : M) :
    let haw : a ≤ T - r ^ 2 := ha.trans (by nlinarith only [sq_nonneg r])
    let hwT : T - r ^ 2 ≤ T := sub_le_self T (sq_nonneg r)
    let hvT : T - 10 * r ^ 2 ≤ T := sub_le_self T (by positivity)
    (riemannianWassersteinOne (g (T - r ^ 2))
      (conjugateKernelProbability g K hK haw hwT hTb p)
      (conjugateKernelProbability g K hK ha hvT hTb p)).toReal ≤ D * r →
    (riemannianWassersteinOne (g (T - r ^ 2))
      (conjugateKernelProbability g K hK haw (hwT.trans horder) hUb q)
      (conjugateKernelProbability g K hK ha hvT hTb p)).toReal ≤ D * r →
    (riemannianWassersteinOne (g (T - r ^ 2))
      (conjugateKernelProbability g K hK haw hwT hTb p)
      (conjugateKernelProbability g K hK haw (hwT.trans horder) hUb q)).toReal ≤ 2 * D * r := by
  dsimp only
  intro hA hB
  have hh := kernel_common_time_wasserstein_le_of_mixed_time_bounds hK
    (ha.trans (by nlinarith only [sq_nonneg r])) ha
    (sub_le_self T (sq_nonneg r)) (sub_le_self T (by positivity))
    ((sub_le_self T (sq_nonneg r)).trans horder) hTb hUb p q hA hB
  linarith only [hh]

end RicciFlow.Bamler.Structure
