/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashAnchoredSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas

/-! # The sharp Nash floor for the very kernels used in the first-scale radius atlas -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal Topology Manifold
universe u
namespace BryantBlueprint
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime}
    {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    {a b : ℝ}

/-- Restricting the physical kernel does not change Nash entropy. The left side
uses the normalized kernel selected in the native original-source radius atlas. -/
theorem FirstBlowupSlab.nash_eq_original_kernel (B : FirstBlowupSlab S t p l a b)
    (n : ℕ) {K : KernelFunction S.Space} (hK : IsEvolvingHeatKernel S.solution.family.metric
      (S.halfTime (B.terminal n)) (B.terminal n) K)
    (hh : S.halfTime (B.terminal n) ≤ B.initial n) (r : ℝ) (hr : 0 < r) (ha : a ≤ b - r) :
    pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n)) (b-r) b (B.physicalPole n) =
      pointedNashEntropy S.solution.family.metric K
        ((B.terminal n : ℝ) - r/B.dilation n) (B.terminal n) (B.physicalPole n) := by
  let c := B.dilation n
  let o : ℝ := t (B.index n)
  let w : ℝ := B.terminal n
  have hc : 0 < c := B.dilation_pos n
  have hw : w = o + b/c := B.originalTime_val n _
  have hi : (B.initial n : ℝ) = o + a/c := B.originalTime_val n _
  have huv : w-r/c < w := sub_lt_self _ (div_pos hr hc)
  have hai : (B.initial n : ℝ) ≤ w-r/c := by
    rw [hi,hw,add_sub_assoc,← sub_div]
    exact add_le_add_right (div_le_div_of_nonneg_right ha hc.le) _
  have hg := S.metricFamilyLocallySmoothOn (half_pos (B.physicalTime_mem n _).1)
    (show S.halfTime (B.terminal n) ≤ B.terminal n from hh.trans (B.initial_lt_terminal n).le)
    (B.terminal n).2.2
  have hu := (hK.restrict hg hh (B.initial_lt_terminal n) le_rfl).unique (B.fundamental n)
  have hrow (y : S.Space) : B.kernel n (B.physicalPole n) w y (w-r/c) =
      K (B.physicalPole n) w y (w-r/c) :=
    hu (x := ((w,B.physicalPole n),(w-r/c,y))) ⟨hai,huv,le_rfl⟩
  have h := pointedNashEntropy_parabolic_rescale (B.fundamental n) hai huv le_rfl c hc o
    (B.physicalPole n)
  have hw' : c * (w-o) = b := by rw [hw,add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have hv' : c * (w-r/c-o) = b-r := by
    rw [show w-r/c-o = w-o-r/c by ring,mul_sub,hw',mul_div_cancel₀ _ hc.ne']
  rw [hw',hv'] at h
  apply h.trans
  unfold pointedNashEntropy
  simp_rw [hrow]
  rfl

namespace FirstScaleNashProfile
variable {P : MetricFlowPair.{u} (Iio (0 : ℝ))} {s : P.times} {q : P.flow.Slice s} {W : ℝ}
    (A : FirstScaleNashProfile S P s q t p l W)

/-- On the same marked first-blowup slab as the original curvature-radius atlas,
every fixed unclipped waiting time retains the pointed Nash lower floor. -/
theorem eventually_slab_nash_lower (B : FirstBlowupSlab S t p l a s) (κ : ℕ → ℕ)
    (hκ : StrictMono κ) (hi : ∀ n, B.index n = A.index (κ n))
    (ht : ∀ n, B.terminal n = A.terminal (κ n))
    (hx : ∀ n, B.physicalPole n = A.sourcePoint (κ n))
    (hh : ∀ n, S.halfTime (B.terminal n) ≤ B.initial n) {r ε : ℝ}
    (hr : 0 < r) (ha : a ≤ (s : ℝ) - r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, W-ε < pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n))
      ((s : ℝ) - r) s (B.physicalPole n) := by
  filter_upwards [hκ.tendsto_atTop.eventually (A.lower r hr ε hε),
    hκ.tendsto_atTop.eventually (A.depth.eventually_ge_atTop r)] with n hN hdeep
  have hKA := A.original (κ n)
  change IsEvolvingHeatKernel S.solution.family.metric (S.halfTime (A.terminal (κ n)))
    (A.terminal (κ n)) (A.kernel (κ n)) at hKA
  rw [← ht n] at hKA
  rw [B.nash_eq_original_kernel n hKA (hh n) r hr ha,ht n,hx n]
  have hc : 0 < (l (A.index (κ n)) : ℝ)^2 := MetricFlow.sq_scale_pos
  have hclip : r / (l (A.index (κ n)) : ℝ)^2 ≤ (A.terminal (κ n) : ℝ)/2 :=
    (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hdeep)
  change W-ε < pointedNashEntropy S.solution.family.metric (A.kernel (κ n))
    ((A.terminal (κ n) : ℝ) - min ((A.terminal (κ n) : ℝ)/2) (r/(l (A.index (κ n)) : ℝ)^2))
    (A.terminal (κ n)) (A.sourcePoint (κ n)) at hN
  simpa only [FirstBlowupSlab.dilation,hi,min_eq_right hclip] using hN

end FirstScaleNashProfile
end BryantBlueprint
