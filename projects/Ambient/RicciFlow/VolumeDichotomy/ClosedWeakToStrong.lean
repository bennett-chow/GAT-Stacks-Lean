/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalHeat
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow

/-! # Improving a transferred splitting coordinate on the actual closed source

Bamler III, Proposition 12.1 (existence clause). The metric, kernel, time
domain, smoothness and super Ricci inequality all come from the source flow.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] {B : ClosedBlowupSource (E := E) (N := N)}

namespace ClosedPoleSlabTail
omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- On an actual recanonicalized closed row every sufficiently accurate weak
coordinate gives a strong one at the same pole and scale. -/
theorem stronglySplit_of_transferred_weak {n : ℕ}
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    {h δ ε r : ℝ} (hh₀ : 0 ≤ h) (hh : h ≤ 1 / 2) (hδ : 0 < δ) (hε : 0 < ε)
    (hr : 0 < r) (hs : -((n : ℝ) + 1) ≤ splittingStart h δ r)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε) {x : N} {k : ℤ}
    (hy : let : CompactSpace N := ⟨B.closed⟩
      IsWeaklySplit (W.recanonicalMetric i) (W.recanonicalHeatKernel i h hh) h δ r x k) :
    let : CompactSpace N := ⟨B.closed⟩
    IsStronglySplit (W.recanonicalMetric i) (W.recanonicalHeatKernel i h hh) h ε r x k := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  have hab : -((n : ℝ) + 1) ≤ h := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF := W.recanonicalNativeRicciFlowOn i hh
  obtain ⟨y,hy⟩ := hy
  apply exists_strongSplittingMap_of_weak
    (W.recanonicalHeatKernel_spec i h hh _ ⟨le_rfl,hab⟩ _ ⟨hab,le_rfl⟩ hab)
    (hF.locallySmooth _ ⟨le_rfl,hab⟩ _ ⟨hab,le_rfl⟩ hab) hs le_rfl hε hδ hr hsmall _ hy
  intro q hq z V
  apply (hF.hasDerivAt _ z V V).deriv.ge
  rw [interior_Icc]
  exact ⟨hs.trans_lt hq.1, hq.2⟩

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Along any selected closed diagonal with errors tending to zero, strong
splitting holds eventually at *each* positive tolerance, with the prescribed
centers, times and radii. -/
theorem eventually_stronglySplit_of_transferred_weak
    (W : ∀ n : ℕ, ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one)
    (i : ℕ → ℕ) (x : ℕ → N) {h : ℝ} (hh₀ : 0 ≤ h) (hh : h ≤ 1 / 2)
    (δ r : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hs : ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) ≤ splittingStart h (δ n) (r n))
    {k : ℤ} (hy : let : CompactSpace N := ⟨B.closed⟩
      ∀ᶠ n in atTop, IsWeaklySplit ((W n).recanonicalMetric (i n))
        ((W n).recanonicalHeatKernel (i n) h hh) h (δ n) (r n) (x n) k)
    {ε : ℝ} (hε : 0 < ε) :
    let : CompactSpace N := ⟨B.closed⟩
    ∀ᶠ n in atTop, IsStronglySplit ((W n).recanonicalMetric (i n))
      ((W n).recanonicalHeatKernel (i n) h hh) h ε (r n) (x n) k := by
  let : CompactSpace N := ⟨B.closed⟩
  filter_upwards [hδ, hr, hs, hy, hlim.eventually_le_const
    (weakToStrongSplittingThreshold_pos ε)] with n hd hrad htime hweak hsmall
  exact (W n).stronglySplit_of_transferred_weak (i n) hh₀ hh hd hε hrad htime hsmall hweak

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy
