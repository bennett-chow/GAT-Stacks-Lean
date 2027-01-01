/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DualTensorDisk
import RicciFlow.Analysis.Elliptic.ResolutionFrame
import RicciFlow.Analysis.Elliptic.ResolvedDiskLaw
import RicciFlow.Analysis.Elliptic.RegularMassChart

/-! # From the smooth equation in normal coordinates to the trace test -/

open Filter InnerProductSpace Laplacian Matrix
open MeasureTheory.RegularMassChart
open scoped Topology InnerProductSpace

namespace Real

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n d : ℕ}
  {w : X → H} {a D : Fin d → ℝ} {f : Fin d → X → ℝ} {ℓ u old ratio : X → ℝ}
  {δ L A B c : ℝ} {y : X} {g : Fin n → ℝ}

/-- The solved metric G is in normal coordinates. The matrix T represents
the dual of the reference metric in its own normal frame. The singular
values s of the identity map relate the two frames at the center.
The bound on T is the reference bisectional curvature bound. -/
def HasResolvedTensorChart (w : X → H) (D : Fin d → ℝ) (f : Fin d → X → ℝ)
    (ℓ u old ratio : X → ℝ) (δ L A B c : ℝ) (y : X) (g : Fin n → ℝ) : Prop :=
  ∃ (χ : (Fin n → ℂ) → X) (b : (Fin n → ℂ) → H) (s : Fin n → ℝ)
    (G T : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (P : (Fin n → ℂ) → ℝ),
    let γ := fun i => axisMap (realAxis i) (imagAxis i)
    χ 0 = y ∧ b 0 = w y ∧ (∀ i, g i * s i ^ 2 = 1) ∧
    IsNormalPotential G P realAxis imagAxis ∧ IsStationaryMetric T ∧
    HasDiagonalTensorNorm G T s (fun z => ‖b z‖ ^ 2) ∧
    (∀ k, AnalyticAt ℂ (fun z => ⟪w (χ (γ k z)), b (γ k z)⟫_ℂ) 0) ∧
    (∀ i k, axisSum (realAxis k) (imagAxis k) (fun z => (T z i i).re) / 4 ≤ B * s k ^ 2) ∧
    (∀ i l, IsSectionLog (f l ∘ (χ ∘ γ i)) δ (D l) (s i ^ 2)) ∧
    ∀ i, IsResolvedDiskLaw (fun z => log (G (γ i z)).det.re) (P ∘ γ i)
      (u ∘ (χ ∘ γ i)) (ℓ ∘ (χ ∘ γ i)) (old ∘ (χ ∘ γ i)) (ratio ∘ (χ ∘ γ i))
      L A c (s i ^ 2)

/-- The signed curvature identity and the pole inequality are consequences
of the normal primitives, the determinant equation and the tensor norm. -/
theorem HasResolvedTensorChart.frame
    (chart : HasResolvedTensorChart w D f ℓ u old ratio δ L A B c y g)
    (density : ∀ x, ratio x = L * (u x - old x) + ∑ i, a i * f i x) (hl : 0 ≤ L) :
    HasResolutionFrame w a D f ℓ u δ L A B c y g := by
  obtain ⟨χ, b, s, G, T, P, ctr, dual, sig, met, ref, norm, pairing, bis, sec, eq⟩ := chart
  let γ := fun i : Fin n => axisMap (realAxis i) (imagAxis i)
  have center (i) : γ i 0 = 0 := by simp [γ, axisMap]
  have src := met.stationary_metric
  have axes := fun i => norm.axes src ref (realAxis i) (imagAxis i)
  have hp (i) : ContDiffAt ℝ 2 (P ∘ γ i) 0 :=
    (met.potential.comp (axisMap_contDiff _ _)).contDiffAt.of_le (by simp)
  choose lell lu cost W smooth lower law using fun i =>
    (eq i).split (a := a) (s := fun l => f l ∘ (χ ∘ γ i))
      (fun z => density (χ (γ i z))) (hp i) (met.lap_axis i) hl
  refine ⟨s, fun i => -Δ (W i) 0 / 4, fun i => χ ∘ γ i, fun i => b ∘ γ i,
    fun k => tensorSecond G T (realAxis k), fun k => tensorSecond G T (imagAxis k),
    fun i k => axisSum (realAxis k) (imagAxis k) (fun z => (T z i i).re) / 4,
    ?_, sig, ?_, ?_, pairing, fun k => norm.smooth src ref _ _,
    fun k => (axes k).1, fun k => (axes k).2, ?_, lower, bis, sec, lell, lu, cost⟩
  · simpa only [dual] using norm.center src ref
  · exact fun k => (congrArg χ (center k)).trans ctr
  · exact fun k => (congrArg b (center k)).trans dual
  exact fun i => met.curvature i (smooth i) (fun l => (sec i l).1) (law i) T

end Real
