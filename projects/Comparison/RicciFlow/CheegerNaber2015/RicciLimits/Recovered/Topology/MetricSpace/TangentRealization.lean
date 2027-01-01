/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedDiagonal
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Tangent realization at arbitrary limit points with bounded original-center displacement. -/

noncomputable section
namespace Metric
open Filter
open scoped Topology

/-- Rescaled limits at any point of a pointed limit are realized by original
source spaces, with uniformly bounded source-center displacement and unchanged scales. -/
theorem TendstoPointedGromovHausdorff.exists_recentered_rescaled_subsequence
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [mY : PseudoMetricSpace Y] {p : Y}
    {Z : Type*} [PseudoMetricSpace Z] {q : Z}
    (h : TendstoPointedGromovHausdorff X o p) (x : Y)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hg : @TendstoPointedGromovHausdorff (fun _ => Y)
      (fun n => mY.rescale (c n) (hc n)) (fun _ => x) Z _ q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ n, X (φ n),
      (∀ n, dist (y n) (o (φ n)) ≤ dist x p + 2) ∧
        @TendstoPointedGromovHausdorff (fun n => X (φ n))
          (fun n => (mX (φ n)).rescale (c n) (hc n)) y Z _ q := by
  obtain ⟨φ, hφ, y, hbound, hrec⟩ := h.exists_recentered_subsequence x
  obtain ⟨ψ, hψ, hdiag⟩ := hrec.exists_rescaled_subsequence c hc hg
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => y (ψ n), fun n => hbound (ψ n), hdiag⟩

/-- A tangent at any point of a pointed limit comes from rescaled original
source spaces with controlled center displacement. -/
theorem IsTangentCone.exists_recentered_source_realization
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p x : Y}
    {Z : Type*} [PseudoMetricSpace Z] {q : Z}
    (ht : IsTangentCone x q) (h : TendstoPointedGromovHausdorff X o p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ n, X (φ n),
      (∀ n, dist (y n) (o (φ n)) ≤ dist x p + 2) ∧
        ∃ r : ℕ → ℝ, ∃ hr : ∀ n, 0 < r n, Tendsto r atTop (𝓝 0) ∧
          @TendstoPointedGromovHausdorff (fun n => X (φ n))
            (fun n => (mX (φ n)).rescale (r n)⁻¹ (inv_pos.mpr (hr n))) y Z _ q := by
  obtain ⟨r, hr, hrzero, hlimit⟩ := ht
  obtain ⟨φ, hφ, y, hbound, hdiag⟩ := h.exists_recentered_rescaled_subsequence
    x (fun n => (r n)⁻¹) (fun n => inv_pos.mpr (hr n)) hlimit
  exact ⟨φ, hφ, y, hbound, r, hr, hrzero, hdiag⟩
end Metric
