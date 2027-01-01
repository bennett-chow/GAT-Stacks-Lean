/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Metric.TangentCone
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The diagonal tangent transfer retains every prescribed scale and extracts
source indices only. -/

noncomputable section
open Set Metric
namespace Metric
open Filter
open scoped Topology

/-- A rescaled limit of a pointed limit is realized by rescaled members of the
original sequence. The prescribed scale sequence is retained without extraction. -/
theorem TendstoPointedGromovHausdorff.exists_rescaled_subsequence
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [mY : PseudoMetricSpace Y] {p : Y}
    {Z : Type*} [PseudoMetricSpace Z] {q : Z}
    (h : TendstoPointedGromovHausdorff X o p)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hg : @TendstoPointedGromovHausdorff (fun _ => Y)
      (fun n => mY.rescale (c n) (hc n)) (fun _ => p) Z _ q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      @TendstoPointedGromovHausdorff (fun n => X (φ n))
        (fun n => (mX (φ n)).rescale (c n) (hc n)) (fun n => o (φ n)) Z _ q := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have he (k : ℕ) := (h.rescale (c k) (hc k)) (R k) (hR k) (δ k) (hδ k)
  obtain ⟨φ, hφ, hφf⟩ := extraction_forall_of_eventually he
  choose f hbase hdist hdense using hφf
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  refine ⟨φ, hφ, ?_⟩
  exact @tendstoPointedGromovHausdorff_of_approximation_chain
    (fun n => X (φ n)) (fun _ => Y)
    (fun n => (mX (φ n)).rescale (c n) (hc n))
    (fun n => mY.rescale (c n) (hc n)) (fun n => o (φ n)) (fun _ => p) Z _ q
    hg R δ hR hRtop tendsto_one_div_add_atTop_nhds_zero_nat f hbase hdist hdense

/-- A subsequential tangent of a pointed limit is realized by rescaled original
source spaces. Positivity and convergence of the tangent scales are retained. -/
theorem IsTangentCone.exists_source_realization
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p : Y}
    {Z : Type*} [PseudoMetricSpace Z] {q : Z}
    (ht : IsTangentCone p q) (h : TendstoPointedGromovHausdorff X o p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ, ∃ hr : ∀ n, 0 < r n,
      Tendsto r atTop (𝓝 0) ∧
        @TendstoPointedGromovHausdorff (fun n => X (φ n))
          (fun n => (mX (φ n)).rescale (r n)⁻¹ (inv_pos.mpr (hr n)))
          (fun n => o (φ n)) Z _ q := by
  obtain ⟨r, hr, hrzero, hlimit⟩ := ht
  obtain ⟨φ, hφ, hdiag⟩ := h.exists_rescaled_subsequence
    (fun n => (r n)⁻¹) (fun n => inv_pos.mpr (hr n)) hlimit
  exact ⟨φ, hφ, r, hr, hrzero, hdiag⟩
end Metric
