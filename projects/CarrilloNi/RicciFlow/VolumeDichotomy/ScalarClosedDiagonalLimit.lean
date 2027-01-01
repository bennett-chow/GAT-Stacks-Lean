/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalSource
import RicciFlow.VolumeDichotomy.AncientClosedHeatLimit
import RicciFlow.VolumeDichotomy.ClosedWeakToStrong

/-! # The ancient limit at the varying outer scalar scales -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A canonical admissible tail exists for each outer index, however the
positive outer scales vary. -/
def scalarDiagonalTail (B : ClosedBlowupSource (E := E) (N := N)) (n : ℕ) (q : ℝ) :
    ClosedPoleSlabTail B (2 * scalarSourceDepth n q + 1) 1 zero_le_one :=
  (exists_closedPoleSlabTail B _ 1 zero_le_one).some

namespace ClosedPoleSlabTail
variable {n : ℕ} {q h : ℝ} (W : ClosedPoleSlabTail B (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
variable (j : ℕ) (hq : 0 < q) (hh : h ≤ q / 2)

/-- The true heat kernel of the doubly rescaled closed row. -/
def scalarDiagonalKernel : KernelFunction N := by
  letI : CompactSpace N := ⟨B.closed⟩
  letI : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact heatKernelOverOfLocallySmooth (W.scalarRecanonicalMetric j hq) ordConnected_Icc
    (W.scalarRecanonicalRicciFlowOn (n := n) j hq hh le_rfl).locallySmooth

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
theorem scalarDiagonalKernel_spec :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    ∀ a ∈ Icc (-((n : ℝ) + 1)) h, ∀ b ∈ Icc (-((n : ℝ) + 1)) h, a ≤ b →
      IsEvolvingHeatKernel (W.scalarRecanonicalMetric j hq) a b
        (W.scalarDiagonalKernel j hq hh) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth _ ordConnected_Icc
    (W.scalarRecanonicalRicciFlowOn (n := n) j hq hh le_rfl).locallySmooth

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Weak-to-strong splitting on the actual doubly rescaled metric and its native kernel. -/
theorem scalarStronglySplit_of_weak {δ ε r : ℝ} (hh₀ : 0 ≤ h) (hδ : 0 < δ) (hε : 0 < ε)
    (hr : 0 < r) (hs : -((n : ℝ) + 1) ≤ splittingStart h δ r)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε) {x : N} {k : ℤ}
    (hy : let : CompactSpace N := ⟨B.closed⟩
      IsWeaklySplit (W.scalarRecanonicalMetric j hq) (W.scalarDiagonalKernel j hq hh) h δ r x k) :
    let : CompactSpace N := ⟨B.closed⟩
    IsStronglySplit (W.scalarRecanonicalMetric j hq)
      (W.scalarDiagonalKernel j hq hh) h ε r x k := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  have hab : -((n : ℝ) + 1) ≤ h := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF := W.scalarRecanonicalRicciFlowOn (n := n) j hq hh le_rfl
  obtain ⟨y,hy⟩ := hy
  apply exists_strongSplittingMap_of_weak
    (W.scalarDiagonalKernel_spec j hq hh _ ⟨le_rfl,hab⟩ _ ⟨hab,le_rfl⟩ hab)
    (hF.locallySmooth _ ⟨le_rfl,hab⟩ _ ⟨hab,le_rfl⟩ hab) hs le_rfl hε hδ hr hsmall _ hy
  intro t ht z V
  apply (hF.hasDerivAt _ z V V).deriv.ge
  rw [interior_Icc]
  exact ⟨hs.trans_lt ht.1,ht.2⟩

end ClosedPoleSlabTail

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- For any diagonal row indices and chosen poles, the two successive physical
rescalings have a future-continuous ancient metric-flow limit with singleton
pole at the prescribed positive time. -/
theorem exists_ancientLimit_of_scalar_closed_diagonal
    (B : ClosedBlowupSource (E := E) (N := N)) {h : ℝ} (hh : 0 < h)
    (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hsmall : ∀ n, h ≤ q n / 2)
    (W : ∀ n, ClosedPoleSlabTail B (2 * scalarSourceDepth n (q n) + 1) 1 zero_le_one)
    (j : ℕ → ℕ) (p : ℕ → N) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    Nonempty (AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh.le n ((W n).scalarRecanonicalMetric (j n) (hq n))
        ((W n).scalarRecanonicalRicciFlowOn (n := n) (j n) (hq n) (hsmall n) le_rfl) (p n))) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact exists_ancientLimit_of_closedRicciFlow_rows hh.le _ _ p

end RicciFlow.VolumeDichotomy

