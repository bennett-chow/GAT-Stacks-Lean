/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenCharts
import RicciFlow.Bamler.MetricFlow.SliceManifold

/-! # The two children of `RowSlicePointKernelLimitStatementGen'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742–5856; the points of `ℛ` are reached within `C` at l.5810); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_compactness_sequence_pts` (l.4050) with the remark after it
(l.4069), `Thm_smooth_convergence` (l.5430) and `Thm_conv_parab_nbhd` (l.6202).

The frozen `RowSlicePointKernelLimitStatementGen'` (`RowSliceGenCharts.lean`) asks: in the row
setting, a within-`C` limit `μ` of the backward kernels of good row points (`r_Rm ≥ ρ`,
`f ≤ G`) is the backward kernel of a point of `R_{-a}`. It splits into two children.

* `LimitPointRegularGen'` (**(a)**): the good row points subconverge within `C` to a point `p`
  of the time `-a` slice of the regular part (`SliceManifold R.flow (-a) n`). **This step is
  not stated in the paper.** At l.5810 the paper goes the other way: it starts from a point
  of `ℛ` and chooses row points converging to it. That good row points converge, after a
  subsequence, to a point of `ℛ_{-a}` is supplied by Bamler II: Theorem 6.20 for the kernels,
  Definition 9.30 with the radius floor, and Theorem 9.31(a) (`ℛ* ⊂ ℛ^∞`). The row hypotheses
  are kept, because the generic metric-flow form is false (Bamler II, Remark 6.21; see
  `SingularExamplesKernelLimit.lean`).
* `KernelConvergenceGen'` (**(b)**): if the good row points converge within `C` to a point
  `p` (which in this formalization, Definition 6.10 in kernel form, means that their backward
  kernels converge within `C` to the backward kernel of `p`), then the limit `μ` of their
  kernels is the kernel of `p`. This is the identification step of `Thm_conv_parab_nbhd`
  for the limit point: kernel limits within a correspondence are unique. It needs no row
  geometry.

`limitPointRegularFloor_of_le` converts the floor `f ≤ G` into the single-scale floor
`f ≤ ρ'⁻¹`, `r_Rm ≥ ρ'` used by Lane C's regular-scale statements.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open RicciFlow.Bamler.Variance
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Child (a): good row points subconverge to a point of `ℛ_{-a}` (a step the paper does
not state).** In the row setting of `RowSlicePointKernelLimitStatementGen'`, row points
`x m` of the rows `φ (σ m)` at the slices `t (φ (σ m))`, with curvature radius `≥ ρ` and pole
potential `≤ G`, have a further subsequence `σ'` converging within `C` to a point `p` of the
space-time of `R` which lies in the `n`-dimensional slice `SliceManifold R.flow (-a) n` of the
regular part.

Why true. The potential bound and the Gaussian bounds put the points within a fixed distance
of `H_n`-centres, so Bamler II, Theorem 6.20, gives a further subsequence whose kernels converge
within `C`. The radius floor and the volume floor from `f ≤ G` give a witness of Bamler II,
Definition 9.30, at the limit, and Theorem 9.31(a) (`ℛ* ⊂ ℛ^∞`) and `Thm_conv_parab_nbhd` make
the limit a point of `ℛ` at time `-a`, in an `n`-dimensional chart. The generic statement
without the row floors is false (Bamler II, Remark 6.21). -/
def LimitPointRegularGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ,
  ∀ x : ∀ m, (X (φ (σ m))).data.M,
    (∀ m, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ m))).data.S (x m) (t (φ (σ m)))) →
    (∀ m, kernelPotential (X (φ (σ m))).data.S.base.metric (X (φ (σ m))).kernel
      (t (φ (σ m))) (X (φ (σ m))).time (X (φ (σ m))).data.basepoint (x m) ≤ G) →
    ∃ σ' : ℕ → ℕ, StrictMono σ' ∧ ∃ p : R.flow.SpaceTime,
      (∃ z : MetricFlow.SliceManifold R.flow (-a) n,
        ((z : R.flow.regularPart) : R.flow.SpaceTime) = p) ∧
      RowPointsConvergeWithin C (fun m => σ (σ' m)) (fun m => t (φ (σ (σ' m))))
        (fun m => x (σ' m)) p

/-- **Child (b): the kernel limit at a within-`C` limit point is its kernel** (Bamler II,
`Thm_conv_parab_nbhd`, identification of the limit). In the row setting, let row points
`xs m` of the kernel-slab pairs along `φ ∘ σ`, at the slices `t (φ (σ m))`, have backward
kernels converging within `C` (reindexed along `σ`) to a conjugate heat flow `μ` of `R` on the
open past of `-a`, and converge within `C` to a point `p` of `R`. Then `μ` is the backward
kernel of a point of `R_{-a}` (namely of `p`).

Why true. Point convergence within `C` is convergence of the backward kernels (Definition 6.10,
kernel form), and limits of conjugate heat flows within a correspondence are unique: at almost
every time of each compact interval of the open past the embedded limits are `W₁`-limits of
one sequence, the embeddings are isometric, and the reproduction formula carries equality
from a later time to every earlier time. -/
def KernelConvergenceGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ σ : ℕ → ℕ, StrictMono σ →
  ∀ xs : ∀ m, ((X (φ (σ m))).kernelSlabPair
      (hrows.hasRegularKernelSlab (φ (σ m)))).flow.SpaceTime,
    (∀ m, ((xs m).time : ℝ) = t (φ (σ m))) →
  ∀ (ha' : -a ∈ R.times)
    (μ : (R.flow.restrict (inter_subset_left :
      R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map σ))
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R (o.map σ)).times ∩
        Iio (o.elim (-a) fun m => ((xs m).time : ℝ)))
      (fun _ => inter_subset_left)
      (fun o => match o with
        | none => μ
        | some m => MetricFlow.kernelFlowFrom _ (xs m).time (xs m).point inter_subset_left
            fun _ hs => hs.2.le) ∅ →
  ∀ p : R.flow.SpaceTime,
    (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => rowSlabFamily X hrows.hasRegularKernelSlab φ R (o.map σ)) p xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => rowSlabFamily X hrows.hasRegularKernelSlab φ R (o.map σ)) p xs o).point)
      ∅ →
    ∃ q : R.flow.Slice ⟨-a, ha'⟩,
      μ = MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ q inter_subset_left fun _ hs => hs.2.le

/-- **The floor conversion.** The two floors `r_Rm ≥ ρ` and `f ≤ G` imply the single-scale
floors `r_Rm ≥ ρ'` and `f ≤ ρ'⁻¹` of Lane C's regular-scale statements, for
`ρ' = min ρ (max G 1)⁻¹ > 0`. -/
theorem limitPointRegularFloor_of_le {ρ G : ℝ} (hρ : 0 < ρ) {r : ℝ≥0∞} {f : ℝ}
    (hr : ENNReal.ofReal ρ ≤ r) (hf : f ≤ G) :
    0 < min ρ (max G 1)⁻¹ ∧ ENNReal.ofReal (min ρ (max G 1)⁻¹) ≤ r ∧
      f ≤ (min ρ (max G 1)⁻¹)⁻¹ := by
  have hG : 0 < max G 1 := lt_max_of_lt_right one_pos
  have hpos : 0 < min ρ (max G 1)⁻¹ := lt_min hρ (inv_pos.2 hG)
  refine ⟨hpos, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr, ?_⟩
  have h1 : max G 1 ≤ (min ρ (max G 1)⁻¹)⁻¹ := by
    rw [le_inv_comm₀ hG hpos]
    exact min_le_right _ _
  linarith [le_max_left G 1]

end RicciFlow.Bamler.Structure
