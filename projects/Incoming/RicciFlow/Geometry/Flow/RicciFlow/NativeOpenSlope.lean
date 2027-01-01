/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit

/-! # Cutoff sequences from the logarithm on an open locus -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The slope is tested on one compact subset of W at a time. -/
def nativeSupportSmoothing (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (W : TopologicalSpace.Opens M) (f τ : M → ℝ) : Prop :=
  ∀ K : Set M, IsCompact K → K ⊆ (W : Set M) →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ x ∈ K,
    |v x - f x| ≤ δ ∧ normGradSqFun g v x ≤ (1 + ε) ^ 2 * τ x

/-- Lift the logarithmic cutoffs and use local smoothings on their closed
supports. Full measure is required only at the physical source. -/
def nativeOpenSlopeContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (W : TopologicalSpace.Opens M) : Prop :=
  ∀ s b : ℝ, s < b → nativeOpenLogSlab S W b (b - s) →
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∀ᵐ x ∂μ, x ∈ (W : Set M)) →
    ∀ (f τ : M → ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ (W : Set M), |f x| ≤ B) →
      Integrable τ μ → (∀ᵐ x ∂μ, 0 ≤ τ x) →
      nativeSupportSmoothing g W f τ → nativeSlopeCore g f τ

/-- A single sequence has both vanishing costs in the ambient volume. -/
def nativeOpenSequenceContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (W : TopologicalSpace.Opens M) : Prop :=
  ∀ s b : ℝ, s < b → nativeOpenLogSlab S W b (b - s) →
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    ∃ χ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ j, HasCompactSupport (χ j) ∧ tsupport (χ j : M → ℝ) ⊆ (W : Set M) ∧
        ∀ x, χ j x ∈ Icc 0 1) ∧
      (∀ x ∈ (W : Set M), Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
      Tendsto (fun j => ∫ x, |ΔG g (χ j) x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, normGradSqFun g (χ j) x ∂μ) atTop (𝓝 0)

open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private lift_test lap_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit

local notation "II" => 𝓘(ℝ, E)
private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩

/-- Lift every member of the sequence before comparing either cost. -/
theorem native_open_sequence {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (W : TopologicalSpace.Opens M) :
    nativeOpenSequenceContract S W := by
  intro s b hs h g μ
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨L, K, hl, hp, hΔ⟩ := h
  have h0 := hΔ 0 (left_mem_Icc.mpr (sub_nonneg.mpr hs.le))
  rw [add_zero, sub_sub_cancel] at h0
  let η := logCut L
  have hs' := logCut_support L hp
  have hb (j : ℕ) (x : W) : η j x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hl x)))
  choose χ hc hi hu he using fun j => lift_test W (η j) (hs' j) (hb j)
  have hcost : Tendsto (fun j => ∫ x, |ΔG g (χ j) x| ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun j => integral_nonneg fun x => abs_nonneg _) (fun j => ?_) ht
    rw [lap_transfer g W (η j) (χ j) (hi j) (he j)]
    exact (lap_cost (g.restrictOpen W) L j (hs' j) K h0).2
  refine ⟨χ, fun j => ⟨hc j, hi j, hu j⟩, ?_, hcost, ?_⟩
  · intro x hx
    exact (tendsto_cutoff (-L ⟨x, hx⟩)).congr' (Eventually.of_forall fun j =>
      (he j ⟨x, hx⟩).symm)
  refine squeeze_zero (fun j => integral_nonneg (normGradSqFun_nonneg g (χ j)))
    (fun j => ?_) hcost
  have hd : Integrable (ΔG g (χ j)) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g (χ j)).continuous
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g (χ j) (hc j)))
  exact (gradient_cost g (χ j) (hc j) (hu j) hd.abs).2

/-- The cutoff tends to one at every point of W. Thus its support
eventually contains each such point, even without nesting. -/
theorem native_open_slope {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (W : TopologicalSpace.Opens M) :
    nativeOpenSlopeContract S W := by
  intro s b hs hl g μ hW f τ B hB hf hi hn hv
  obtain ⟨χ, hc, ht, _, he⟩ := native_open_sequence S W s b hs hl
  refine ⟨hi, hn, χ, fun j => ⟨(hc j).1, (hc j).2.2⟩, hW.mono ht, he, ?_⟩
  intro ε hε
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hd' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v ha using fun j => hv _ (hc j).1 (hc j).2.1 ε hε (δ j) (hd j)
  refine ⟨B + 1, v, by positivity, ?_, ?_⟩
  · filter_upwards [hW] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hd'
    filter_upwards [(ht x hx).eventually_ne one_ne_zero] with j hj
    exact (ha j x (subset_tsupport _ hj)).1
  intro j
  apply ae_of_all
  intro x hx
  refine ⟨?_, (ha j x hx).2⟩
  have hδ : δ j ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have htri := abs_add_le (v j x - f x) (f x)
  rw [sub_add_cancel] at htri
  exact htri.trans
    ((add_le_add ((ha j x hx).1.trans hδ) (hf x ((hc j).2.1 hx))).trans_eq (add_comm _ _))

end DifferentialGeometry.PDE.RicciFlow
end
