/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateOrder
import OriginalConjugateTransposeSources

/-! # Domination by the coherent physical row -/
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
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A finite-domain reverse solution is bounded above by the coherent slice.
The only sign assumption is on the final density. -/
def nativeConjugateOrderContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c b K : ℝ) (ha : a < c), c < b → Ico a b ⊆ D.regular →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → (∀ t ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g t) x) →
    slabLogLaplacian S a (c - a) → IsFiniteMeasure (μ a) →
    ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) →
        let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
        let SW := solutionOnRestrictOpen S W
        let R := (exists_unique_scalar_open_L2_restriction (g c) W).choose
        let hT := sub_pos.mpr ha
        ∀ (F : NativeSlabEvolution (c := c) SW hT) (h : Lp ℝ 2 (μ c))
          (s : ℝ) (hs : s ∈ Ico a c) (k : Lp ℝ 2 (μ s)), (∀ᵐ x ∂μ c, 0 ≤ h x) →
          (∀ f : M →ᵇ ℝ, ‖f‖ ≤ 1 → ∃ V, nativeContinuousHeat S s b V ∧ V s = f ∧
            (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ 1) ∧
            (∫ x, k x * f x ∂μ s) = ∫ x, V c x * h x ∂μ c) →
          let τ : Icc (0 : ℝ) (c - a) :=
            ⟨c - s, sub_nonneg.mpr hs.2.le, sub_le_sub_left hs.1 c⟩
          let l := scalarOpenL2Isometry (g c) W (F.scalarL2 (R h) τ)
          (∀ᵐ x ∂μ s, 0 ≤ l x ∧ l x ≤ k x) ∧
          ∀ H : ℝ, (∀ᵐ x ∂μ s, k x ≤ H) →
            (∫ x, (k x - l x) ^ 2 ∂μ s) ≤ H * ∫ x, |k x - l x| ∂μ s


open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
open private domain_volume from OriginalConjugateTransposeSources
open private extended_backward_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalScalarRowLimit
open private scalar_extension_nonnegative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily
open private selected_backward_positive from
  RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

/-- Compare a fixed path to a sufficiently accurate path on a larger open set.
Only the latter changes when the desired tolerance changes. -/
theorem native_conjugate_order {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeConjugateOrderContract S := by
  intro hS a c b K ha hc hr g μ hk hK hl hμ W hW _σ SW R hT F h s hs k hp hrow τ l
  have hreg := (show Icc a c ⊆ Ico a b from fun _ p => ⟨p.1, p.2.trans_lt hc⟩).trans hr
  have hr' : Icc (c - (c - a)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  have hmet := F.metricBound s (by rw [sub_sub_cancel]; exact Ico_subset_Icc_self hs)
  have hi : MemLp (l : M → ℝ) 2 (μ s) :=
    (domain_volume (g c) (g s) W hmet (F.scalarL2 (R h) τ)).1
  have hd : μ s ≪ μ c := by
    unfold μ
    rw [riemannianVolumeMeasure_eq_withDensity (g c) (g s)]
    exact withDensity_absolutelyContinuous _ _
  have hf : IsFiniteMeasure (μ s) := by
    rcases hs.1.eq_or_lt with hz | hz
    · exact Eq.mp (congrArg (fun t => IsFiniteMeasure (μ t)) hz) hμ
    let Ω := ENNReal.ofReal (Real.exp (K * (b - a))) • μ a
    have : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact isFiniteMeasure_of_le Ω (regular_volume_bound S hS hk hr hK ⟨hz, hs.2.trans hc⟩)
  have hn : ∀ᵐ x ∂μ c, 0 ≤ l x := by
    have h₀ := ((exists_unique_scalar_open_L2_restriction (g c) W).choose_spec.1.2.2.2.2.2 h hp).1
    have h₁ := selected_backward_positive SW (isSolutionOn_restrictOpen S hS W) hT hr' F
      (R h) h₀ τ
    exact scalar_extension_nonnegative (g c) W _ h₁
  refine native_dominated_error (μ s) l k ‖h‖ (hi.integrable (by norm_num))
    ((Lp.memLp k).integrable (by norm_num)) (hd.ae_le hn) ?_
  intro δ hδ
  obtain ⟨C, hC, he⟩ := native_conjugate_transpose S hS a c b K ha hc hr hk hK hl hμ δ hδ
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  obtain ⟨O, ho, hu, _, hco⟩ := exists_open_between_and_isCompact_closure
    (hC.union hW) isOpen_univ (subset_univ _)
  let U : TopologicalSpace.Opens M := ⟨O, ho⟩
  have hWU : W ≤ U := subset_closure.trans (subset_union_right.trans hu)
  have hCU : C ⊆ (U : Set M) := subset_union_left.trans hu
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II U.isOpen)
  obtain ⟨G, _⟩ := native_domain_conjugate S hS a c ha hreg U hco
  let P := (exists_unique_scalar_open_L2_restriction (g c) U).choose
  let w := scalarOpenL2Isometry (g c) U (G.scalarL2 (P h) τ)
  have herr := he U hco hCU G h s hs k hrow
  refine ⟨w, herr.1.integrable (by norm_num), ?_, herr.2⟩
  have h₀ := ((exists_unique_scalar_open_L2_restriction (g c) U).choose_spec.1.2.2.2.2.2 h hp).1
  have hcmp : ∀ᵐ x ∂μ c, l x ≤ w x :=
    extended_backward_order S hS hT hr' hWU G F (P h) (R h)
      ((native_nested_source_order (g c) hWU).1 h) h₀ τ
  exact hd.ae_le hcmp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_conjugate_order))

end DifferentialGeometry.PDE.RicciFlow
end
