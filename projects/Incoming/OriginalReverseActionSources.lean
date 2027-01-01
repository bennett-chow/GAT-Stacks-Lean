/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseAction
import OriginalSmoothRowTestingSources

/-! # Uniform exhaustion at all completed poles -/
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

/-- Choose the domain threshold before the pole. Use the given physical family
simultaneously for every reverse time, including both endpoints. -/
def nativeCompletedExhaustionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α a c T K K₀ m : ℝ) (ha : a < c),
    α < a → c < T → nativeVarianceGeometry S α T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 < K₀ → 0 ≤ m → (∀ t ∈ Ico a T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    IsFiniteMeasure (μ a) →
    let H := K₀ / (T - c) ^ m
    ∀ ε : ℝ, 0 < ε → ∃ C : Set M, IsCompact C ∧
      ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) → C ⊆ (W : Set M) →
        let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
        let SW := solutionOnRestrictOpen S W
        let R := (exists_unique_scalar_open_L2_restriction (g c) W).choose
        let hT := sub_pos.mpr ha
        ∃ F : NativeSlabEvolution (c := c) SW hT,
        ∀ {X : Type*} [MetricSpace X] (G : Set X)
            (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (J : ℝ → G → (M →ᵇ ℝ) → ℝ)
            (k : ∀ t, X → Lp ℝ 2 (μ t)),
          (∀ s ∈ Ico a T, nativeHeatRowFamily (μ s) (Subtype.val : G → X)
            (K₀ / (T - s) ^ m) (T - s) (J s) (k s)) →
          (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
          ∀ z : X, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P →
          let h := R (k c z)
          nativeReverseGradientBound SW hT F h (H * Real.exp (K * (c - a))) ∧
          nativeMovingSquare (SW.family.metric c) (fun t => SW.family.metric (c - t)) hT
            (fun r hr => F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩)
            (F.scalarH1 h) (F.scalarL2 h) K ∧
          ∀ (s : ℝ) (hs : s ∈ Icc a c),
            let τ : Icc (0 : ℝ) (c - a) :=
              ⟨c - s, sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 c⟩
            let l := scalarOpenL2Isometry (g c) W (F.scalarL2 h τ)
            (∀ᵐ x ∂μ s, 0 ≤ l x ∧ l x ≤ k s z x) ∧
            (∫ x, |k s z x - l x| ∂μ s) ≤ ε ∧ (∫ x, (k s z x - l x) ^ 2 ∂μ s) ≤ H * ε


/-- One proper interval, one compact threshold and a common evolution.
The terminal gap is retained in both the error and the action. -/
theorem native_completed_exhaustion {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedExhaustionContract S := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ H ε hε
  have hr : Ico a T ⊆ D.regular :=
    fun _ ht => hg.1 ⟨hα.trans_le ht.1, ht.2⟩
  have hl := (hg.2 a c hα ha hc).2.1
  have hgap := sub_pos.mpr hc
  have hH : 0 ≤ H := div_nonneg h₀.le (Real.rpow_nonneg hgap.le _)
  obtain ⟨C, hC, he⟩ := native_conjugate_slab S hS a c T K H ha hc hr hk hH hK hl hμ ε hε
  refine ⟨C, hC, ?_⟩
  intro W hW hsub _σ SW R hT
  obtain ⟨⟨F⟩, hF⟩ := he W hW hsub
  refine ⟨F, ?_⟩
  intro X _ G P J k hrow ht z hν h
  have sub : Icc a c ⊆ Ico a T := fun _ hs => ⟨hs.1, hs.2.trans_lt hc⟩
  have cap (s : ℝ) (hs : s ∈ Icc a c) : ∀ᵐ x ∂μ s, 0 ≤ k s z x ∧ k s z x ≤ H := by
    have hle : K₀ / (T - s) ^ m ≤ H := div_le_div_of_nonneg_left h₀.le
      (Real.rpow_pos_of_pos hgap _) (Real.rpow_le_rpow hgap.le (sub_le_sub_left hs.2 T) hm)
    exact ((hrow s (sub hs)).1 z).1.mono fun _ hx => ⟨hx.1, hx.2.trans hle⟩
  have hn : ‖k c z‖ ^ 2 ≤ H := ((hrow c (sub (right_mem_Icc.mpr ha.le))).1 z).2.2
  have htrial := native_coherent_trials S hS α a c T P hα ha hc hg (fun s => k s z)
    (fun s hs => (cap s hs).mono fun _ hx => hx.1) hν
    (fun s hs => ht s (sub (Ico_subset_Icc_self hs)))
  have hh := hF F (fun s => k s z) cap hn htrial
  refine ⟨native_reverse_action SW c _ K H hT F h ?_ hh.1, hh⟩
  have hop : ‖R‖ ≤ 1 := (exists_unique_scalar_open_L2_restriction (g c) W).choose_spec.1.2.1
  have hr' : ‖h‖ ≤ ‖k c z‖ :=
    (R.le_of_opNorm_le hop (k c z)).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (norm_nonneg h) hr' 2).trans hn

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_exhaustion))

end DifferentialGeometry.PDE.RicciFlow
end
