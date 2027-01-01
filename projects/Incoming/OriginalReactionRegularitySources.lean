/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReactionRegularity
import OriginalInteriorHessianSources

/-! # Smooth interior representative of the prescribed completed density on the original family -/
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Recover one smooth representative of the completed row on every
interior cylinder. The scalar in the jet conclusion is the original product class. -/
def nativeCompletedSmoothLiftContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  IsSolutionOn S → ∀ (α a c T K K₀ m : ℝ), a < c →
    α < a → c < T → nativeVarianceGeometry S α T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 < K₀ → 0 ≤ m → (∀ t ∈ Ico a T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    IsFiniteMeasure (μ a) →
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (J : ℝ → G → (M →ᵇ ℝ) → ℝ)
      (k : ∀ t, X → Lp ℝ 2 (μ t)),
      (∀ s ∈ Ico a T, nativeHeatRowFamily (μ s) (Subtype.val : G → X)
        (K₀ / (T - s) ^ m) (T - s) (J s) (k s)) →
      (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ z : X, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P →
      let τ := timeMeasure (c - a)
      ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        ∀ l u : ℝ, 0 < l → l < u → u < c - a →
        ∀ V : Set Eucl, IsOpen V → closure V ⊆ O →
        let σ₀ := (volume.restrict (Icc l u)).prod (volume.restrict V)
        let κ := scalarHeatChartInverse (I := II) β
        let ν := (volume : Measure Eucl).restrict O
        let σ := τ.prod ν
        let F := fun r y => k (c - r) z (κ y)
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g (c - p.1)) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g (c - p.1)) (κ p.2)
        ∃ (U H₀ : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ᵐ r ∂τ, (fun y => U (r, y)) =ᵐ[ν] F r) ∧
          (∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)) ∧
          (H₀ =ᵐ[σ] fun p => -R p * U p) ∧
          (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 (c - a) ×ˢ O →
            (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂σ) =
              (∑ i, ∑ j, ∫ p, A i j p * D i p *
                fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂σ) -
                ∫ p, (ρ p * H₀ p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂σ) ∧
          (∀ m : ℕ, ∃ J₀ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 σ₀,
            HasProductWeakJet m σ₀ (Ioo l u ×ˢ V) U J₀) ∧
          ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo l u ×ˢ V) ∧ U =ᵐ[σ₀] v ∧
            ∀ w : ℝ × Eucl → ℝ, ContinuousOn w (Ioo l u ×ˢ V) →
              w =ᵐ[σ₀] U → EqOn w v (Ioo l u ×ˢ V)

open private reversedInterval reversed_metric_smooth reversed_chart_density_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

open private native_chart_coefficients from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- All mixed derivatives and a unique smooth lift for the prescribed
completed density, retaining its original normalized weak equation. -/
theorem native_completed_smooth_lift {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedSmoothLiftContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs
    l u hl hlu hu' V hV hVO σ₀ κ ν σ F ρ A R
  obtain ⟨U, H₀, W, hu, hd, hsr, hw, _⟩ := native_completed_curvature_source S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
  have hrev := reversed_metric_smooth S hS c
  have hr : Icc 0 (c - a) ⊆ (reversedInterval D c).regular := by
    intro r h
    exact hg.1 ⟨hα.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  let Ω := Ioo 0 (c - a) ×ˢ O
  have hop : IsOpen Ω := isOpen_Ioo.prod ho
  obtain ⟨_, hρ, _, hne⟩ := native_chart_coefficients hrev β
  have hsub := Set.prod_mono (Ioo_subset_Icc_self.trans hr) (subset_closure.trans hs)
  have hrho : ContDiffOn ℝ ∞ ρ Ω := hρ.mono hsub
  have hvel : ContDiffOn ℝ ∞ (fun p => fderiv ℝ ρ p (1, 0)) Ω :=
    (hrho.fderiv_of_isOpen hop (by simp)).clm_apply contDiffOn_const
  have hR : ContDiffOn ℝ ∞ R Ω := by
    have hn : ∀ p ∈ Ω, ρ p ≠ 0 := fun p hp => hne p (hsub hp)
    refine (hvel.div hrho hn).congr ?_
    intro p hp
    have hh := (hrho.differentiableOn (by simp) p hp).differentiableAt (hop.mem_nhds hp)
    have h := hh.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have he : fderiv ℝ ρ p (1, 0) = R p * ρ p :=
      h.unique (reversed_chart_density_derivative S hS c p.1 (hsub hp).1 β (hsub hp).2)
    exact (eq_div_iff (hn p hp)).mpr he.symm
  exact ⟨U, H₀, W, hu, hd, hsr, hw, native_reaction_regularity _ _ hrev 0 (c - a) hr β O
    ho hco hs l u hl hlu hu' V hV hVO (fun p => -R p) hR.neg U H₀ W hd hsr hw⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_smooth_lift))

end DifferentialGeometry.PDE.RicciFlow
end
