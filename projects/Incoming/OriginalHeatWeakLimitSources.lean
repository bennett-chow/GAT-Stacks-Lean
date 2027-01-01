/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatWeakLimit
import OriginalHeatChartLimitSources

/-! # The actual weak equations of the limiting heat path -/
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

/-- One path at all clocks and the local distributional heat equations of its pullbacks. -/
def nativeHeatWeakChartsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ v : ℝ → Lp ℝ 2 μ,
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          let τ := volume.restrict (Icc a b)
          let ν := (volume : Measure Y).restrict O
          let μ₀ := τ.prod ν
          let Ω := Ioo a b ×ˢ O
          ∃ (z : Lp ℝ 2 μ₀) (G : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀),
            (∀ᵐ t ∂τ, (fun y => z (t, y)) =ᵐ[ν] fun y => v t (κ y)) ∧
            (∀ i, HasProductWeakDerivative μ₀ Ω (G i) z (some i)) ∧
            ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
              (∫ p, z p * nativeChartHeatDual ρ A φ p ∂μ₀) = 0

open private chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

private lemma measure_cylinder {X : Type*} [MeasurableSpace X]
    (η : Measure X) [SFinite η] (a b : ℝ) (O : Set X) :
    (volume.restrict (Icc a b)).prod (η.restrict O) =
      (volume.prod η).restrict (Ioo a b ×ˢ O) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]

/-- Take a larger proper time interval and a larger chart before using the gradient estimate. -/
theorem native_heat_weak_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatWeakChartsContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, _, _, hr⟩ :=
    native_heat_chart_limit S hS α s c T B f hα h hc hg hf hB hb
  refine ⟨v, hv, h0, hvB, ?_⟩
  intro β O ho hco hs κ ρ A a b ha hab hb' τ ν μ₀ Ω
  obtain ⟨l, hsl, hla⟩ := exists_between ha
  obtain ⟨r, hbr, hrc⟩ := exists_between hb'
  obtain ⟨W, hw, hOW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure
    hco (chartTargetEuclid_isOpen (I := II) β) hs
  let Γ := Ioo l r ×ˢ W
  let σ := (volume.restrict (Icc l r)).prod ((volume : Measure Y).restrict W)
  have ht : Icc l r ⊆ D.regular :=
    fun _ hp => hg.1 ⟨(hα.trans hsl).trans_le hp.1, hp.2.trans_lt (hrc.trans hc)⟩
  have hopen : IsOpen Γ := isOpen_Ioo.prod hw
  have hΩ : IsOpen Ω := isOpen_Ioo.prod ho
  have hclose : closure Ω = Icc a b ×ˢ closure O := by
    rw [show Ω = Ioo a b ×ˢ O from rfl, closure_prod_eq, closure_Ioo hab.ne]
  have hΩc : IsCompact (closure Ω) := hclose.symm ▸ isCompact_Icc.prod hco
  have hΩs : closure Ω ⊆ Γ := by
    rw [hclose]
    exact prod_mono (fun _ hp => ⟨hla.trans_le hp.1, hp.2.trans_lt hbr⟩) hOW
  have hi : Γ ⊆ D.regular ×ˢ closure W :=
    prod_mono (Ioo_subset_Icc_self.trans ht) subset_closure
  have hρ : ContDiffOn ℝ ∞ ρ Γ := (chart_density_smooth hS.smoothMetric β hWs).mono hi
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) Γ :=
    (chart_weighted_smooth hS.smoothMetric β hWs i j).mono hi
  have hg' := native_metric_heat_gradient S hS l r ht β W hw hWc hWs Ω hΩ hΩc hΩs
  obtain ⟨z, u, hz, hu, he⟩ := hr β W hw hWc hWs l r hsl (hla.trans (hab.trans hbr)) hrc
  let w := fun k (p : P) => U k p.1 (κ p.2)
  have he' : ∀ᶠ k in atTop, (u k : P → ℝ) =ᵐ[σ] w k ∧ ContDiffOn ℝ ∞ (w k) Γ ∧
      ∀ p ∈ Γ, nativeChartHeatResidual ρ A (w k) p = 0 := by
    have hsub : Γ ⊆ Ioo s c ×ˢ W := prod_mono (Ioo_subset_Ioo hsl.le hrc.le) Subset.rfl
    filter_upwards [he] with k hk
    exact ⟨hk.1, hk.2.1.mono hsub, fun p hp => hk.2.2 p (hsub hp)⟩
  obtain ⟨y, G, hy, hd, hq, _⟩ := native_heat_weak_limit Γ hopen Ω hΩ hΩc hΩs ρ A hρ hA
    hg' σ μ₀ (measure_cylinder volume l r W) (measure_cylinder volume a b O) z u w hu he'
  refine ⟨y, G, ?_, hd, hq⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hy,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hla.le hbr.le) hz] with t hyt hzt
  exact EventuallyEq.trans hyt (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hOW) hzt)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_weak_charts))

end DifferentialGeometry.PDE.RicciFlow
end
