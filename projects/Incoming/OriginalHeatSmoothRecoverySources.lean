/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSmoothRecovery
import OriginalHeatWeakLimitSources

/-! # Smooth chart heat for the limiting physical path -/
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

/-- The reference limit is represented by smooth heat on each patch at every proper time. -/
def nativeHeatSmoothChartsContract {D : RealTimeInterval}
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
          ∃ w : P → ℝ, ContDiffOn ℝ ∞ w (Ioo a b ×ˢ O) ∧
            (∀ p ∈ Ioo a b ×ˢ O, nativeChartHeatResidual ρ A w p = 0) ∧
            ∀ t ∈ Ioo a b,
              ((fun y => v t (κ y)) =ᵐ[volume.restrict O] fun y => w (t, y)) ∧
              ∀ y ∈ O, |w (t, y)| ≤ B

open private zero_jet every_slice sharp_on_chart from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat
open private chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private measure_cylinder from OriginalHeatWeakLimitSources

private lemma recover_caloric {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {l a b r : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (ht : Icc l r ⊆ D.regular) (β : M) {W O : Set Y}
    (hw : IsOpen W) (hWc : IsCompact (closure W))
    (hWs : closure W ⊆ Chart.chartTargetEuclid (I := II) β)
    (ho : IsOpen O) (hOW : closure O ⊆ W) :
    let Γ := Ioo l r ×ˢ W
    let σ := (volume.restrict (Icc l r)).prod ((volume : Measure Y).restrict W)
    let σ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Y).restrict O)
    let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
    let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
    ∀ (z : Lp ℝ 2 σ) (G : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
      (∀ i, HasProductWeakDerivative σ Γ (G i) z (some i)) →
      (∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Γ →
        (∫ p, z p * nativeChartHeatDual ρ A φ p ∂σ) = 0) →
      ∃ w : P → ℝ, ContDiffOn ℝ ∞ w (Ioo a b ×ˢ O) ∧ (z : P → ℝ) =ᵐ[σ₀] w ∧
        ∀ p ∈ Ioo a b ×ˢ O, nativeChartHeatResidual ρ A w p = 0 := by
  intro Γ σ σ₀ ρ A z G hd hq
  have hi : Γ ⊆ D.regular ×ˢ closure W :=
    prod_mono (Ioo_subset_Icc_self.trans ht) subset_closure
  have hρ : ContDiffOn ℝ ∞ ρ Γ := (chart_density_smooth hS.smoothMetric β hWs).mono hi
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) Γ :=
    (chart_weighted_smooth hS.smoothMetric β hWs i j).mono hi
  obtain ⟨hn, hpt⟩ := native_heat_smooth_recovery Γ (isOpen_Ioo.prod hw) σ
    (measure_cylinder volume l r W) ρ A hρ hA z G hd hq
  have hj (m : ℕ) : ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 σ₀,
      HasProductWeakJet m σ₀ (Ioo a b ×ˢ O) z J := by
    obtain ⟨_, _, hest⟩ := native_metric_jet_estimate m S.family.metric D hS.smoothMetric
      l r a b hla hab hbr ht β W O hw hWc hWs ho hOW
    obtain ⟨J, _, hjet, _⟩ := hest z G (fun _ => 0) hd hn (zero_jet m σ Γ)
    exact ⟨J, hjet.1, fun w hw => hjet.2 w (Nat.lt_succ_of_lt hw)⟩
  obtain ⟨w, hw', he, _⟩ := exists_smoothRepresentative_of_productWeakJets a b O ho z hj
  have hsub : Ioo a b ×ˢ O ⊆ Γ :=
    prod_mono (Ioo_subset_Ioo hla.le hbr.le) (subset_closure.trans hOW)
  refine ⟨w, hw', he, hpt _ (isOpen_Ioo.prod ho) hsub w hw' ?_⟩
  rw [← measure_cylinder volume a b O]
  exact he

/-- A single smooth heat function represents all interior slices in each chart. -/
theorem native_heat_smooth_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatSmoothChartsContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, hv, h0, hvB, hr⟩ :=
    native_heat_weak_charts S hS α s c T B f hα h hc hg hf hB hb
  refine ⟨v, hv, h0, hvB, ?_⟩
  intro β O ho hco hs κ ρ A a b ha hab hb'
  obtain ⟨l, hsl, hla⟩ := exists_between ha
  obtain ⟨r, hbr, hrc⟩ := exists_between hb'
  obtain ⟨W, hw, hOW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure
    hco (chartTargetEuclid_isOpen (I := II) β) hs
  have ht : Icc l r ⊆ D.regular :=
    fun _ hp => hg.1 ⟨(hα.trans hsl).trans_le hp.1, hp.2.trans_lt (hrc.trans hc)⟩
  obtain ⟨z, G, hz, hd, hq⟩ := hr β W hw hWc hWs l r hsl (hla.trans (hab.trans hbr)) hrc
  obtain ⟨w, hcw, he, hp⟩ :=
    recover_caloric S hS hla hab hbr ht β hw hWc hWs ho hOW z G hd hq
  refine ⟨w, hcw, hp, ?_⟩
  let q := S.family.metric c
  let R := chartRestrictionLp q β ho.measurableSet hco hs 2
  let u := fun t => R (v (projIcc s c h.le t))
  have hu : Continuous u := R.continuous.comp (hv.domRestrict.comp continuous_projIcc)
  have hi : Icc a b ⊆ Icc s c := Icc_subset_Icc ha.le hb'.le
  have hrep (t) (ht : t ∈ Icc a b) :
      (u t : Y → ℝ) =ᵐ[volume.restrict O] fun y => v t (κ y) := by
    unfold u
    rw [projIcc_of_mem h.le (hi ht)]
    exact chartRestrictionLp_coeFn q β ho.measurableSet hco hs 2 (v t)
  have hw' : ∀ᵐ t ∂volume.restrict (Icc a b), (u t : Y → ℝ) =ᵐ[volume.restrict O]
      fun y => w (t, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ae_of_ae_prod he,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hla.le hbr.le) hz] with t ht hwz hzt
    have hz' := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hOW) hzt
    exact (hrep t ht).trans (EventuallyEq.trans (EventuallyEq.symm hz') hwz)
  intro t htt
  have htc := Ioo_subset_Icc_self htt
  have hwt := (hrep t htc).symm.trans (every_slice ho hcw.continuousOn hu hw' t htt)
  refine ⟨hwt, ?_⟩
  apply sharp_on_chart ho (v := fun y => w (t, y))
    (hcw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨htt, hy⟩))
  filter_upwards [hwt, ae_chartInverse_of_ae q β ho.measurableSet hco hs (hvB t (hi htc))]
    with y hy hby
  rw [← hy]
  exact hby

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_smooth_charts))

end DifferentialGeometry.PDE.RicciFlow
end
