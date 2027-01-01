/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatChartField
import OriginalMetricHeatGradientSources

/-! # The original sequence eventually solves heat on each compactly contained chart -/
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

/-- One continuous reference limit, with chart equations for the same approximants. -/
def nativeHeatSequenceChartsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ᶠ n in atTop,
          let w := fun p : P => U n p.1 (κ p.2)
          ContDiffOn ℝ ∞ w (Ioo s c ×ˢ O) ∧
          ∀ p ∈ Ioo s c ×ˢ O, nativeChartHeatResidual ρ A w p = 0

omit [SigmaCompactSpace M] in
private lemma field_on_open {D : RealTimeInterval} {S : SolutionOn (I := II) (M := M) D}
    {V : TopologicalSpace.Opens M} [SigmaCompactSpace V] {s c : ℝ} {U : ℝ → M → ℝ}
    (hw : nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U r y))
    (t : ℝ) (ht : t ∈ Ioo s c) :
    ContMDiffOn II 𝓘(ℝ) ∞ (U t) (V : Set M) ∧
      ∀ x : V, HasDerivAt (fun r => U r x)
        (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (U t) x) t := by
  obtain ⟨u, hu, he⟩ := hw.2.1
  have heq : (fun x : V => U t x) = ⇑(u t) := funext (he t ht)
  have hc (x : V) : ContMDiffAt II 𝓘(ℝ) ∞ (U t) (x : M) := by
    apply (contMDiffAt_subtype_iff (U := V) (x := x)).mp
    rw [heq]
    exact (u t).contMDiff x
  refine ⟨fun x hx => (hc ⟨x, hx⟩).contMDiffWithinAt, ?_⟩
  intro x
  have hl := laplacian_restrictOpen_of_contMDiffAt (S.family.metric t) V
    (x := x) ((hc x).of_le (by simp))
  rw [heq] at hl
  rw [← hl, laplacian_levi_eq _ (u t).contMDiff x]
  apply (hu.2 t ht x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact he r hr x

omit [SigmaCompactSpace M] in
private lemma field_pullback {D : RealTimeInterval} {S : SolutionOn (I := II) (M := M) D}
    {V : TopologicalSpace.Opens M} [SigmaCompactSpace V] {s c : ℝ} {U : ℝ → M → ℝ}
    (hw : nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U r y))
    {κ : Y → M} {O : Set Y} (hO : IsOpen O)
    (hκ : ContMDiffOn 𝓘(ℝ, Y) II ∞ κ O) (hm : MapsTo κ O (V : Set M)) :
    ContDiffOn ℝ ∞ (fun p : P => U p.1 (κ p.2)) (Ioo s c ×ˢ O) := by
  classical
  obtain ⟨u, hu, he⟩ := hw.2.1
  intro p hp
  let i : Y → V := fun y => if h : κ y ∈ V then ⟨κ y, h⟩ else ⟨κ p.2, hm hp.2⟩
  have hie (y : Y) (hy : y ∈ O) : (i y : M) = κ y := by
    simp only [i, dite_eq_left (show κ y ∈ V from hm hy)]
  have hi : ContMDiffAt 𝓘(ℝ, Y) II ∞ i p.2 := by
    apply (ContMDiffAt.subtypeVal_comp_iff V i p.2).mp
    apply (hκ.contMDiffAt (hO.mem_nhds hp.2)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hp.2] with y hy
    exact hie y hy
  have hf : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun q : P => q.1) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have h₂ : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Y) ∞ (fun q : P => q.2) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hh := hu.1.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (p.1, i p.2) ∈ Ioo s c ×ˢ (univ : Set V) from ⟨hp.1, mem_univ _⟩))
  have h := contMDiffAt_iff_contDiffAt.mp (hh.comp p ((hf p).prodMk (hi.comp p (h₂ p))))
  apply h.contDiffWithinAt.congr
  · intro q hq
    change U q.1 (κ q.2) = u q.1 (i q.2)
    exact (congrArg (U q.1) (hie _ hq.2).symm).trans (he q.1 hq.1 _)
  · change U p.1 (κ p.2) = u p.1 (i p.2)
    exact (congrArg (U p.1) (hie _ hp.2).symm).trans (he p.1 hp.1 _)

/-- The inverse of the closed chart patch fits in a single relatively compact open. -/
theorem native_heat_sequence_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatSequenceChartsContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, hm, hl, hr⟩ :=
    native_heat_reference_limit S hS α s c T B f hα h hc hg hf hB hb
  refine ⟨v, U, hv, h0, hvB, hm, hl, ?_⟩
  intro β O ho hco hs κ ρ A
  have hκ : ContMDiffOn 𝓘(ℝ, Y) II ∞ κ (closure O) :=
    (contMDiffOn_chart_symm (I := II) β).mono hs
  have hi := hco.image_of_continuousOn hκ.continuousOn
  let : LocallyCompactSpace E := (𝓘(ℝ, E)).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨W, hw, hW, _, hcW⟩ :=
    exists_open_between_and_isCompact_closure hi isOpen_univ (subset_univ _)
  let V : TopologicalSpace.Opens M := ⟨W, hw⟩
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
  have hx : MapsTo κ O (V : Set M) := fun y hy => hW ⟨y, subset_closure hy, rfl⟩
  have ht : Ioo s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans ht.1, ht.2.trans hc⟩
  filter_upwards [hr V hcW] with n hn
  have hd := field_pullback (U := U n) hn.2 ho (hκ.mono subset_closure) hx
  refine ⟨hd, ?_⟩
  rintro ⟨t, y⟩ ⟨htt, hy⟩
  exact (native_heat_chart_field S hS _ β O V isOpen_Ioo ht ho
    (subset_closure.trans hs) hw hx (U n)
    (fun r hrt => (field_on_open (U := U n) hn.2 r hrt).1) hd t htt y hy).mpr
      ((field_on_open (U := U n) hn.2 t htt).2 ⟨κ y, hx hy⟩)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_sequence_charts))

end DifferentialGeometry.PDE.RicciFlow
end
