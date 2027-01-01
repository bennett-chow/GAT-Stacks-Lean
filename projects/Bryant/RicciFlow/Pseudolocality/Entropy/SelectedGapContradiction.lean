/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.SelectedInitialBounds
import RicciFlow.Pseudolocality.Contradiction.EntropySeparation

/-! # The same selected entropy sequence excludes a uniform negative kernel gap -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
open RicciFlow.Pseudolocality.Contradiction RicciFlow.Analysis.Cutoff
universe u

/-- The two proved entropy estimates exclude an eventual fixed negative gap
for the original supplied kernels along any subsequence of the prescribed
selected closed counterexamples. The gap is the actual ball integral, and the
initial test is exactly the same in both estimates. -/
theorem not_eventually_selected_closed_kernel_gap
    {n : ℕ} (hn : 1 ≤ n) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (c : ∀ i : ℕ, ClosedCounterexample.{u} (n + 1) a (deficit i) (spatialScale (n + 1) Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i).toCompleteCounterexample
      (internalCoefficient (n + 1) a) (selectionRadius (n + 1) Γ i))
    (K : ∀ i : ℕ, KernelFunction (c i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (c i).g 0 (s i).time (K i))
    (hv0 : ∀ i, ∀ t ∈ Ico 0 (s i).time, ∀ x,
      slicePerelmanV ((c i).g t) (fun y => K i (s i).point (s i).time y t)
        ((s i).time - t) x ≤ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (r : ℕ → ℝ)
    (hr : ∀ j, r j ∈ Ioo 0 (s (φ j)).time)
    (hwindow : ∀ j, r j ∈ Icc ((s (φ j)).time -
      internalCoefficient (n + 1) a / (2 * (s (φ j)).Q)) (s (φ j)).time)
    {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ᶠ j in atTop,
      (∫ x in riemannianBallOf ((c (φ j)).g (r j)) (s (φ j)).point
          (Real.sqrt ((s (φ j)).time - r j)),
        slicePerelmanV ((c (φ j)).g (r j))
          (fun y => K (φ j) (s (φ j)).point (s (φ j)).time y (r j))
          ((s (φ j)).time - r j) x
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
              (M := (c (φ j)).M) ((c (φ j)).g (r j))) ≤ -β := by
  intro hgap
  let b : ℕ → ℝ := fun i => 10 * selectionRadius (n + 1) Γ i * spatialScale (n + 1) Γ i
  let ψ : ∀ i, (c i).M → ℝ := fun i x =>
    Real.sqrt (K i (s i).point (s i).time x 0) * Real.sqrt
      (quinticProfile ((riemannianEDistOf ((c i).g 0) (c i).basepoint x).toReal / b i))
  let W : ℕ → ℝ := fun j => localW ((c (φ j)).g 0) (ψ (φ j)) (s (φ j)).time
  let z : ℕ → ℝ := fun j => (40 / (b (φ j)) ^ 2) * (s (φ j)).time
  have hn2 : 2 ≤ n + 1 := by omega
  have ht := (selected_countersequence_limits hn2 hΓ s).1.comp hφ.tendsto_atTop
  have hd := (schedule_limits hn2 hΓ).1.comp hφ.tendsto_atTop
  have hz : Tendsto z atTop (𝓝 0) := by
    have hh := ht.const_mul ((40 : ℝ) / (1 / (10 * ((n + 1 : ℕ) : ℝ))) ^ 2)
    simpa only [Function.comp_def, mul_zero, z, b, (schedule_cutoff_width hn2 hΓ _).1] using hh
  have hboth : ∀ᶠ j in atTop,
      Real.log (1 - deficit (φ j)) - (s (φ j)).time ≤ W j ∧
        W j ≤ 1 + z j - (1 + β) * Real.exp (-z j) := by
    filter_upwards [hgap] with j hj
    have hh := selected_closed_initial_entropy_two_bounds hn ha hΓ hD (φ j)
      (c (φ j)) (s (φ j)) (hr j) (hwindow j) (K (φ j)) (hK (φ j)) (hv0 (φ j)) hj hβ.le
    exact hh.2.2.2.2.2
  exact not_eventually_initial_entropy_bounds hβ hd ht hz
    ⟨hboth.mono fun _ hi => hi.1, hboth.mono fun _ hi => hi.2⟩

end RicciFlow.Pseudolocality.Entropy
