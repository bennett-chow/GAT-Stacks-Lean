/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineCommonEnergies
import RicciFlow.VolumeDichotomy.ClosedStrongLineDefectContinuity
import RicciFlow.VolumeDichotomy.ClosedStrongLineLimitIdentities
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBandDefect

/-! # Splitting identities on a chart of the prescribed closed sequence

The source coordinate is selected before the chart, its subsequence, time
window or limit field. The Gram and Hessian defects use the same original
kernels, densities, spatial maps and extraction on the comparison chart.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow Function RicciFlow.Bamler.Entropy
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
attribute [local instance] borelOf
variable {j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin j)) M]
  [IsManifold (𝓡 j) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- On every positive-density chart where the two spatial defects converge,
a smooth heat limit of the selected original coordinates has unit gradient,
zero Hessian and zero time derivative at every interior chart point. -/
theorem closedStrongLine_exists_coordinates_rigid_on_prescribed_charts
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    (L : ℝ) (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStronglySplit (g n) (K n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
        (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ J : Set ℝ, IsOpen J →
      J ⊆ Icc (splittingStart h ε 1) (splittingEnd h ε 1) → ∀ B : Set M, IsOpen B →
      ∀ (σ : ℕ → ℕ) (_ : StrictMono σ) (e : ℝ → ℕ → M → N)
        (hd : ∀ t ∈ J, ∀ i, IsLocalDiffeomorph (𝓡 j) 𝓘(ℝ, E) ∞ (e t i)),
        (∀ t ∈ J, ∀ i, Injective (e t i)) →
      ∀ g₀ : ℝ → SmoothRiemannianMetric (𝓡 j) M,
        (∀ t (ht : t ∈ J), MetricCInfConvergenceOnCompacts
          (fun i => localPullMetric (S.metric (σ i) t) (e t i) (hd t ht i)) (g₀ t) (g₀ t)) →
      ∀ w : ℝ → M → ℝ, (∀ t ∈ J, ContinuousOn (w t) B) → (∀ t ∈ J, ∀ x ∈ B, 0 < w t x) →
        (∀ t ∈ J, ∀ x ∈ B, Tendsto (fun i => S.sliceKernelDensity t (σ i) (e t i x))
          atTop (𝓝 (w t x))) →
      ∀ (I : RealTimeInterval) (u : ℝ → M → ℝ), J ⊆ I.regular → IsHeatOn I (leviCivitaFamily g₀) u →
        let G (t : ℝ) (x : M) := |normGradSqFun (g₀ t) (u t) x - 1|
        let H (t : ℝ) (x : M) := normSq0S (g₀ t) x 2 (hessTensorAt (g₀ t) (u t) x)
        ContinuousOn (uncurry G) (J ×ˢ B) → ContinuousOn (uncurry H) (J ×ˢ B) →
        (∀ t ∈ J, ∀ x ∈ B, Tendsto (fun i =>
          let n := X.seq (σ i)
          |normGradSqFun (g n t) (y n 0 t) (e t i x) - 1|) atTop (𝓝 (G t x))) →
        (∀ t ∈ J, ∀ x ∈ B, Tendsto (fun i =>
          let n := X.seq (σ i)
          normSq0S (g n t) (e t i x) 2 (hessTensorAt (g n t) (y n 0 t) (e t i x)))
            atTop (𝓝 (H t x))) →
        ∀ t ∈ J, ∀ x ∈ B, normGradSqFun (g₀ t) (u t) x = 1 ∧
          hessTensorAt (g₀ t) (u t) x = 0 ∧ HasDerivAt (fun q => u q x) 0 t := by
  intro K hN S hs
  obtain ⟨y, hy, henergy⟩ := closedStrongLine_exists_common_coordinates_vanishing_energies
    hh g hg p hδ hlim hs
  refine ⟨y, hy, ?_⟩
  intro ε hε J hJ hband B hB σ hσ e hd hi g₀ hg₀ w hw hpos hwc I u hI hu G H hG hH hGc hHc
  let κ := X.seq ∘ σ
  have hk : Tendsto κ atTop atTop := (X.seq_strict.comp hσ).tendsto_atTop
  let Gs (i : ℕ) (t : ℝ) (x : N) := |normGradSqFun (g (κ i) t) (y (κ i) 0 t) x - 1|
  let Hs (i : ℕ) (t : ℝ) (x : N) := normSq0S (g (κ i) t) x 2
    (hessTensorAt (g (κ i) t) (y (κ i) 0 t) x)
  have hcont := hk.eventually
    (closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε hy)
  have he := henergy ε hε
  have hzG := he.1.comp hk
  simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul, ite_true] at hzG
  have hb := (splitting_time_order (T := h) hε.1 hε.2 zero_lt_one).2
  have zeroG := S.original_chart_defect_eq_zero_on_band hb hJ hband hB σ hσ e hd hi g₀ hg₀
    Gs (fun _ _ _ => abs_nonneg _) (hcont.mono fun _ h => h.1) G w hG hGc hwc hw hpos hzG
  have zeroH := S.original_chart_defect_eq_zero_on_band hb hJ hband hB σ hσ e hd hi g₀ hg₀
    Hs (fun i t x => normSq0S_nonneg (g (κ i) t) x 2 _) (hcont.mono fun _ h => h.2)
    H w hH hHc hwc hw hpos (he.2.comp hk)
  intro t ht x hx
  apply strongLine_chart_identities_of_zero_defect I g₀ u hu (t, x) (hI ht)
  change G t x + H t x = 0
  rw [zeroG t ht x hx, zeroH t ht x hx, add_zero]

end RicciFlow.VolumeDichotomy
