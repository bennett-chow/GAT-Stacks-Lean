/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.OriginalCollapsingConservativeKernelGap
import RicciFlow.Pseudolocality.Entropy.CompleteSelectedGapContradiction
import RicciFlow.Pseudolocality.Kernel.ConservativeRescaledDensity
import RicciFlow.Pseudolocality.Compactness.SelectedKernelInputs
import RicciFlow.Pseudolocality.Kernel.ConservativeKernelGap
import RicciFlow.Pseudolocality.Compactness.SelectedNoncollapsingLimit
import RicciFlow.Pseudolocality.Compactness.SelectedCollapsingLimit
import RicciFlow.Geometry.Exponential.PointedEuclideanLimit

/-! # The two complete selected blowup branches with their actual defects -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Pseudolocality.Contradiction
open scoped Manifold ContDiff Topology ENNReal CompactlySupported
namespace RicciFlow.Pseudolocality.Compactness
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy RicciFlow.Geometry.Curvature
private local instance {n : ℕ} (P : PointedRiemannianManifold (𝓡 n)) :
    MeasurableSpace P.M := borel P.M
private local instance {n : ℕ} (P : PointedRiemannianManifold (𝓡 n)) :
    BorelSpace P.M := ⟨rfl⟩
private local instance {n : ℕ} {a δ e : ℝ} (c : CompleteCounterexample n a δ e) :
    MeasurableSpace c.M := borel c.M
private local instance {n : ℕ} {a δ e : ℝ} (c : CompleteCounterexample n a δ e) :
    BorelSpace c.M := ⟨rfl⟩

/-- The complete collapsing selected branch contradicts the paired entropy
bounds for exactly the same original kernels, conditional on explicit shared
kernel, Harnack, diagonal and both rescaling inputs. -/
theorem selected_complete_collapsing_contradiction
    {m : ℕ} (hm : 1 ≤ m) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (c : ∀ i : ℕ, CompleteCounterexample.{u} (m + 1) a (deficit i) (spatialScale (m + 1) Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i)
      (internalCoefficient (m + 1) a) (selectionRadius (m + 1) Γ i))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hrzero : Tendsto r atTop (𝓝 0))
    (hsmall : ∀ i, 4 * r i ^ 2 ≤ internalCoefficient (m + 1) a)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :=
      ⟨by simp⟩
      ∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (s (ρ i)).rescaledPointed.metric
        ((s (ρ i)).rescaledPointed_complete
          (internalCoefficient_bounds (by omega : 2 ≤ m + 1) ha).1)
        (s (ρ i)).rescaledPointed.basepoint = ENNReal.ofReal (r i))
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsConservativeAdjointKernel (c i).g 0 (s i).time (K i))
    (hscaled1 : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      (-(internalCoefficient (m + 1) a / 4)) 0
      (rescaledKernel (m + 1) (K i) (s i).Q (s i).time))
    (hscaled2 : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily
        (rescaledMetricFamily (c (ρ i)).g (s (ρ i)).Q (s (ρ i)).Q_pos (s (ρ i)).time)
        ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0) (-1) 0
      (rescaledKernel (m + 1) (rescaledKernel (m + 1) (K (ρ i)) (s (ρ i)).Q (s (ρ i)).time)
        ((r i) ^ 2)⁻¹ 0))
    (hV : ∀ i, ∀ t ∈ Ico 0 (s i).time, ∀ x,
      slicePerelmanV ((c i).g t) (fun y => K i (s i).point (s i).time y t)
        ((s i).time - t) x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (m + 1) (K i) (s i).point (s i).time t (s i).point)
        (𝓝[>] 0) (𝓝 0)) :
    False := by
  have hn : 2 ≤ m + 1 := by omega
  let α := internalCoefficient (m + 1) a
  have hα : 0 < α := (internalCoefficient_bounds hn ha).1
  obtain ⟨φ, beta, hφ, hbeta, hgap⟩ :=
    exists_collapsing_original_selected_conservative_kernel_gap hn ha hΓ c s ρ hρ r hr hr1
      hrzero hsmall hInj K hK hscaled1 hscaled2 hV hzero
  let tau : ℕ → ℝ := fun i => ((1 / 2) / ((r i) ^ 2)⁻¹) / (s (ρ i)).Q
  let t : ℕ → ℝ := fun j => (s (ρ (φ j))).time - tau (φ j)
  have hnum (i : ℕ) : (1 / 2 : ℝ) / ((r i) ^ 2)⁻¹ ≤ α / 8 := by
    rw [div_inv_eq_mul]
    have hh := hsmall i
    dsimp only [α]
    nlinarith
  have hτ (i : ℕ) : 0 < tau i := by
    dsimp only [tau]
    exact div_pos (div_pos (by norm_num) (inv_pos.mpr (sq_pos_of_pos (hr i)))) (s (ρ i)).Q_pos
  have hτT (i : ℕ) : tau i < (s (ρ i)).time := by
    apply (div_lt_iff₀ (s (ρ i)).Q_pos).mpr
    have hh := (s (ρ i)).large
    have hb := hnum i
    nlinarith
  have ht (j : ℕ) : t j ∈ Ioo 0 (s (ρ (φ j))).time :=
    ⟨sub_pos.mpr (hτT (φ j)), sub_lt_self _ (hτ (φ j))⟩
  have hw (j : ℕ) : t j ∈ Icc
      ((s (ρ (φ j))).time - α / (2 * (s (ρ (φ j))).Q)) (s (ρ (φ j))).time := by
    have hle : tau (φ j) ≤ α / (2 * (s (ρ (φ j))).Q) := by
      have hq := (s (ρ (φ j))).Q_pos
      apply (div_le_div_iff₀ hq (by positivity)).mpr
      have hh := hnum (φ j)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hq.le, mul_pos hα hq]
    exact ⟨sub_le_sub_left hle _, (ht j).2.le⟩
  apply Entropy.not_eventually_selected_complete_kernel_gap hm ha hΓ hD c s K hK hV
    (ρ ∘ φ) (hρ.comp hφ) t ht hw hbeta
  filter_upwards [hgap] with j hj
  dsimp only at hj
  convert hj using 1
  simp only [Function.comp_def, t, tau, sub_sub_cancel]
  rfl

end RicciFlow.Pseudolocality.Compactness
