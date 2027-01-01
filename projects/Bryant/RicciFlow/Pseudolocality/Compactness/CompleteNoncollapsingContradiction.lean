/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.OriginalNoncollapsingConservativeKernelGap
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

/-- The complete noncollapsing selected branch contradicts the paired entropy
bounds for the same original kernels, conditional on their explicit shared
kernel, Harnack, diagonal and rescaling inputs. -/
theorem selected_complete_noncollapsing_contradiction
    {m : ℕ} (hm : 1 ≤ m) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (c : ∀ i : ℕ, CompleteCounterexample.{u} (m + 1) a (deficit i) (spatialScale (m + 1) Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i)
      (internalCoefficient (m + 1) a) (selectionRadius (m + 1) Γ i))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    {j : ℝ} (hj : 0 < j)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :=
      ⟨by simp⟩
      ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (s (ρ i)).rescaledPointed.metric
        ((s (ρ i)).rescaledPointed_complete
          (internalCoefficient_bounds (by omega : 2 ≤ m + 1) ha).1)
        (s (ρ i)).rescaledPointed.basepoint)
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsConservativeAdjointKernel (c i).g 0 (s i).time (K i))
    (hscaled : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      (-(internalCoefficient (m + 1) a / 4)) 0
      (rescaledKernel (m + 1) (K i) (s i).Q (s i).time))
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
    exists_noncollapsing_original_selected_conservative_kernel_gap hn ha hΓ c s ρ hρ hj hInj K hK
      hscaled hV hzero
  let r : ℕ → ℝ := fun j => (s (φ j)).time - (α / 8) / (s (φ j)).Q
  have hτ (i : ℕ) : 0 < (α / 8) / (s i).Q := div_pos (by linarith) (s i).Q_pos
  have hτT (i : ℕ) : (α / 8) / (s i).Q < (s i).time := by
    apply (div_lt_iff₀ (s i).Q_pos).mpr
    have hh := (s i).large
    nlinarith
  have hr (j : ℕ) : r j ∈ Ioo 0 (s (φ j)).time :=
    ⟨sub_pos.mpr (hτT (φ j)), sub_lt_self _ (hτ (φ j))⟩
  have hw (j : ℕ) : r j ∈ Icc
      ((s (φ j)).time - α / (2 * (s (φ j)).Q)) (s (φ j)).time := by
    have hle : (α / 8) / (s (φ j)).Q ≤ α / (2 * (s (φ j)).Q) := by
      have hq := (s (φ j)).Q_pos
      apply (div_le_div_iff₀ hq (by positivity)).mpr
      nlinarith [mul_pos hα hq]
    exact ⟨sub_le_sub_left hle _, (hr j).2.le⟩
  apply Entropy.not_eventually_selected_complete_kernel_gap hm ha hΓ hD c s K hK hV
    φ hφ r hr hw hbeta
  filter_upwards [hgap] with j hj
  dsimp only at hj
  convert hj using 1
  simp only [r, α, sub_sub_cancel]
  rfl

end RicciFlow.Pseudolocality.Compactness
