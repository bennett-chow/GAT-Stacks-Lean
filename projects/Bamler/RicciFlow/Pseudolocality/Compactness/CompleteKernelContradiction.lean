/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.CompleteNoncollapsingContradiction
import RicciFlow.Pseudolocality.Compactness.CompleteCollapsingContradiction
import RicciFlow.Pseudolocality.Compactness.InjectivitySmallDichotomy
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

/-- Both geometric alternatives for the actual original selected complete
sequence contradict the same initial entropy, conditional only on the stated
same-kernel analytic and rescaling inputs. No injectivity alternative is assumed. -/
theorem selected_complete_kernel_contradiction
    {m : ℕ} (hm : 1 ≤ m) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (c : ∀ i : ℕ, CompleteCounterexample.{u} (m + 1) a (deficit i) (spatialScale (m + 1) Γ i))
    (s : ∀ i : ℕ, SelectedCounterexample (c i)
      (internalCoefficient (m + 1) a) (selectionRadius (m + 1) Γ i))
    (K : ∀ i, KernelFunction (c i).M)
    (hK : ∀ i, IsConservativeAdjointKernel (c i).g 0 (s i).time (K i))
    (hscaled1 : ∀ i, IsConservativeAdjointKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
      (-(internalCoefficient (m + 1) a / 4)) 0
      (rescaledKernel (m + 1) (K i) (s i).Q (s i).time))
    (hscaled2 : ∀ i, ∀ r : ℝ, ∀ hr : 0 < r, r ≤ 1 →
      4 * r ^ 2 ≤ internalCoefficient (m + 1) a → IsConservativeAdjointKernel
      (rescaledMetricFamily
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
        (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0) (-1) 0
      (rescaledKernel (m + 1) (rescaledKernel (m + 1) (K i) (s i).Q (s i).time)
        (r ^ 2)⁻¹ 0))
    (hV : ∀ i, ∀ t ∈ Ico 0 (s i).time, ∀ x,
      slicePerelmanV ((c i).g t) (fun y => K i (s i).point (s i).time y t)
        ((s i).time - t) x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (m + 1) (K i) (s i).point (s i).time t (s i).point)
        (𝓝[>] 0) (𝓝 0)) :
    False := by
  have hn : 2 ≤ m + 1 := by omega
  have hα := (internalCoefficient_bounds hn ha).1
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := ⟨by simp⟩
  let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 (m + 1)) := ⟨fun i => (s i).rescaledPointed⟩
  have hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric :=
    fun i => (s i).rescaledPointed_complete hα
  rcases canonical_base_injectivity_small_dichotomy X hcomplete hα with hnon | hcollapse
  · obtain ⟨j, hj, ρ, hρ, hInj⟩ := hnon
    exact selected_complete_noncollapsing_contradiction hm ha hΓ hD c s ρ hρ hj hInj
      K hK hscaled1 hV hzero
  · obtain ⟨ρ, r, hρ, hr, hr1, hrzero, hsmall, hInj⟩ := hcollapse
    exact selected_complete_collapsing_contradiction hm ha hΓ hD c s ρ hρ r hr hr1 hrzero hsmall
      hInj K hK hscaled1 (fun i => hscaled2 (ρ i) (r i) (hr i) (hr1 i) (hsmall i)) hV hzero

end RicciFlow.Pseudolocality.Compactness
