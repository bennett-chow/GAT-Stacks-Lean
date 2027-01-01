/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Kernel.PointedLimit
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackSign
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackIdentity
import RicciFlow.Pseudolocality.Compactness.PointedModelScalarConvergence
import RicciFlow.Pseudolocality.Compactness.PointedDiagonalBound
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # The positive pointed limit from original individual diagonal data -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy

open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace ClosedPointedFlowLimit

/-- The actual supplied closed kernels give the full local limit contract.
Their own kernel fields discharge density smoothness, strict positivity, the
actual adjoint equation and integrable unit mass. The Harnack sign and individual
terminal condition remain the separate source inputs. -/
theorem exists_positive_supplied_kernel_limit
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    [∀ i, CompactSpace (X.obj i).M]
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (hV : ∀ i t, t ∈ Ioo 0 T → ∀ x,
      slicePerelmanV (g i (-t)) (terminalDensity (K i) (X.obj i).basepoint 0 t) t x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (Module.finrank ℝ E) (K i) (X.obj i).basepoint 0 t
        (X.obj i).basepoint) (𝓝[>] 0) (𝓝 0))
    (C : ℝ → ℝ)
    (hR : ∀ i t, t ∈ Ioo 0 T → ∀ s ∈ Ioc 0 t,
      metricScalarAt (g i (-s)) (X.obj i).basepoint ≤ C t)
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R) :
    let u := fun i => terminalDensity (K i) (X.obj i).basepoint 0
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ) ∧
      (∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z) ∧
      TendstoLocallyUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2))
        v atTop (Ioo 0 T ×ˢ univ) ∧
      (∀ K, K ⊆ Ioo 0 T ×ˢ univ → IsCompact K → TendstoUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
        ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
          (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
          (fun z => v (c.symm z))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        HasDerivAt (fun s => v (s, x))
          (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
            metricScalarAt (L.flow (-t)) x * v (t, x)) t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z => perelmanPotential (Module.finrank ℝ E) z.1 (fun x => v (z.1, x)) z.2)
        (Ioo 0 T ×ˢ univ) ∧
      (∀ k : ℕ, ∀ p : L.domain k,
        MapCInfConvergenceOnCompacts (Ioo 0 T ×ˢ (extChartAt I p).target)
          (fun n (z : ℝ × E) => perelmanPotential (Module.finrank ℝ E) z.1
            (u (L.subseq (φ n)) z.1) (L.maps.map (φ n) ((extChartAt I p).symm z.2).val))
          (fun z => perelmanPotential (Module.finrank ℝ E) z.1
            (fun x => v (z.1, x)) ((extChartAt I p).symm z.2).val)) ∧
      (∀ k : ℕ, ∀ p : L.domain k, ∀ σ : ℝ, 0 < σ → σ < T →
        MapCInfConvergenceOnCompacts (Ioo 0 σ ×ˢ (extChartAt I p).target)
          (fun n (z : ℝ × E) => slicePerelmanV (g (L.subseq (φ n)) (-z.1))
            (u (L.subseq (φ n)) z.1) z.1
            (L.maps.map (φ n) ((extChartAt I p).symm z.2).val))
          (fun z => slicePerelmanV (L.flow (-z.1)) (fun x => v (z.1, x)) z.1
            ((extChartAt I p).symm z.2).val)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × L.space.M => slicePerelmanV (L.flow (-z.1))
          (fun x => v (z.1, x)) z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0) ∧
      (∀ τ : ℝ, τ ∈ Ioo 0 T → ∀ x : L.space.M,
        let a := L.flow (-τ)
        let f := perelmanPotential (Module.finrank ℝ E) τ (fun y => v (τ, y))
        ∃ hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f,
        let w := fun t => slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t
        HasDerivAt (fun t => w t x)
          (laplacian (LeviCivita a) a (w τ) x - metricScalarAt a x * w τ x -
            2 * τ * normSq0S a x 2
              (metricRicciAt a x + hessianSec (metricCov a) (metricCov_smooth a) f hf x -
                (1 / (2 * τ)) • metricTensor0S a x) * v (τ, x)) τ) := by
  let u := fun i => terminalDensity (K i) (X.obj i).basepoint 0
  have hu (i : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ) := by
    have hh := terminalDensity_contMDiffOn (hK i).smooth le_rfl (X.obj i).basepoint
    exact hh.mono (fun z hz => ⟨⟨hz.1.1, by simpa only [zero_sub, neg_neg] using hz.1.2.le⟩,
      mem_univ _⟩)
  have hp (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) : 0 < u i t x :=
    terminalDensity_pos (hK i) le_rfl
      ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩ (X.obj i).basepoint x
  have hm (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∫⁻ x, ENNReal.ofReal (u i t x)
        ∂riemannianVolumeMeasure I (X.obj i).M (g i (-t)) ≤ ENNReal.ofReal 1 := by
    have hh := lintegral_terminalDensity_eq_one (hK i) le_rfl
      (show t ∈ Ioc 0 (0 - -T) from
        ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩) (X.obj i).basepoint
    simpa only [u, zero_sub, ENNReal.ofReal_one] using hh.le
  have heq (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) :
      HasDerivAt (fun s => u i s x)
        (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
          metricScalarAt (g i (-t)) x * u i t x) t := by
    let S : SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := g i }
    have ht' : t ∈ Ioo 0 (0 - -T) := by simpa only [zero_sub, neg_neg] using ht
    have hr : 0 - t ∈ (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
      change -T < 0 - t ∧ 0 - t < 0
      constructor <;> linarith [ht.1, ht.2]
    have hh := RicciFlow.Geometry.Flow.terminalDensity_hasDerivAt S (hg i) (hK i)
      le_rfl ht' hr (X.obj i).basepoint x
    simpa only [S, u, zero_sub, SolutionOn.scalar, SolutionFamily.scalar] using hh
  exact L.exists_positive_original_kernel_limit hg hdim u (by norm_num) hu heq hp hm
    hV hzero C hR hcurv

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
