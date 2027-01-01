/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedSmoothLimit
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity

/-!
# Smooth pointed limits of the actual conjugate kernels

Actual compact Ricci flows and the same full kernels supply smoothness, the reflected
equation, nonnegativity and unit mass for pointed parabolic compactness.
The limit retains the original convergence maps and all smooth chart jets.
Strict positivity and preservation of total mass require further arguments.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- The actual conjugate kernels at the original pointed poles have a smooth
nonnegative subsequential limit on the open backward-time interval `(0,T)`.
No scalar bound, parabolic equation, mass bound or
derivative bound is required separately from the actual geometry and kernels.
The supplied pointed flow limit remains an explicit geometric dependency. -/
theorem exists_pointed_kernel_smooth_limit
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ) ∧
      (∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z) ∧
      TendstoLocallyUniformlyOn
        (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
          (L.maps.map (φ n) z.2) (-z.1)) v atTop (Ioo 0 T ×ˢ univ) ∧
      (∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
        (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
          (L.maps.map (φ n) z.2) (-z.1)) v atTop Q) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.space.M)
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
          (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
            (L.maps.map (φ n) (c.symm z).2) (-(c.symm z).1))
          (fun z => v (c.symm z))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        HasDerivAt (fun s => v (s, x))
          (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
            metricScalarAt (L.flow (-t)) x * v (t, x)) t) := by
  let u := fun i => Pseudolocality.terminalDensity (K i) (X.obj i).basepoint 0
  have hu (i : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ) := by
    have hh := Pseudolocality.terminalDensity_contMDiffOn
      (hK i).smooth le_rfl (X.obj i).basepoint
    exact hh.mono (fun z hz =>
      ⟨⟨hz.1.1, by simpa only [zero_sub, neg_neg] using hz.1.2.le⟩, mem_univ _⟩)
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
  have hp (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) : 0 ≤ u i t x :=
    (Pseudolocality.terminalDensity_pos (hK i) le_rfl
      ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩ (X.obj i).basepoint x).le
  have hm (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∫⁻ x, ENNReal.ofReal (u i t x)
        ∂riemannianVolumeMeasure I (X.obj i).M (g i (-t)) ≤ ENNReal.ofReal 1 := by
    have hh := Pseudolocality.lintegral_terminalDensity_eq_one (hK i) le_rfl
      (show t ∈ Ioc 0 (0 - -T) from
        ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩) (X.obj i).basepoint
    simpa only [u, zero_sub, ENNReal.ofReal_one] using hh.le
  simpa only [u, Pseudolocality.terminalDensity, zero_sub] using
    L.exists_original_density_smooth_limit hg hdim u (M₀ := 1) zero_le_one hu heq hp hm

end RicciFlow.Analysis.Heat.Evolving
