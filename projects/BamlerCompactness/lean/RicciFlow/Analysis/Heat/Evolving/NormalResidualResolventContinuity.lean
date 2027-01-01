/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolvent
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuity of the actual geometric residual correction

The actual integral iterates are continuous on the closed endpoint slab by
transport to its compact carrier. Uniform convergence then proves joint
continuity of the original correction, including zero and reversed time gaps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- Every original geometric residual iterate is continuous jointly in both
spacetime endpoints on the full closed slab. -/
theorem NormalParametrixAtlas.continuousOn_residualIterate
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (n : ℕ) :
    ContinuousOn (Function.uncurry (leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
      (normalResidualKernel g Q d.coefficients d.domain d.radius N) n))
      ((Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let Y := Icc a z × M
  let μ := riemannianVolumeMeasure (I := I) (M := M) q₀
  let ρ := riemannianSpacetimeDensity q₀ g a z
  let ν := timeSlabMeasure μ a z ρ a z
  let ι := timeSlabEmbedding (M := M) a z
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  obtain ⟨V, _, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  let : IsFiniteMeasure ν := timeSlabMeasure_isFiniteMeasure μ a z V ρ
    (measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)) hmass a z
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hR : Continuous (fun w : Y × Y => R (ι w.1) (ι w.2)) := by
    have hc := (d.contMDiffOn_residualKernel b g hJ₀ hJ hg Q hQ
      (q := 0) (N := N) (by simpa using hN)).continuousOn
    exact hc.comp_continuous ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))
      (fun w => hKJ w.1.1.property)
  have hi := continuous_leftKernelIterate ν (fun p q => R (ι p) (ι q)) hR n
  rw [continuousOn_iff_continuous_domRestrict]
  let S : Set ((ℝ × M) × (ℝ × M)) := (Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)
  let c : S → Y × Y := fun w =>
    ((⟨w.val.1.1, w.property.1.1⟩, w.val.1.2), (⟨w.val.2.1, w.property.2.1⟩, w.val.2.2))
  have hc : Continuous c :=
    ((continuous_subtype_val.fst.fst.subtype_mk _).prodMk continuous_subtype_val.fst.snd).prodMk
      ((continuous_subtype_val.snd.fst.subtype_mk _).prodMk continuous_subtype_val.snd.snd)
  apply (hi.comp hc).congr
  intro w
  exact leftKernelIterate_timeSlabMeasure μ a z ρ a z Subset.rfl R n (c w).1 (c w).2

/-- The actual geometric correction is jointly continuous on the original closed
slab. The causal extension is included; no derivative of the series is asserted here. -/
theorem NormalParametrixAtlas.continuousOn_residualResolvent
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    ContinuousOn
      (Function.uncurry (normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z))
      ((Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)) := by
  apply (d.residualResolvent_tendstoUniformlyOn b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀).continuousOn
  apply Eventually.frequently
  filter_upwards [] with k
  apply continuousOn_finsetSum
  intro n _
  exact continuousOn_const.mul
    (d.continuousOn_residualIterate b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ n)

end HeatParametrix
