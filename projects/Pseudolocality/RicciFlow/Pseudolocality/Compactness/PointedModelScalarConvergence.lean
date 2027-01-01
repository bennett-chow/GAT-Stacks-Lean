/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedPotentialConvergence
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import RicciFlow.Geometry.Manifold.SpacetimeChartInverse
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

/-! # Original pointed density and potential in the original model coordinates -/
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

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Calculus.Compactness
namespace ClosedPointedFlowLimit

/-- The same original smooth density convergence gives smooth convergence of
its actual normalized logarithmic potential on every original-domain chart.
The same further subsequence is used, and only its local finite prefix is removed. -/
theorem original_density_potential_model_chart_convergence
    (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ℝ × L.space.M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hvpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (hconv : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
      ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)))
    (k : ℕ) (p : L.domain k) :
    let U := Ioo 0 T ×ˢ (extChartAt I p).target
    let us := fun n (z : ℝ × E) => u (L.subseq (φ n)) z.1
      (L.maps.map (φ n) ((extChartAt I p).symm z.2).val)
    let vs := fun z : ℝ × E => v (z.1, ((extChartAt I p).symm z.2).val)
    MapCInfConvergenceOnCompacts U us vs ∧
      MapCInfConvergenceOnCompacts U
        (fun n z => perelmanPotential (Module.finrank ℝ E) z.1 (us n) z)
        (fun z => perelmanPotential (Module.finrank ℝ E) z.1 vs z) ∧
      (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (us n) U ∧
        ContDiffOn ℝ ∞
          (fun z => perelmanPotential (Module.finrank ℝ E) z.1 (us n) z) U) ∧
      ContDiffOn ℝ ∞ vs U ∧
      ContDiffOn ℝ ∞
        (fun z => perelmanPotential (Module.finrank ℝ E) z.1 vs z) U := by
  let c := openDomainSpacetimeChart I (L.domain k) p
  let U := Ioo 0 T ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
  have hU : IsOpen U := isOpen_Ioo.prod
    ((isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous)
  have hc := openDomainSpacetimeChart_symm_contMDiffOn (I := I) (L.domain k) p
  have hUt : U ⊆ c.target := by
    intro z hz
    change z.1 ∈ (OpenPartialHomeomorph.refl ℝ).target ∧
      z.2 ∈ (openDomainEuclideanChart I (L.domain k) p).target
    exact ⟨mem_univ _, by simpa only [openDomainEuclideanChart_target] using hz.2⟩
  have hmaps : MapsTo c.symm U (Ioo 0 T ×ˢ univ) := fun z hz => ⟨hz.1, mem_univ _⟩
  have hvchart : ContDiffOn ℝ ∞ (fun z => v (c.symm z)) U := by
    exact (hv.comp (hc.mono hUt) hmaps).contDiffOn
  have huc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n)
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val)) U := by
    filter_upwards [eventually_ge_atTop (L.tail k)] with n hn
    have hh := RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation
      (fun (t : ℝ) (x : L.domain k) => u (L.subseq (φ n)) t (L.maps.map (φ n) x.val))
      (Ioo 0 T) p (L.local_pullback_density_contMDiffOn u hu k (φ n)
        (hn.trans (hφ.id_le n)))
    exact hh
  have hucv : MapCInfConvergenceOnCompacts U
      (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n)
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val))
      (fun z => v (c.symm z)) := by
    intro K hK hKU
    exact hconv c hc K hK (fun z hz => ⟨hUt (hKU hz), hmaps (hKU hz)⟩)
  let UE := Ioo 0 T ×ˢ (extChartAt I p).target
  let Ψ : ℝ × E → ℝ × Ec (E := E) := fun z => (z.1, toEuclidean z.2)
  have hUE : IsOpen UE := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p)
  have hΨ : ContDiffOn ℝ ∞ Ψ UE :=
    (contDiff_fst.prodMk ((toEuclidean (E := E)).contDiff.comp contDiff_snd)).contDiffOn
  have hΨmap : MapsTo Ψ UE U := by
    intro z hz
    exact ⟨hz.1, by
      change (toEuclidean (E := E)).symm (toEuclidean z.2) ∈ (extChartAt I p).target
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz.2⟩
  have hEc := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth
      hUE hU _ _ Ψ hucv huc hvchart hΨ hΨmap
  let us := fun n (z : ℝ × E) => u (L.subseq (φ n)) z.1
    (L.maps.map (φ n) ((extChartAt I p).symm z.2).val)
  let vs := fun z : ℝ × E => v (z.1, ((extChartAt I p).symm z.2).val)
  have heq : MapCInfConvergenceOnCompacts UE us vs := by
    simpa only [Ψ, us, vs, c, openDomainSpacetimeChart_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hEc
  have hus : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (us n) UE := by
    filter_upwards [huc] with n hn
    simpa only [Function.comp_def, Ψ, us, ContinuousLinearEquiv.symm_apply_apply] using
      hn.comp hΨ hΨmap
  have hvs : ContDiffOn ℝ ∞ vs UE := by
    simpa only [Function.comp_def, Ψ, vs, c, openDomainSpacetimeChart_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hvchart.comp hΨ hΨmap
  have hvp : ∀ z ∈ UE, 0 < vs z := fun z hz => hvpos _ ⟨hz.1, mem_univ _⟩
  have hfp := RicciFlow.Pseudolocality.Kernel.mapCInfConvergenceOnCompacts_perelmanPotential
    hUE (Module.finrank ℝ E) Prod.fst contDiff_fst.contDiffOn
    (fun z hz => hz.1.1) us vs heq hus hvs hvp
  have hfp0 : ContDiffOn ℝ ∞
      (fun z => perelmanPotential (Module.finrank ℝ E) z.1 vs z) UE :=
    (RicciFlow.Pseudolocality.Kernel.contDiffOn_perelmanPotential_value
      (Module.finrank ℝ E)).comp (contDiff_fst.contDiffOn.prodMk hvs)
      (fun z hz => ⟨hz.1.1, hvp z hz⟩)
  refine ⟨heq, hfp, ?_, hvs, hfp0⟩
  filter_upwards [hus] with n hn
  refine ⟨hn, ?_⟩
  exact (RicciFlow.Pseudolocality.Kernel.contDiffOn_perelmanPotential_value
    (Module.finrank ℝ E)).comp (contDiff_fst.contDiffOn.prodMk hn)
    (fun z hz => ⟨hz.1.1, hpos (L.subseq (φ n)) z.1 hz.1 _⟩)

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
