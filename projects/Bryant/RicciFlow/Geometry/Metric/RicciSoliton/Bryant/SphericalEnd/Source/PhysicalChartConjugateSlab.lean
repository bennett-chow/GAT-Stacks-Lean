/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalTransitionDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalProbabilityRegularity
import RicciFlow.Analysis.Integration.Measure.KernelMixtureDensity
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate

/-! # A genuine conjugate heat flow has a smooth density below each later time -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal ProbabilityTheory
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (H : SmoothCylindricalModel g f) {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include he in
/-- On a bounded window below a later actual time, every conjugate probability
flow has the canonical smooth conjugate density at all of its actual slices. -/
theorem exists_canonical_conjugate_density_on_window {J : Set ℝ} (hJ : J ⊆ Iio 0)
    (μ : (F.restrict hJ).ConjugateHeatFlow) {a T : ℝ} (ha : a < T) (hT : T ∈ J) :
    ∃ v : ℝ → M → ℝ, (∀ s ∈ Ioo a T, ∀ y, 0 ≤ v s y) ∧
      (∀ c d, a < c → c ≤ d → d < T → IsConjugateHeatOn G c d v) ∧
      ∀ s (hs : s ∈ J), s ∈ Ioo a T →
        Measure.comap (fun y : M => e ⟨s, hJ hs⟩ (Φ s y)) (μ.probability ⟨s, hs⟩).toMeasure =
          (riemannianVolumeMeasure I₄ M (G s)).withDensity (fun y => ENNReal.ofReal (v s y)) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Euc 4) M
  let ψ (t : Iio (0 : ℝ)) : M ≃ₜ F.Slice t := (Φ t).toHomeomorph.trans (e t)
  let τ : Iio (0 : ℝ) := ⟨T,hJ hT⟩
  let μT : ProbabilityMeasure (F.Slice τ) := μ.probability ⟨T,hT⟩
  let ν := μT.toMeasure.map (ψ τ).symm
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (ψ τ).symm.measurable.aemeasurable).2
      (inferInstanceAs (IsProbabilityMeasure μT.toMeasure))
  have hTb : T < T+1 := by linarith
  obtain ⟨K,hK⟩ := H.exists_canonical_twoTime_kernel (ha.trans hTb)
  have hF := isRicciFlowOn_steady_canonical_univ g f H.complete H.steady
  obtain ⟨v,hvs,hvd,hv0,hval⟩ := hK.exists_terminal_probability_evolution hF ha hTb.le ν
  refine ⟨v,hv0,?_,?_⟩
  · intro c d hc hcd hd
    have hsub : Icc c d ⊆ Ioo a T := fun s hs => ⟨hc.trans_le hs.1,hs.2.trans_lt hd⟩
    refine ⟨hvs.mono (prod_mono_left (Ioo_subset_Icc_self.trans hsub)),
      hvs.continuousOn.mono (prod_mono_left hsub),?_,?_⟩
    · intro s hs
      exact hvs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨hsub hs,mem_univ _⟩)
    · intro s hs y
      apply (hvd s (hsub (Ioo_subset_Icc_self hs)) y).congr_deriv
      rw [hF.traceTimeDerivMetric_eq (t := s) (by simp)]
      dsimp only [sliceLaplacian]
      ring
  · intro s hs hs'
    let r : Iio (0 : ℝ) := ⟨s,hJ hs⟩
    let σ : Iio (τ : ℝ) := ⟨s,hs'.2⟩
    let κ := F.kernel r τ hs'.2.le
    let m := riemannianVolumeMeasure I₄ M (G s)
    let := riemannianVolumeMeasure_sigmaFinite (G s)
    have hrow (z : F.Slice τ) : (κ z).map (ψ r).symm = m.withDensity
        (fun y => ENNReal.ofReal (K ((ψ τ).symm z) T y s)) := by
      have hh := map_transition_eq_canonical_density g f H.complete H.steady e he
        hK τ σ hs'.1.le hTb ((ψ τ).symm z)
      have hmap : (Φ T) ((ψ τ).symm z) = (e τ).symm z := by
        exact (Φ T).apply_symm_apply _
      rw [show Φ (τ : ℝ) ((ψ τ).symm z) = _ from hmap] at hh
      change ((κ (e τ ((e τ).symm z))).map (e r).symm).map (Φ s).symm = _ at hh
      rw [(e τ).apply_symm_apply,
        Measure.map_map (Φ s).symm.continuous.measurable (e r).symm.measurable] at hh
      exact hh
    have hm : Measurable (fun p : M × M => ENNReal.ofReal (K p.1 T p.2 s)) := by
      apply Continuous.measurable
      apply ENNReal.continuous_ofReal.comp
      apply continuousOn_univ.mp
      exact hK.smooth.continuousOn.comp
        ((continuousOn_const.prodMk continuousOn_fst).prodMk
          (continuousOn_const.prodMk continuousOn_snd))
        (fun _ _ => ⟨hs'.1.le,hs'.2,hTb.le⟩)
    have hcomp := RicciFlow.Analysis.Integration.Measure.comap_kernel_comp_eq_withDensity
      (ψ r).toMeasurableEquiv (ψ τ).toMeasurableEquiv κ μT.toMeasure
      m (fun z y => ENNReal.ofReal (K z T y s)) hm hrow
    have hrep := μ.reproduction ⟨s,hs⟩ ⟨T,hT⟩ hs'.2.le
    change (μ.probability ⟨s,hs⟩).toMeasure = κ ∘ₘ μT.toMeasure at hrep
    rw [hrep]
    change (κ ∘ₘ μT.toMeasure).comap (ψ r).toMeasurableEquiv =
      m.withDensity (fun y => ENNReal.ofReal (v s y))
    apply hcomp.trans
    exact congrArg m.withDensity (funext fun y => (hval s hs' y).symm)

end BryantBlueprint.SmoothCylindricalModel
