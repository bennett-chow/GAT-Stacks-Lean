/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityJointSmoothness

/-! # Separate metric and transport times along a smooth characteristic family -/
noncomputable section
open Bundle Set Filter DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- In the interior of a smooth metric slab, evaluation on two transported tangent
vectors is jointly smooth in the metric time and the transport time. -/
theorem characteristic_metric_pairing_joint_contMDiffAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    (ht : t ∈ Ioo a b) (Φ : ℝ → M → M) (x : M) (v w : TangentSpace I x)
    (flow : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ =>
      (g p.1).inner (Φ p.2 x) (mfderiv I I (Φ p.2) x v) (mfderiv I I (Φ p.2) x w)) (t, t) := by
  have loc : ContMDiffAt 𝓘(ℝ) I ∞ (fun s => Φ s x) t :=
    flow.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have tangent (u : TangentSpace I x) : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun r => (⟨Φ r x,mfderiv I I (Φ r) x u⟩ : TangentBundle I M)) t := by
    have ch := flow.mfderiv Φ (fun _ => x) (m := ∞) contMDiffAt_const (by simp)
    exact ContMDiffAt.clm_apply_of_inCoordinates (IB₁ := I) (IB₂ := I) (IM := 𝓘(ℝ))
      (b₁ := fun _ : ℝ => x)
      (b₂ := fun r => Φ r x) (ϕ := fun r => mfderiv I I (Φ r) x) (v := fun _ => u)
      ch contMDiffAt_const loc
  have incl : Icc a b ×ˢ (univ : Set M) ∈ 𝓝 (t,Φ t x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have move : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × ℝ => (p.1,Φ p.2 x)) (t, t) :=
    contMDiffAt_fst.prodMk (loc.comp (t, t) contMDiffAt_snd)
  have metric := (hg.contMDiffOn.contMDiffAt incl).comp (t, t) move
  have pairing : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (Φ p.2 x)
        ((g p.1).inner (Φ p.2 x) (mfderiv I I (Φ p.2) x v)
          (mfderiv I I (Φ p.2) x w))) (t, t) :=
    metric.clm_bundle_apply₂ ((tangent v).comp (t, t) contMDiffAt_snd)
      ((tangent w).comp (t, t) contMDiffAt_snd)
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',Bundle.Trivial.trivialization_apply]
    using (contMDiffAt_totalSpace.mp pairing).2

end RicciFlow.VolumeDichotomy
