/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalNormalDistanceLaplacian
import RicciFlow.Geometry.Manifold.MovingCoordinateOperator
import RicciFlow.Analysis.ODE.MovingDriftAmplitude
import RicciFlow.Analysis.Integration.ManifoldRadialIntegral

/-! # The actual moving-normal-coordinate amplitude on its common open domain -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral
open RicciFlow.Geometry.Exponential RicciFlow.Geometry.Manifold
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- One actual normal inverse and actual Jacobian on a retained open radial domain.
Every differential identity below is proved from this geometric construction. -/
structure NormalTimeDriftChart
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (A : Set (ℝ × M)) (r : ℝ) where
  base_open : IsOpen A
  radius_pos : 0 < r
  /-- The same original exponential and genuine smooth moving inverse. -/
  normal : OriginalMovingNormalChart b g f A r
  density_smooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun q : (ℝ × M) × F => originalNormalDensity b f g q.1 q.2) (A ×ˢ Metric.ball 0 r)
  density_zero : ∀ p ∈ A, originalNormalDensity b f g p 0 = 1

variable {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {A : Set (ℝ × M)} {r : ℝ}

/-- The actual explicit leading coefficient in the retained moving normal chart. -/
def NormalTimeDriftChart.amplitude (d : NormalTimeDriftChart b g f A r) (p : ℝ × M) (v : F) : ℝ :=
  RadialTransport.movingAmplitude (originalNormalDensity b f g p)
    (fun w => d.normal.moving.drift (p, w)) v

/-- The same domain and vector determine the genuine positive Jacobian. -/
theorem NormalTimeDriftChart.jacobian_pos [T2Space M]
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) : 0 < originalNormalDensity b f g p v := by
  exact d.normal.density_pos p ⟨v, by
    change (p, v) ∈ d.normal.moving.graph.source
    rw [d.normal.source_eq]
    exact ⟨hp, hv⟩⟩

/-- Joint smoothness includes time, pole and every normal-vector direction. -/
theorem NormalTimeDriftChart.amplitude_smooth [I.Boundaryless] [T2Space M]
    (d : NormalTimeDriftChart b g f A r) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × F => d.amplitude q.1 q.2) (A ×ˢ Metric.ball 0 r) := by
  have hstar : StarConvex ℝ (0 : F) (Metric.ball 0 r) :=
    (convex_ball (0 : F) r).starConvex (Metric.mem_ball_self d.radius_pos)
  have hw := RicciFlow.Analysis.Integration.contMDiffOn_radialIntegral_joint
    (IP := 𝓘(ℝ, ℝ).prod I)
    (f := fun p w => d.normal.moving.drift (p, w))
    0 Metric.isOpen_ball hstar d.base_open d.normal.drift_smooth
  have hi : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z : F × F => ⟪z.1, z.2⟫_ℝ) := by
    have hh : ContDiff ℝ ∞ (fun z : F × F => ⟪z.1, z.2⟫_ℝ) :=
      contDiff_fst.inner ℝ contDiff_snd
    have hm := hh.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hm
  have hprimitive := hi.comp_contMDiffOn (contMDiffOn_snd.prodMk hw)
  have hj : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × F => Real.log (originalNormalDensity b f g q.1 q.2))
      (A ×ˢ Metric.ball 0 r) := by
    intro q hq
    exact (Real.contDiffAt_log.mpr (d.jacobian_pos hq.1 hq.2).ne').comp_contMDiffWithinAt
      (f := fun q : (ℝ × M) × F => originalNormalDensity b f g q.1 q.2)
      (d.density_smooth q hq)
  exact Real.contDiff_exp.contMDiff.comp_contMDiffOn ((hj.add hprimitive).neg.div_const 2)

omit [FiniteDimensional ℝ F] in
/-- The actual leading amplitude is strictly positive everywhere it is defined. -/
theorem NormalTimeDriftChart.amplitude_pos (d : NormalTimeDriftChart b g f A r)
    (p : ℝ × M) (v : F) : 0 < d.amplitude p v := Real.exp_pos _

omit [FiniteDimensional ℝ F] in
/-- The actual leading amplitude is normalized on the entire diagonal. -/
theorem NormalTimeDriftChart.amplitude_zero (d : NormalTimeDriftChart b g f A r)
    {p : ℝ × M} (hp : p ∈ A) : d.amplitude p 0 = 1 :=
  RadialTransport.movingAmplitude_zero _ _ (d.density_zero p hp)

/-- The exact original formula uses the actual Jacobian and inverse-defined drift. -/
theorem NormalTimeDriftChart.amplitude_formula [T2Space M]
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) :
    d.amplitude p v = (Real.sqrt (originalNormalDensity b f g p v))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ∫ u : ℝ in 0..1, ⟪v, d.normal.moving.drift (p, u • v)⟫_ℝ) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hstar : StarConvex ℝ (0 : F) (Metric.ball 0 r) :=
    (convex_ball (0 : F) r).starConvex (Metric.mem_ball_self d.radius_pos)
  have hw : ContinuousOn (fun w => d.normal.moving.drift (p, w)) (Metric.ball 0 r) :=
    d.normal.drift_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => ⟨hp, hw⟩)
  exact RadialTransport.movingAmplitude_eq_formula hstar hw hv (d.jacobian_pos hp hv)

end RicciFlow.Geometry.Metric.Family
