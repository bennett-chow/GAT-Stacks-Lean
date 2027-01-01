/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalHeatTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatTests

/-! # The classical canonical kernel dominates the original transition measures

The compact-data evolution of the classical kernel becomes a nonnegative
solution in stationary coordinates. Minimality in the physical presentation
therefore gives domination on the original manifold. -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
  (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
  {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 hc hs
local notation "G" => canonicalMetricFamily g (-f) 0 hc hs

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include he in
/-- Comparison is on the genuine stationary row, against a test written in
the coordinates of the earlier canonical slice. -/
theorem kernelEvolutionIn_le_canonical_compactData {a b : ℝ} {K : KernelFunction M}
    (hK : VolumeControlledKernel G a b K)
    (s t : Iio (0 : ℝ)) (has : a ≤ s) (hst : s < t) (htb : (t : ℝ) < b)
    (φ : M → ℝ) (hφ : ContMDiff I₄ 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (x : M) :
    kernelEvolutionIn e s (φ ∘ (Φ s).symm) t (Φ t x) ≤
      compactDataEvolution G K s φ t x := by
  let U := compactDataEvolution G K s φ
  let V := fun r z => U r ((Φ r).symm z)
  have hsble : (s : ℝ) ≤ b := (show (s : ℝ) < t from hst).le.trans htb.le
  have hsol := (hK.compactData φ hφ hφc s has hsble).1
  have hsm := contMDiffOn_compactDataEvolution_positive (g := G) hK.smooth has hφ.continuous hφc
  have hinv := contMDiff_steady_inverse_flow g f hc hs
  have hsol' : HeatSolutionOn (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u z => laplacian (LeviCivita g) g u z +
        g.inner z (gradFun g f z) (gradientFun g u z)) s t (φ ∘ (Φ s).symm) V := by
    refine ⟨hsol.continuous.comp (continuous_fst.prodMk hinv.continuous).continuousOn
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb.le⟩,mem_univ _⟩),
      fun z => hsol.initial _,?_⟩
    intro r hr
    have hrb := hr.2.trans_lt htb
    have hloc (z : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ) ∞ (uncurry U) (r, z) :=
      hsm.contMDiffAt (prod_mem_nhds (Ioc_mem_nhds hr.1 hrb) univ_mem)
    refine ⟨fun z => (hloc ((Φ r).symm z)).comp z
      (contMDiff_const.prodMk (Φ r).symm.contMDiff).contMDiffAt,?_⟩
    intro z
    exact (hasDerivAt_stationary_of_canonical_heat g f hc hs z (hloc _) <|
      hsol.equation r ⟨hr.1,hrb⟩ ((Φ r).symm z)).hasDerivWithinAt
  have hv (r : ℝ) (hr : r ∈ Icc (s : ℝ) t) (z : M) : 0 ≤ V r z := by
    by_cases h : r = (s : ℝ)
    · subst r
      change 0 ≤ U s ((Φ s).symm z)
      rw [show U s ((Φ s).symm z) = _ from hsol.initial _]
      exact hp _
    · have hr' : (s : ℝ) < r := lt_of_le_of_ne hr.1 (Ne.symm h)
      change 0 ≤ compactDataEvolution G K s φ r ((Φ r).symm z)
      rw [compactDataEvolution,ite_eq_right h]
      exact integral_nonneg fun y => mul_nonneg
        (hK.nonneg ((r,(Φ r).symm z),(s,y)) ⟨has,hr',hr.2.trans htb.le⟩) (hp y)
  have hb := he.minimal s t hst (fun r hr => hr.2.trans_lt t.property)
    (φ ∘ (Φ s).symm) (hφ.comp (Φ s).symm.contMDiff)
    (hφc.comp_homeomorph (Φ s).symm.toHomeomorph) (fun z => hp _) V hsol' hv
    t (right_mem_Icc.mpr hst.le) (Φ t x)
  simpa only [V,(Φ t).symm_apply_apply] using hb

end BryantBlueprint.SphericalEnd
