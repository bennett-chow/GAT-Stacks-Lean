/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Entropy.PerelmanAbsoluteControl
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Actual Fisher form of the entropy source -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual entropy source in Fisher form, including the dimensional term. -/
def sliceEntropySource (g : SmoothRiemannianMetric I M) (u : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g u x) (gradientFun g u x) / u x + metricScalarAt g x * u x -
    (Module.finrank ℝ E : ℝ) / (2 * τ) * u x

/-- The actual source is smooth on each positive smooth density slice. -/
theorem contMDiff_sliceEntropySource (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) (τ : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (sliceEntropySource g u τ) := by
  exact (((RicciFlow.Geometry.Operator.contMDiff_gradient_pairing g hu hu).div₀ hu
    (fun x => (hp x).ne')).add ((metricScalar_smooth g).mul hu)).sub
      (contMDiff_const.mul hu)

/-- The actual Fisher entropy source is jointly smooth on any positive time set
where the metric and positive density are jointly smooth. -/
theorem contMDiffOn_sliceEntropySource
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hg : LocallySmoothOn g J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (hp : ∀ t ∈ J, ∀ x, 0 < u t x) (ht : ∀ t ∈ J, 0 < t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => sliceEntropySource (g p.1) (u p.1) p.1 p.2) (J ×ˢ univ) := by
  have hQ := RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
    g hg.contMDiffOn hu
  have hR := RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric_normed g hg.contMDiffOn
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (Module.finrank ℝ E : ℝ) / (2 * p.1)) (J ×ˢ univ) :=
    contMDiffOn_const.div₀ (contMDiffOn_const.mul contMDiffOn_fst)
      (fun p hp' => mul_ne_zero (by norm_num) (ht p.1 hp'.1).ne')
  exact ((hQ.div₀ hu (fun p hp' => (hp p.1 hp'.1 p.2).ne')).add (hR.mul hu)).sub
    (hN.mul hu)

omit [I.Boundaryless] [T2Space M] in
/-- The canonical entropy density of a positive conjugate solution satisfies
the actual inhomogeneous conjugate equation with Fisher-form source. -/
theorem perelman_entropy_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hp : ∀ t ∈ Ioo 0 (b - a), ∀ x, 0 < u t x)
    (heq : ∀ t ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - t))) (g (b - t)) (u t) x -
        metricScalarAt (g (b - t)) x * u t x) t)
    {t : ℝ} (ht : t ∈ Ioo 0 (b - a)) (x : M) :
    let e := fun s y => perelmanPotential (Module.finrank ℝ E) s (u s) y * u s y
    HasDerivAt (fun s => e s x)
      (laplacian (LeviCivita (g (b - t))) (g (b - t)) (e t) x -
        metricScalarAt (g (b - t)) x * e t x +
        sliceEntropySource (g (b - t)) (u t) t x) t := by
  let sol : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hU := isHeatPotOn_of_conjugate_equation sol ht u hu heq
  have hsrc := perelman_entropy_source sol b u hU ht ht.1 (hp t ht) x
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (f := fun y : M => (t, y))
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  have hf := contMDiffOn_perelmanPotential_of_time_parameter hu hp contDiffOn_id
    (fun _ ht => ht.1) (Module.finrank ℝ E)
  have hline := ((hf.mul hu).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
  have hd : DifferentiableAt ℝ
      (fun s => perelmanPotential (Module.finrank ℝ E) s (u s) x * u s x) t :=
    (contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)
  apply hd.hasDerivAt.congr_deriv
  dsimp only at hsrc ⊢
  change deriv _ t - laplacian (LeviCivita (g (b - t))) (g (b - t)) _ x +
    metricScalarAt (g (b - t)) x * _ = _ at hsrc
  rw [potential_grad_sq (g (b - t)) (Module.finrank ℝ E) hus (hp t ht) ht.1 x] at hsrc
  dsimp only [sliceEntropySource]
  have he : (u t x ^ 2)⁻¹ * (g (b - t)).inner x (gradientFun (g (b - t)) (u t) x)
      (gradientFun (g (b - t)) (u t) x) * u t x =
      (g (b - t)).inner x (gradientFun (g (b - t)) (u t) x)
        (gradientFun (g (b - t)) (u t) x) / u t x := by
    field_simp [(hp t ht x).ne']
  rw [he] at hsrc
  dsimp only [sol] at hsrc
  linarith only [hsrc]

end RicciFlow.Analysis.Entropy
