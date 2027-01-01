/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatPotential
import RicciFlow.Geometry.Operator.Hessian.Affine

/-! # The tensor of the actual age-weighted tangent potential

The same potential H used in the caloric consumer satisfies the geometric
tensor identity needed for heat commutation. The time-affine constant does
not change its spatial Hessian. No spatial completeness is assumed.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
private theorem hessian_affine_left
    {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    [I₀.Boundaryless] [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [T2Space M₀] (g : SmoothRiemannianMetric I₀ M₀) (f : M₀ → ℝ)
    (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (a c : ℝ) (x : M₀) :
    hessTensorAt g (fun y => c+a*f y) x = a • hessTensorAt g f x := by
  have heq : (fun y => c+a*f y) = (fun y => a*f y+c) := by
    funext y
    ring
  exact (congrArg (fun F : M₀ → ℝ => hessTensorAt g F x) heq).trans
    ((hessTensorAt_add_const g (contMDiff_const.mul hf) c x).trans
      (hessTensorAt_const_mul g a f x))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual potential H has Hess H+tau Ric=g/2. The statement allows
any time-affine calibration; the source Nash limit is used separately to
make precisely this H caloric. -/
theorem tangent_regular_chart_age_potential_tensor {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) (W : ℝ) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
    let H (r : ℝ) (y : V) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(0-r)*f r y
    (0-t) • metricRicciAt g x + hessTensorAt g (H t) x = (1/2 : ℝ) • metricTensor0S g x := by
  intro A hI v g f H
  obtain ⟨hf,_⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (f t) at hf
  have hh : hessTensorAt g (H t) x = (0-t) • hessTensorAt g (f t) x :=
    hessian_affine_left g (f t) hf (0-t) (((Module.finrank ℝ E : ℝ)/2+W)*t) x
  have sol := P.tangent_regular_chart_shrinker_equation hε hgood hb htimes σ hσ K V ht x
  change metricRicciAt g x+hessTensorAt g (f t) x =
    (1/(2*(0-t))) • metricTensor0S g x at sol
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have coef : (0-t)*(1/(2*(0-t))) = (1/2 : ℝ) := by field_simp [(sub_pos.mpr neg).ne']
  calc
    _ = (0-t) • metricRicciAt g x+(0-t) • hessTensorAt g (f t) x :=
      congrArg (fun A => (0-t) • metricRicciAt g x+A) hh
    _ = (0-t) • (metricRicciAt g x+hessTensorAt g (f t) x) :=
      (smul_add (0-t) (metricRicciAt g x) (hessTensorAt g (f t) x)).symm
    _ = (0-t) • ((1/(2*(0-t))) • metricTensor0S g x) := congrArg (fun A => (0-t) • A) sol
    _ = ((0-t)*(1/(2*(0-t)))) • metricTensor0S g x :=
      smul_smul (0-t) (1/(2*(0-t))) (metricTensor0S g x)
    _ = (1/2 : ℝ) • metricTensor0S g x := congrArg (fun c : ℝ => c • metricTensor0S g x) coef

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
