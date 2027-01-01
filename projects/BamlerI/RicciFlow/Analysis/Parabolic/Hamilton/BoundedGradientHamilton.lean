/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.RegularizedBarrierEvolution
import RicciFlow.Analysis.Parabolic.Hamilton.Limits
import RicciFlow.Geometry.Flow.RicciFlow.TimeChangedPotentialInterval

/-! # Complete Hamilton comparison after preliminary gradient control -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic

/-- Amplitude-independent coefficient for Hamilton comparison with potential. -/
def hamiltonPotentialConstant (K G Q T : ℝ) : ℝ :=
  Real.exp ((2 * K + 1 + 2 * Q ^ 2) * T) * (1 + (Q + 2 * G * T) * T)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The regularized Hamilton estimate once a preliminary gradient bound is
available. The final coefficient is independent of that bound and of epsilon.
The subsequent shorter-slab argument supplies the preliminary bound internally. -/
theorem regularized_hamilton_estimate_of_bounded_gradient
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (τ : ℝ → ℝ) (hτc : Continuous τ) {a b T Rc K Q G A B ε : ℝ}
    (hab : a ≤ b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E)
    (hRc : 0 ≤ Rc) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hε : 0 < ε)
    (hcarrier : MapsTo τ (Icc a b) D.carrier) (hregular : MapsTo τ (Ioo a b) D.regular)
    (hτ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo a b, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric (τ t)) x v v| ≤ Rc * (S.base.metric (τ t)).inner x v v)
    (hg : LocallySmoothOn (fun t => S.base.metric (τ t)) (Icc a b))
    (u q : ℝ → M → ℝ) (Z : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hq : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hgradient : ∀ t ∈ Icc a b, ∀ x,
      (S.base.metric (τ t)).inner x (gradientFun (S.base.metric (τ t)) (u t) x)
        (gradientFun (S.base.metric (τ t)) (u t) x) ≤ B)
    (hmetric : ∀ t ∈ Ioo a b, ∀ x, ∀ V W : TangentSpace I x,
      HasDerivAt (fun r => (S.base.metric (τ r)).inner x V W) (-2 * Z t x (vec2 V W)) t)
    (hcurv : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      Z t x (vec2 v v) - metricRicciAt (S.base.metric (τ t)) x (vec2 v v) ≤
        K * (S.base.metric (τ t)).inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x -
        q t x * u t x) t)
    (hqabs : ∀ t ∈ Ioo a b, ∀ x, |q t x| ≤ Q)
    (hqgrad : ∀ t ∈ Ioo a b, ∀ x,
      (S.base.metric (τ t)).inner x (gradientFun (S.base.metric (τ t)) (q t) x)
        (gradientFun (S.base.metric (τ t)) (q t) x) ≤ G) :
    ∀ t ∈ Icc a b, ∀ x,
      (t - a) * regularizedInformation (fun r => S.base.metric (τ r)) u ε t x ≤
        hamiltonPotentialConstant K G Q T *
          (hamiltonEntropy (A + ε) (u t x + ε) + (u t x + ε)) := by
  let g := fun t => S.base.metric (τ t)
  let F := regularizedHamiltonBarrier g u ε A K G Q T a
  have hFc := regularizedHamiltonBarrier_contMDiffOn g hg hu hε hpos A K G Q T a
  have hJ : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  have hUi := hu.mono (Set.prod_mono hJ Set.Subset.rfl)
  have helapsed (t : ℝ) (ht : t ∈ Icc a b) : t - a ∈ Icc 0 T := by
    constructor <;> linarith only [ht.1, ht.2, hT]
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Icc a b ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hFt : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => F r x) t := by
    intro t ht x
    have hh := ((hFc.mono (Set.prod_mono hJ Set.Subset.rfl)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)
  have hFeq : ∀ t ∈ Ioo a b, ∀ x, 0 < F t x →
      deriv (fun r => F r x) t ≤ laplacian (LeviCivita (g t)) (g t) (F t) x -
        regularizedPotential (q t) (u t) ε x * F t x := by
    intro t ht x _
    have hh := regularized_hamilton_barrier_evolution_le (A := A) isOpen_Ioo ht hε hK hG hQ
      (helapsed t (hJ ht)) g (hg.mono hJ) u hUi (fun r hr => hpos r (hJ hr))
      (q t) (hq t ht) (hheat t ht) x (Z t x) (hmetric t ht x) (hcurv t ht x)
      (hqabs t ht x) (hqgrad t ht x)
    change deriv (fun r => F r x) t - laplacian (LeviCivita (g t)) (g t) (F t) x +
      regularizedPotential (q t) (u t) ε x * F t x ≤ 0 at hh
    linarith only [hh]
  have hFb : ∃ BF : ℝ, ∀ t ∈ Icc a b, ∀ x, F t x ≤ BF :=
    ⟨T * (B / ε), fun t ht x => regularizedHamiltonBarrier_bounded g u hε hK hG hQ
      (helapsed t ht) x ((hslice u hu t ht).mdifferentiable (by simp) x)
      (hpos t ht x) (hA t ht x) (hgradient t ht x)⟩
  have hFi : ∀ x, F a x ≤ 0 := fun x => regularizedHamiltonBarrier_initial g u hε K G Q T a x
    (hpos a ⟨le_rfl, hab⟩ x) (hA a ⟨le_rfl, hab⟩ x)
  have hFnonpos := bounded_potential_subsolution_nonpos_time_change_interval S hS τ hτc
    hab hn hRc hQ hcarrier hregular hτ hspeed hcomplete hRic F hFc.continuousOn hFt
    (fun t ht => (hslice F hFc t (hJ ht)).of_le (by simp))
    (fun t => regularizedPotential (q t) (u t) ε)
    (fun t ht x => (abs_le.mp (regularizedPotential_abs_le (q t) (u t) hε x
      (hpos t (hJ ht) x) (hqabs t ht x))).1) hFeq hFb hFi
  intro t ht x
  have hh := hFnonpos t ht x
  change hamiltonTimeWeight (2 * K + 1 + 2 * Q ^ 2) (t - a) *
    regularizedInformation g u ε t x - hamiltonEntropy (A + ε) (u t x + ε) -
      (1 + (Q + 2 * G * T) * (t - a)) * (u t x + ε) ≤ 0 at hh
  exact hamilton_estimate_of_weighted_bound (by positivity : 0 ≤ 2 * K + 1 + 2 * Q ^ 2)
    (mul_nonneg (by norm_num) hG) hQ (helapsed t ht).1 (helapsed t ht).2
    (hamiltonEntropy_nonneg (add_pos_of_nonneg_of_pos (hpos t ht x) hε)
      (add_le_add (hA t ht x) le_rfl))
    (add_nonneg (hpos t ht x) hε.le) (by linarith only [hh])

/-- Removing epsilon leaves the same Hamilton constant at every positive value.
The preliminary gradient bound does not occur in that constant. -/
theorem hamilton_estimate_of_bounded_gradient
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (τ : ℝ → ℝ) (hτc : Continuous τ) {a b T Rc K Q G A B : ℝ}
    (hab : a ≤ b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E)
    (hRc : 0 ≤ Rc) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (hcarrier : MapsTo τ (Icc a b) D.carrier) (hregular : MapsTo τ (Ioo a b) D.regular)
    (hτ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo a b, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric (τ t)) x v v| ≤ Rc * (S.base.metric (τ t)).inner x v v)
    (hg : LocallySmoothOn (fun t => S.base.metric (τ t)) (Icc a b))
    (u q : ℝ → M → ℝ) (Z : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hq : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hgradient : ∀ t ∈ Icc a b, ∀ x,
      (S.base.metric (τ t)).inner x (gradientFun (S.base.metric (τ t)) (u t) x)
        (gradientFun (S.base.metric (τ t)) (u t) x) ≤ B)
    (hmetric : ∀ t ∈ Ioo a b, ∀ x, ∀ V W : TangentSpace I x,
      HasDerivAt (fun r => (S.base.metric (τ r)).inner x V W) (-2 * Z t x (vec2 V W)) t)
    (hcurv : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      Z t x (vec2 v v) - metricRicciAt (S.base.metric (τ t)) x (vec2 v v) ≤
        K * (S.base.metric (τ t)).inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x -
        q t x * u t x) t)
    (hqabs : ∀ t ∈ Ioo a b, ∀ x, |q t x| ≤ Q)
    (hqgrad : ∀ t ∈ Ioo a b, ∀ x,
      (S.base.metric (τ t)).inner x (gradientFun (S.base.metric (τ t)) (q t) x)
        (gradientFun (S.base.metric (τ t)) (q t) x) ≤ G) :
    ∀ t ∈ Icc a b, ∀ x, 0 < u t x →
      (t - a) * ((S.base.metric (τ t)).inner x
        (gradientFun (S.base.metric (τ t)) (u t) x)
        (gradientFun (S.base.metric (τ t)) (u t) x) / u t x) ≤
        hamiltonPotentialConstant K G Q T *
          (hamiltonEntropy A (u t x) + u t x) := by
  intro t ht x hux
  apply hamilton_estimate_of_regularizations hux (hA t ht x)
  intro ε hε
  have hh := regularized_hamilton_estimate_of_bounded_gradient S hS τ hτc hab hT hn
    hRc hK hQ hG hε hcarrier hregular hτ hspeed hcomplete hRic hg u q Z hu hq hpos hA
    hgradient hmetric hcurv hheat hqabs hqgrad t ht x
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  unfold regularizedInformation at hh
  rw [gradientFun_add (S.base.metric (τ t)) (hus.mdifferentiable (by simp) x)
    mdifferentiableAt_const, gradientFun_const, add_zero] at hh
  exact hh

end RicciFlow.Analysis.Parabolic
