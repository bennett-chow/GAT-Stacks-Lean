/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitConeFlowIsometry
import RicciFlow.Bamler.Structure.ConeLimitRadialChartIntegrand
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # The radial flow scales the cross-section metric by `e^{2s}`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step. `coneFlowTimeScaling_of_child`
proves `ConeFlowTimeScalingStatement` over one setting-free child:

* `LocalFlowMetricPairingStatement`: along a local flow `Φ` of a smooth field `W`, the
  pairing `s ↦ g(dΦₛ v, dΦₛ w)` has derivative `(L_W g)(dΦₛ v, dΦₛ w)` (the local form of
  `flow_metric_pairing_hasDerivWithinAt`, which is stated for global diffeomorphisms).

Proof of the parent. `Φₛ = F.flow · s 0` is the flow of `W = ∇q / 2` on `{q > 0}`, and
`L_W g = ∇²q = 2 (g - Σ dyₐ²)` (Cartan's formula and `HasRadialIdentities`). Since
`yₐ ∘ Φₛ = yₐ` on `{q > 0}`, `dyₐ(dΦₛ u) = dyₐ(u) = 0`, so `f(s) = g(dΦₛ u, dΦₛ u')` solves
`f' = 2 f`, and `f(0) = g(u, u')` since `Φ₀ = id` on `{q > 0}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- **Child (metric pairing along a local flow).** Let `Φ : M → ℝ → M` be jointly smooth on
`U × ℝ` (`U` open) with `∂ₛ Φ(x, s) = W(Φ(x, s))` for `x ∈ U`. Then for `x ∈ U`,
`s ↦ g(dΦₛ v, dΦₛ w)` has derivative `(L_W g)(dΦₛ v, dΦₛ w)`. (In a chart near `Φ(x, s)`,
`∂ₛ DₓΦ = Dₓ ∂ₛ Φ = DW · DₓΦ` by symmetry of mixed partials, and differentiating
`gᵢⱼ(Φ) Vⁱ Wʲ` gives `Wᵏ ∂ₖ gᵢⱼ + gₖⱼ ∂ᵢ Wᵏ + gᵢₖ ∂ⱼ Wᵏ`, the chart Lie derivative; this is the
local form of `flow_metric_pairing_hasDerivWithinAt`.) -/
def LocalFlowMetricPairingStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (𝔼 4) M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (W : Cₛ^∞⟮𝓡 4; EuclideanSpace ℝ (Fin 4), (TangentSpace (𝓡 4) : M → Type _)⟯)
    (Φ : M → ℝ → M) (U : Set M),
    IsOpen U →
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (fun p : M × ℝ => Φ p.1 p.2) (U ×ˢ univ) →
    (∀ x ∈ U, ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (Φ x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ x s)))) →
    ∀ x ∈ U, ∀ (s : ℝ) (v w : TangentSpace (𝓡 4) x),
      HasDerivAt (fun s' => g.inner (Φ x s') (mfderiv (𝓡 4) (𝓡 4) (fun x' => Φ x' s') x v)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => Φ x' s') x w))
        (lieDerivMetric g W (Φ x s) (mfderiv (𝓡 4) (𝓡 4) (fun x' => Φ x' s) x v)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => Φ x' s) x w)) s

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The gradient `∇q` as a smooth section. -/
def radialGradSection (L : SplitStaticLimit k X y t) :
    Cₛ^∞⟮𝓡 4; EuclideanSpace ℝ (Fin 4),
      (TangentSpace (𝓡 4) : L.Limit → Type _)⟯ :=
  ⟨fun p => gradFun L.metric L.radialPotential p,
    gradFun_contMDiff_total_section L.metric L.radialPotential_contMDiff⟩

/-- `L_{∇q / 2} g = ∇²q`. -/
theorem lieDerivMetric_half_radialGrad (L : SplitStaticLimit k X y t) (p : L.Limit)
    (v w : TangentSpace (𝓡 4) p) :
    lieDerivMetric L.metric ((1 / 2 : ℝ) • L.radialGradSection) p v w =
      hessFun L.metric L.radialPotential p v w := by
  rw [lieDerivMetric_smul_vectorField, cartan_formula_for_lie_deriv_metric]
  change (1 / 2 : ℝ) * (L.metric.inner p
      ((LeviCivita L.metric) (fun b => gradFun L.metric L.radialPotential b) p v) w +
    L.metric.inner p v
      ((LeviCivita L.metric) (fun b => gradFun L.metric L.radialPotential b) p w)) = _
  rw [← hessFun_eq_cov_grad L.metric L.radialPotential_contMDiff p v w, L.metric.symm p v,
    ← hessFun_eq_cov_grad L.metric L.radialPotential_contMDiff p w v,
    hessFun_symm_of_boundaryless L.metric L.radialPotential_contMDiff p w v]
  ring

/-- On a static split limit with the radial identities, `∇²q = 2 (g - Σ dyₐ²)` pointwise. -/
theorem hessFun_radialPotential (L : SplitStaticLimit k X y t) (hR : L.HasRadialIdentities)
    (p : L.Limit) (v w : TangentSpace (𝓡 4) p) :
    hessFun L.metric L.radialPotential p v w =
      2 * (L.metric.inner p v w - ∑ a : Fin k,
        L.dCoord a p v * L.dCoord a p w) := by
  have h := RadialChartIntegrand.radialTensor_apply L.metric L.radialPotential L.coordinate p
    v w
  rw [(hR p).2.1, sub_self] at h
  change (0 : ℝ) = _ at h
  have e : ∀ (a : Fin k) (z : TangentSpace (𝓡 4) p),
      mvfderiv (𝓡 4) (L.coordinate a) p z = L.dCoord a p z := fun _ _ => rfl
  simp only [e] at h
  linarith

end SplitStaticLimit

/-- **Child A (time scaling), closed over the local flow pairing child.** Along
`s ↦ Φ(x, s, 0)`, `f(s) = g(dΦₛ u, dΦₛ u')` has `f' = (L_{∇q/2} g)(dΦₛ u, dΦₛ u') =
2 (g - Σ dyₐ²)(dΦₛ u, dΦₛ u') = 2 f`, since `dyₐ(dΦₛ u) = dyₐ(u) = 0`. -/
theorem coneFlowTimeScaling_of_child {k : ℕ} (hC : LocalFlowMetricPairingStatement.{u}) :
    ConeFlowTimeScalingStatement.{u} E k := by
  intro X y t L hR F x hx s u u' _ hyu _ hyu'
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hjoint : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (fun p : L.Limit × ℝ => F.flow p.1 p.2 0)
      ({x : L.Limit | 0 < L.radialPotential x} ×ˢ univ) := by
    have hi : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℝ)) ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) ∞
        (fun p : L.Limit × ℝ => (p.1, p.2, (0 : 𝔼 k))) :=
      contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
    exact F.flow_smooth.comp hi.contMDiffOn (fun p hp => hp.1)
  have hode : ∀ x' ∈ {x : L.Limit | 0 < L.radialPotential x}, ∀ s' : ℝ,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s'' => F.flow x' s'' 0) s'
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (((1 / 2 : ℝ) • L.radialGradSection) (F.flow x' s' 0))) := by
    intro x' hx' s'
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s'' => F.flow x' s'' 0) s' := by
      have hG := (hjoint (x', s') ⟨hx', mem_univ _⟩).contMDiffAt
        ((hU.prod isOpen_univ).mem_nhds ⟨hx', mem_univ _⟩)
      have hc : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞ (fun s'' : ℝ => (x', s'')) s' :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact (hG.comp s' hc).mdifferentiableAt (by simp)
    have key : ∀ A B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4), A 1 = B 1 → A = B :=
      fun _ _ h => ContinuousLinearMap.ext_ring h
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight
        (((1 / 2 : ℝ) • L.radialGradSection) (F.flow x' s' 0)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s'' => F.flow x' s'' 0) s' := by
      refine key _ _ ?_
      change (1 : ℝ) • (((1 / 2 : ℝ) • L.radialGradSection) (F.flow x' s' 0)) = _
      rw [one_smul]
      exact (F.deriv_time x' hx' s' 0).symm
    rw [heq]
    exact hd.hasMFDerivAt
  have hdy : ∀ (s' : ℝ) (w : TangentSpace (𝓡 4) x),
      (∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x w = 0) → ∀ a,
      L.dCoord a (F.flow x s' 0) (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s' 0) x w) = 0 := by
    intro s' w hw a
    have hev : (L.coordinate a ∘ fun x' => F.flow x' s' 0) =ᶠ[𝓝 x] L.coordinate a :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => by
        change L.coordinate a (F.flow x' s' 0) = L.coordinate a x'
        rw [F.coordinate_flow x' hx']
        simp
    have h : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a ∘ fun x' => F.flow x' s' 0) x =
        mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x := hev.mfderiv_eq
    rw [mfderiv_comp x (((L.coordinate_smooth a) _).mdifferentiableAt (by simp))
      (F.mdifferentiableAt_flow s' 0 hx)] at h
    exact (congrArg (fun T => T w) h).trans (hw a)
  have hderiv : ∀ s' ∈ (univ : Set ℝ), HasDerivAt
      (fun s'' => L.metric.inner (F.flow x s'' 0)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s'' 0) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s'' 0) x u'))
      (2 * L.metric.inner (F.flow x s' 0)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s' 0) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s' 0) x u')) s' := by
    intro s' _
    have h := hC L.Limit L.metric ((1 / 2 : ℝ) • L.radialGradSection)
      (fun x' s'' => F.flow x' s'' 0) _ hU hjoint hode x hx s' u u'
    beta_reduce at h
    convert h using 1
    rw [L.lieDerivMetric_half_radialGrad, L.hessFun_radialPotential hR,
      Finset.sum_eq_zero (fun a _ => by rw [hdy s' u hyu a, zero_mul]), sub_zero]
  have hall := eq_exp_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0) hderiv s
    (mem_univ s)
  have hid : (fun x' => F.flow x' 0 0) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => F.flow_zero x' hx'
  have hm : mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 0) x = mfderiv (𝓡 4) (𝓡 4) id x :=
    hid.mfderiv_eq
  rw [mfderiv_id] at hm
  rw [hall, hm]
  congr 1
  exact L.inner_congr_point (F.flow_zero x hx) u u'

end RicciFlow.Bamler.Structure
