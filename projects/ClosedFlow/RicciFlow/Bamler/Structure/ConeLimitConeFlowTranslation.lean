/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitConeFlowIsometry

/-! # The translations of the radial translation flow are isometric

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, last step: the `∇yₐ` are Killing fields.
`coneFlowTranslationIsometry` proves `ConeFlowTranslationIsometryStatement`.

Proof. Near a point `p` of `{q > 0}` take the local isometric splitting chart
`ψ : V → L.Limit`, in which `yₐ ∘ ψ = zₐ` and the metric is `G₁(w) ⊕ id`, so
`dψ (0, e) = Σ eₐ ∇yₐ`. The curve `σ ↦ Φ(ψ(z + σ (0, w)), 0, -σ w)` has zero velocity (the
flow commutes with its generator), so `Φ(ψ z, 0, w) = ψ(z + (0, w))` for `z` near the base
point and `w` small. Hence `dΦ(·, 0, w)` at `p` is `dψ(z + (0, w)) ∘ dψ(z)⁻¹`, an isometry
since the metric in the chart does not depend on the `ℝᵏ` factor. Finally the set of `τ`
for which `Φ(·, 0, τ v)` is isometric at `x` is locally constant in `τ` (by the action
property), and contains `τ = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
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

/-- The splitting chart model `ℝ^{4-k} × ℝ^k`. -/
local notation:max "𝔽" n:max =>
  EuclideanSpace ℝ (Fin (4 - n)) × EuclideanSpace ℝ (Fin n)

section Curve
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I 1 M]

/-- A curve with zero velocity near a point is constant near it. -/
theorem curve_eventually_eq_of_mfderiv_eq_zero {f : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ r ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ) I f r)
    (hz : ∀ r ∈ U, mfderiv 𝓘(ℝ, ℝ) I f r = 0) {x : ℝ} (hx : x ∈ U) :
    ∀ᶠ r in 𝓝 x, f r = f x := by
  let e := extChartAt I (f x)
  let S : Set ℝ := U ∩ f ⁻¹' e.source
  let F : ℝ → EM := e ∘ f
  have hS : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun r hr => ?_
    exact inter_mem (hU.mem_nhds hr.1)
      ((hf r hr.1).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := I) (f x)).mem_nhds hr.2))
  have hxS : x ∈ S := ⟨hx, mem_extChartAt_source (f x)⟩
  have hmd (r : ℝ) (hr : r ∈ S) : MDifferentiableAt I 𝓘(ℝ, EM) e (f r) := by
    apply mdifferentiableAt_extChartAt
    simpa only [e, Set.mem_preimage, extChartAt_source] using hr.2
  have hF : DifferentiableOn ℝ F S := by
    intro r hr
    exact ((hmd r hr).comp r (hf r hr.1)).differentiableAt.differentiableWithinAt
  have hFzero : S.EqOn (fderiv ℝ F) 0 := by
    intro r hr
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, EM)) r (hmd r hr)
      (hf r hr.1)
    rw [hz r hr.1, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hchain
    exact hchain
  have hopen : IsOpen (S ∩ F ⁻¹' ({F x} : Set EM)) :=
    hS.isOpen_inter_preimage_of_fderiv_eq_zero hF hFzero {F x}
  have hxmem : x ∈ S ∩ F ⁻¹' ({F x} : Set EM) := ⟨hxS, rfl⟩
  filter_upwards [hopen.mem_nhds hxmem] with r hr
  exact e.injOn hr.1.2 hxS.2 hr.2

/-- A curve with zero velocity on a preconnected open set is constant on it. -/
theorem curve_eq_of_mfderiv_eq_zero {f : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hpc : IsPreconnected U) (hf : ∀ r ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ) I f r)
    (hz : ∀ r ∈ U, mfderiv 𝓘(ℝ, ℝ) I f r = 0) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) :
    f a = f b := by
  have hloc : IsLocallyConstant (fun r : U => f r) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    exact (continuous_subtype_val.tendsto r).eventually
      (curve_eventually_eq_of_mfderiv_eq_zero hU hf hz r.2)
  have := isPreconnected_iff_preconnectedSpace.mp hpc
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

end Curve

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The translation field `Σ wₐ ∇yₐ`. -/
def shiftField (L : SplitStaticLimit k X y t) (w : 𝔼 k) (p : L.Limit) :
    TangentSpace (𝓡 4) p :=
  ∑ a, w a • gradFun L.metric (L.coordinate a) p

/-- An injective linear map `ℝ^{4-k} × ℝ^k → ℝ⁴` is surjective. -/
theorem surjective_of_injective_split (D : 𝔽 k →L[ℝ] 𝔼 4)
    (hinj : Function.Injective D) : Function.Surjective D := by
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (D : 𝔽 k →ₗ[ℝ] 𝔼 4)) hinj
  simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at hle
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega)).mp
    hinj

/-- In a local splitting chart, `dψ (0, e) = Σ eₐ ∇yₐ`. -/
theorem mfderiv_split_shift (L : SplitStaticLimit k X y t) {V : Set 𝔽 k}
    (hV : IsOpen V) {ψ : 𝔽 k → L.Limit}
    (hψ : ContMDiffOn 𝓘(ℝ, 𝔽 k) (𝓡 4) ∞ ψ V)
    (hdinj : ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z))
    (hcoord : ∀ z ∈ V, ∀ a, L.coordinate a (ψ z) = z.2 a)
    (hmetric : ∀ z ∈ V, ∀ v w : 𝔽 k,
      L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, v.2))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (v.1, 0))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = 0)
    {z : 𝔽 k} (hz : z ∈ V) (e : 𝔼 k) :
    mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, e) = L.shiftField e (ψ z) := by
  let D : 𝔽 k →L[ℝ] 𝔼 4 := mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z
  have hψd : MDifferentiableAt 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z :=
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  have hderiv (c : Fin k) (w : 𝔽 k) :
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) (D w) = w.2 c := by
    have hyd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) :=
      ((L.coordinate_smooth c) (ψ z)).mdifferentiableAt (by simp)
    let ℓ : 𝔽 k →L[ℝ] ℝ :=
      (EuclideanSpace.proj c).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (4 - k))) (𝔼 k))
    have hev : (L.coordinate c ∘ ψ) =ᶠ[𝓝 z] ℓ :=
      Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp c
    have hℓ : mfderiv 𝓘(ℝ, 𝔽 k) 𝓘(ℝ, ℝ) (L.coordinate c ∘ ψ) z = ℓ := by
      rw [hev.mfderiv_eq]
      exact ℓ.mfderiv_eq
    have hc := mfderiv_comp z hyd hψd
    rw [hℓ] at hc
    exact (congrArg (fun T => T w) hc).symm
  have hsurj : Function.Surjective D := surjective_of_injective_split D (hdinj z hz)
  have hgrad (c : Fin k) :
      D (0, EuclideanSpace.single c 1) = gradFun L.metric (L.coordinate c) (ψ z) := by
    refine gradFun_unique L.metric (L.coordinate c) fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have hw : D w = D (w.1, 0) + D (0, w.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1))
        (D (w.1, 0) + D (0, w.2)) =
        L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (w.1, 0)) +
          L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (0, w.2)) :=
      map_add _ _ _
    rw [hderiv c w, hw, hadd]
    have h1 := (hmetric z hz (w.1, 0) (0, EuclideanSpace.single c 1)).2
    have h2 := (hmetric z hz (0, EuclideanSpace.single c 1) (0, w.2)).1
    rw [L.metric.symm] at h1
    change L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (w.1, 0)) = 0 at h1
    change L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (0, w.2)) =
      inner ℝ (EuclideanSpace.single c (1 : ℝ)) w.2 at h2
    rw [h1, h2, EuclideanSpace.inner_single_left]
    simp
  have hsum : ((0 : EuclideanSpace ℝ (Fin (4 - k))), e) =
      ∑ a, e a • ((0 : EuclideanSpace ℝ (Fin (4 - k))), EuclideanSpace.single a (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext i
      simp [Prod.snd_sum, Pi.single_apply]
  change D (0, e) = _
  rw [hsum, map_sum]
  unfold shiftField
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, hgrad a]
  rfl

/-- In a local splitting chart the metric is `G₁(z₁) ⊕ id`. -/
theorem inner_split_eq (L : SplitStaticLimit k X y t) {V : Set 𝔽 k}
    {ψ : 𝔽 k → L.Limit}
    (hmetric : ∀ z ∈ V, ∀ v w : 𝔽 k,
      L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, v.2))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (v.1, 0))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = 0)
    {z : 𝔽 k} (hz : z ∈ V) (ξ ξ' : 𝔽 k) :
    L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z ξ)
        (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z ξ') =
      L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (ξ.1, 0))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (ξ'.1, 0)) + inner ℝ ξ.2 ξ'.2 := by
  let D : 𝔽 k →L[ℝ] TangentSpace (𝓡 4) (ψ z) := mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z
  have hsplit : ∀ w : 𝔽 k, D w = D (w.1, 0) + D (0, w.2) := fun w => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h1 := (hmetric z hz ξ ξ').2
  have h2 := (hmetric z hz ξ' ξ).2
  have h3 := (hmetric z hz ξ ξ').1
  rw [L.metric.symm] at h2
  change L.metric.inner (ψ z) (D ξ) (D ξ') = _
  change L.metric.inner (ψ z) (D (ξ.1, 0)) (D (0, ξ'.2)) = 0 at h1
  change L.metric.inner (ψ z) (D (0, ξ.2)) (D (ξ'.1, 0)) = 0 at h2
  change L.metric.inner (ψ z) (D (0, ξ.2)) (D (0, ξ'.2)) = inner ℝ ξ.2 ξ'.2 at h3
  rw [hsplit ξ, hsplit ξ']
  simp only [map_add, add_apply]
  rw [h1, h2, h3]
  change _ = L.metric.inner (ψ z) (D (ξ.1, 0)) (D (ξ'.1, 0)) + _
  ring

end SplitStaticLimit

namespace RadialTranslationFlow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- The translation slice `v ↦ Φ(p, s, v)` is differentiable on `{q > 0}`. -/
theorem mdifferentiableAt_shift (F : RadialTranslationFlow L) {p : L.Limit}
    (hp : 0 < L.radialPotential p) (s : ℝ) (v : 𝔼 k) :
    MDifferentiableAt 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => F.flow p s v') v := by
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hG : ContMDiffAt ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) ∞
      (fun q : L.Limit × ℝ × 𝔼 k => F.flow q.1 q.2.1 q.2.2) (p, s, v) :=
    (F.flow_smooth _ hp).contMDiffAt
      ((hU.preimage continuous_fst).mem_nhds (show 0 < L.radialPotential p from hp))
  exact MDifferentiableAt.comp v (f := fun v' : 𝔼 k => (p, s, v'))
    (hG.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_id))

/-- Along a translation line, `d/dε Φ(p, 0, u + ε w) = Σ wₐ ∇yₐ`. -/
theorem hasMFDerivAt_line (F : RadialTranslationFlow L) {p : L.Limit}
    (hp : 0 < L.radialPotential p) (u w : 𝔼 k) (τ : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun ε : ℝ => F.flow p 0 (u + ε • w)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (L.shiftField w (F.flow p 0 (u + τ • w)))) := by
  have hℓ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 k) (fun ε : ℝ => u + ε • w) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    exact ((hasFDerivAt_id τ).smul_const w).const_add u
  have h := (F.mdifferentiableAt_shift hp 0 (u + τ • w)).hasMFDerivAt.comp τ hℓ
  refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  symm
  change (1 : ℝ) • L.shiftField w (F.flow p 0 (u + τ • w)) =
    mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => F.flow p 0 v') (u + τ • w) ((1 : ℝ) • w)
  rw [one_smul, one_smul, F.deriv_shift p hp 0 (u + τ • w) w]
  rfl

/-- The translations commute with their generator: `dΦ(·, 0, u)(Σ wₐ ∇yₐ) = Σ wₐ ∇yₐ`. -/
theorem mfderiv_shiftField (F : RadialTranslationFlow L) {p : L.Limit}
    (hp : 0 < L.radialPotential p) (u w : 𝔼 k) :
    mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 u) p (L.shiftField w p) =
      L.shiftField w (F.flow p 0 u) := by
  have hc := F.hasMFDerivAt_line hp 0 w 0
  have hc0 : F.flow p 0 (0 + (0 : ℝ) • w) = p := by
    rw [zero_smul, add_zero, F.flow_zero p hp]
  have hq : 0 < L.radialPotential (F.flow p 0 (0 + (0 : ℝ) • w)) := by rwa [hc0]
  have hcomp := (F.mdifferentiableAt_flow 0 u hq).hasMFDerivAt.comp 0 hc
  have hfun : ((fun x' => F.flow x' 0 u) ∘ fun ε : ℝ => F.flow p 0 (0 + ε • w)) =
      fun ε : ℝ => F.flow p 0 (u + ε • w) := by
    funext ε
    change F.flow (F.flow p 0 (0 + ε • w)) 0 u = _
    rw [F.flow_add p hp, add_zero, zero_add, add_comm]
  rw [hfun] at hcomp
  have huniq := (HasMFDerivAt.mfderiv (F.hasMFDerivAt_line hp u w 0)).symm.trans
    (HasMFDerivAt.mfderiv hcomp)
  have h1 : L.shiftField w (F.flow p 0 (u + (0 : ℝ) • w)) =
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 u) (F.flow p 0 (0 + (0 : ℝ) • w))
        (L.shiftField w (F.flow p 0 (0 + (0 : ℝ) • w))) := by
    have h := DFunLike.congr_fun huniq 1
    change (1 : ℝ) • L.shiftField w (F.flow p 0 (u + (0 : ℝ) • w)) =
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 u) (F.flow p 0 (0 + (0 : ℝ) • w))
        ((1 : ℝ) • L.shiftField w (F.flow p 0 (0 + (0 : ℝ) • w))) at h
    rw [one_smul, one_smul] at h
    exact h
  rw [hc0] at h1
  rw [zero_smul, add_zero] at h1
  exact h1.symm

/-- `Σ (-wₐ) ∇yₐ = -Σ wₐ ∇yₐ`. -/
theorem _root_.RicciFlow.Bamler.Structure.SplitStaticLimit.shiftField_neg
    (L : SplitStaticLimit k X y t) (w : 𝔼 k) (p : L.Limit) :
    L.shiftField (-w) p = -L.shiftField w p := by
  unfold SplitStaticLimit.shiftField
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.neg_apply, neg_smul]

/-- **Translation in a splitting chart**: `Φ(ψ z, 0, w) = ψ(z + (0, w))`, when the segment
`z + σ (0, w)`, `σ ∈ (-2, 2)`, stays in the chart and in `{q > 0}`. The curve
`σ ↦ Φ(ψ(z + σ (0, w)), 0, -σ w)` has zero velocity. -/
theorem flow_split_eq (F : RadialTranslationFlow L) {V : Set (𝔽 k)}
    (hV : IsOpen V) {ψ : 𝔽 k → L.Limit}
    (hψ : ContMDiffOn 𝓘(ℝ, 𝔽 k) (𝓡 4) ∞ ψ V)
    (hdinj : ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z))
    (hcoord : ∀ z ∈ V, ∀ a, L.coordinate a (ψ z) = z.2 a)
    (hmetric : ∀ z ∈ V, ∀ v w : 𝔽 k,
      L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, v.2))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        L.metric.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (v.1, 0))
          (mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z (0, w.2)) = 0)
    {z : 𝔽 k} {w : 𝔼 k}
    (hzw : ∀ σ ∈ Ioo (-2 : ℝ) 2,
      z + σ • ((0 : EuclideanSpace ℝ (Fin (4 - k))), w) ∈ V ∧
        0 < L.radialPotential (ψ (z + σ • ((0 : EuclideanSpace ℝ (Fin (4 - k))), w)))) :
    F.flow (ψ z) 0 w = ψ (z + ((0 : EuclideanSpace ℝ (Fin (4 - k))), w)) := by
  let e0 : 𝔽 k := ((0 : EuclideanSpace ℝ (Fin (4 - k))), w)
  let γ : ℝ → L.Limit := fun σ => ψ (z + σ • e0)
  let h : ℝ → L.Limit := fun σ => F.flow (γ σ) 0 ((-σ) • w)
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hγ : ∀ σ ∈ Ioo (-2 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ σ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (L.shiftField w (γ σ))) := by
    intro σ hσ
    have hℓ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔽 k) (fun σ : ℝ => z + σ • e0) σ
        ((1 : ℝ →L[ℝ] ℝ).smulRight e0) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (((hasFDerivAt_id σ).smul_const e0).const_add z)
    have hψd : MDifferentiableAt 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ (z + σ • e0) :=
      ((hψ _ (hzw σ hσ).1).contMDiffAt (hV.mem_nhds (hzw σ hσ).1)).mdifferentiableAt
        (by simp)
    refine (hψd.hasMFDerivAt.comp σ hℓ).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ (z + σ • e0) ((1 : ℝ) • e0) =
      (1 : ℝ) • L.shiftField w (γ σ)
    rw [one_smul, one_smul]
    exact SplitStaticLimit.mfderiv_split_shift L hV hψ hdinj hcoord hmetric (hzw σ hσ).1 w
  have hh : ∀ σ ∈ Ioo (-2 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) h σ 0 := by
    intro σ hσ
    have hq : 0 < L.radialPotential (γ σ) := (hzw σ hσ).2
    let G : L.Limit × ℝ × 𝔼 k → L.Limit := fun q => F.flow q.1 q.2.1 q.2.2
    have hGd : MDifferentiableAt ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) G
        (γ σ, 0, (-σ) • w) := by
      have hU' : IsOpen {q : L.Limit × ℝ × 𝔼 k | 0 < L.radialPotential q.1} :=
        hU.preimage continuous_fst
      exact ((F.flow_smooth (γ σ, 0, (-σ) • w) hq).contMDiffAt
        (hU'.mem_nhds hq)).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) σ 0 :=
      hasMFDerivAt_const _ _
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 k) (fun σ : ℝ => (-σ) • w) σ
        ((-(ContinuousLinearMap.id ℝ ℝ)).smulRight w) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id σ).neg.smul_const w)
    have hcomp := hGd.hasMFDerivAt.comp σ ((hγ σ hσ).prodMk (h2.prodMk h3))
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have hP2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)) (𝓡 4)
        (fun p' : ℝ × 𝔼 k => G (γ σ, p')) (0, (-σ) • w) :=
      hGd.comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hsplit := mfderiv_prod_eq_add_apply (v := (L.shiftField w (γ σ), (0 : ℝ), -w)) hGd
    have hsplit2 := mfderiv_prod_eq_add_apply (v := ((0 : ℝ), -w)) hP2
    have htime : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => G (γ σ, s', (-σ) • w)) 0 (0 : ℝ) = 0 :=
      map_zero _
    have hshift := F.deriv_shift (γ σ) hq 0 ((-σ) • w) (-w)
    have hcomm := F.mfderiv_shiftField hq ((-σ) • w) w
    change mfderiv ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) G (γ σ, 0, (-σ) • w)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (L.shiftField w (γ σ))) 1, (0 : ℝ →L[ℝ] ℝ) 1,
          ((-(ContinuousLinearMap.id ℝ ℝ)).smulRight w) 1) = 0
    have ht : ((((1 : ℝ →L[ℝ] ℝ).smulRight (L.shiftField w (γ σ))) 1, (0 : ℝ →L[ℝ] ℝ) 1,
          ((-(ContinuousLinearMap.id ℝ ℝ)).smulRight w) 1) :
          TangentSpace ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (γ σ, (0 : ℝ), (-σ) • w)) =
        ((L.shiftField w (γ σ), (0 : ℝ), -w) :
          TangentSpace ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (γ σ, (0 : ℝ), (-σ) • w)) := by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change (1 : ℝ) • L.shiftField w (γ σ) = L.shiftField w (γ σ)
        exact one_smul _ _
      · change (-(1 : ℝ)) • w = -w
        rw [neg_smul, one_smul]
    refine (congrArg (fun v => mfderiv ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) G
      (γ σ, 0, (-σ) • w) v) ht).trans ?_
    refine hsplit.trans ?_
    change mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 ((-σ) • w)) (γ σ)
        (L.shiftField w (γ σ)) +
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)) (𝓡 4) (fun p' : ℝ × 𝔼 k => G (γ σ, p'))
        (0, (-σ) • w) ((0 : ℝ), -w) = 0
    rw [hsplit2, hcomm]
    change L.shiftField w (F.flow (γ σ) 0 ((-σ) • w)) +
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => G (γ σ, s', (-σ) • w)) 0 (0 : ℝ) +
        mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => F.flow (γ σ) 0 v') ((-σ) • w) (-w)) = 0
    rw [htime, hshift, zero_add]
    change L.shiftField w _ + L.shiftField (-w) _ = 0
    rw [SplitStaticLimit.shiftField_neg, add_neg_cancel]
  have hJ : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hJ1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hconst : h 1 = h 0 := curve_eq_of_mfderiv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun σ hσ => (hh σ hσ).mdifferentiableAt) (fun σ hσ => (hh σ hσ).mfderiv) hJ1 hJ
  have hz0 : 0 < L.radialPotential (ψ z) := by simpa using (hzw 0 hJ).2
  have hz1 : 0 < L.radialPotential (γ 1) := (hzw 1 hJ1).2
  have h0 : h 0 = ψ z := by
    change F.flow (ψ (z + (0 : ℝ) • e0)) 0 ((-(0 : ℝ)) • w) = ψ z
    rw [zero_smul, add_zero, neg_zero, zero_smul, F.flow_zero _ hz0]
  have h1 : h 1 = F.flow (γ 1) 0 (-w) := by
    change F.flow (γ 1) 0 ((-(1 : ℝ)) • w) = _
    rw [neg_smul, one_smul]
  calc F.flow (ψ z) 0 w = F.flow (h 1) 0 w := by rw [hconst, h0]
    _ = γ 1 := by rw [h1, F.flow_add _ hz1, add_zero, neg_add_cancel, F.flow_zero _ hz1]
    _ = ψ (z + e0) := by
      change ψ (z + (1 : ℝ) • e0) = _
      rw [one_smul]

/-- **Local isometry**: near `τ = 0`, the translations `Φ(·, 0, w)` are isometric at a point
of `{q > 0}`, read off in a splitting chart. -/
theorem exists_local_isometry (F : RadialTranslationFlow L) {p : L.Limit}
    (hp : 0 < L.radialPotential p) :
    ∃ ε > 0, ∀ (w : 𝔼 k), ‖w‖ < ε → ∀ (u u' : TangentSpace (𝓡 4) p),
      L.metric.inner (F.flow p 0 w) (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 w) p u)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 w) p u') = L.metric.inner p u u' := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z0, hz0, rfl⟩, hdinj, hcoord, hmetric, hiso⟩ := L.local_split p
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hW : IsOpen (V ∩ ψ ⁻¹' {x : L.Limit | 0 < L.radialPotential x}) :=
    hψ.continuousOn.isOpen_inter_preimage hV hU
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hW z0 ⟨hz0, hp⟩
  refine ⟨R / 4, by positivity, fun w hw u u' => ?_⟩
  let e0 : 𝔽 k := ((0 : EuclideanSpace ℝ (Fin (4 - k))), w)
  have he0 : ‖e0‖ = ‖w‖ := by
    change ‖(((0 : EuclideanSpace ℝ (Fin (4 - k))), w) : 𝔽 k)‖ = ‖w‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hseg : ∀ z ∈ Metric.ball z0 (R / 2), ∀ σ ∈ Ioo (-2 : ℝ) 2,
      z + σ • e0 ∈ V ∩ ψ ⁻¹' {x : L.Limit | 0 < L.radialPotential x} := by
    intro z hz σ hσ
    refine hball ?_
    rw [Metric.mem_ball] at hz ⊢
    have hσ' : |σ| < 2 := abs_lt.mpr hσ
    calc dist (z + σ • e0) z0 ≤ dist z z0 + ‖σ • e0‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ = dist z z0 + |σ| * ‖w‖ := by rw [norm_smul, he0, Real.norm_eq_abs]
      _ < R / 2 + 2 * (R / 4) := by
          gcongr
      _ = R := by ring
  have hloc : ∀ z ∈ Metric.ball z0 (R / 2), F.flow (ψ z) 0 w = ψ (z + e0) := fun z hz =>
    F.flow_split_eq hV hψ hdinj hcoord hmetric fun σ hσ => hseg z hz σ hσ
  have hz0b : z0 ∈ Metric.ball z0 (R / 2) := Metric.mem_ball_self (by positivity)
  have hz1 : z0 + e0 ∈ V := by
    have h := (hseg z0 hz0b 1 ⟨by norm_num, by norm_num⟩).1
    rwa [one_smul] at h
  have hψd : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z := fun z hz =>
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  let D0 := mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ z0
  let D1 := mfderiv 𝓘(ℝ, 𝔽 k) (𝓡 4) ψ (z0 + e0)
  have hev : ((fun x' => F.flow x' 0 w) ∘ ψ) =ᶠ[𝓝 z0] (ψ ∘ fun z => z + e0) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0b) fun z hz => hloc z hz
  have htr : HasMFDerivAt 𝓘(ℝ, 𝔽 k) 𝓘(ℝ, 𝔽 k) (fun z => z + e0) z0
      (ContinuousLinearMap.id ℝ (𝔽 k)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id z0).add_const e0)
  have hder : ∀ ξ : 𝔽 k,
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 w) (ψ z0) (D0 ξ) = D1 ξ := by
    intro ξ
    have hL := mfderiv_comp z0 (F.mdifferentiableAt_flow 0 w hp) (hψd z0 hz0)
    have hR := (((hψd _ hz1).hasMFDerivAt).comp z0 htr).mfderiv
    rw [hev.mfderiv_eq, hR] at hL
    exact (congrArg (fun T => T ξ) hL).symm
  obtain ⟨ξ, rfl⟩ := SplitStaticLimit.surjective_of_injective_split D0 (hdinj z0 hz0) u
  obtain ⟨ξ', rfl⟩ := SplitStaticLimit.surjective_of_injective_split D0 (hdinj z0 hz0) u'
  refine (congrArg₂ (fun a b => L.metric.inner (F.flow (ψ z0) 0 w) a b) (hder ξ)
    (hder ξ')).trans ?_
  refine (L.inner_congr_point (hloc z0 hz0b) _ _).trans ?_
  have h1 := SplitStaticLimit.inner_split_eq L hmetric hz1 ξ ξ'
  have h0 := SplitStaticLimit.inner_split_eq L hmetric hz0 ξ ξ'
  have hfst : (z0 + e0).1 = z0.1 := by
    change z0.1 + 0 = z0.1
    rw [add_zero]
  change L.metric.inner (ψ (z0 + e0)) (D1 ξ) (D1 ξ') = L.metric.inner (ψ z0) (D0 ξ) (D0 ξ')
  rw [h1, h0, hiso _ hz1 _ hz0 hfst]

end RadialTranslationFlow

/-- **The translations `Φ(·, 0, v)` are isometric** on `{q > 0}`: the set of `τ` for which
`Φ(·, 0, τ v)` is isometric at `x` is locally constant (by the action property and the local
isometry at `Φ(x, 0, τ v)`) and contains `0`. -/
theorem coneFlowTranslationIsometry {k : ℕ} : ConeFlowTranslationIsometryStatement.{u} E k := by
  intro X y t L F x hx v
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  let P : ℝ → Prop := fun τ => ∀ u u' : TangentSpace (𝓡 4) x,
    L.metric.inner (F.flow x 0 (τ • v))
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ • v)) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ • v)) x u') = L.metric.inner x u u'
  have hloc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro τ
    have hpτ : 0 < L.radialPotential (F.flow x 0 (τ • v)) := by
      rw [F.potential_flow x hx]
      simpa using hx
    obtain ⟨ε, hε, hiso⟩ := F.exists_local_isometry hpτ
    have hc : Continuous fun τ' : ℝ => ‖(τ' - τ) • v‖ := by fun_prop
    have hnhds : ∀ᶠ τ' in 𝓝 τ, ‖(τ' - τ) • v‖ < ε :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    filter_upwards [hnhds] with τ' hτ'
    have hadd : ∀ x' : L.Limit, 0 < L.radialPotential x' →
        F.flow x' 0 (τ' • v) = F.flow (F.flow x' 0 (τ • v)) 0 ((τ' - τ) • v) := by
      intro x' hx'
      rw [F.flow_add x' hx', add_zero, ← add_smul, add_sub_cancel]
    have hev : (fun x' => F.flow x' 0 (τ' • v)) =ᶠ[𝓝 x]
        ((fun x'' => F.flow x'' 0 ((τ' - τ) • v)) ∘ fun x' => F.flow x' 0 (τ • v)) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => hadd x' hx'
    have hd : ∀ a : TangentSpace (𝓡 4) x,
        mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ' • v)) x a =
          mfderiv (𝓡 4) (𝓡 4) (fun x'' => F.flow x'' 0 ((τ' - τ) • v)) (F.flow x 0 (τ • v))
            (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ • v)) x a) := by
      intro a
      rw [hev.mfderiv_eq, mfderiv_comp x (F.mdifferentiableAt_flow 0 _ hpτ)
        (F.mdifferentiableAt_flow 0 (τ • v) hx)]
      rfl
    have hkey : ∀ u u' : TangentSpace (𝓡 4) x,
        L.metric.inner (F.flow x 0 (τ' • v))
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ' • v)) x u)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ' • v)) x u') =
        L.metric.inner (F.flow x 0 (τ • v))
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ • v)) x u)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 (τ • v)) x u') := by
      intro u u'
      rw [hd u, hd u']
      exact (L.inner_congr_point (hadd x hx) _ _).trans (hiso _ hτ' _ _)
    apply propext
    constructor
    · intro H u u'
      rw [← hkey]
      exact H u u'
    · intro H u u'
      rw [hkey]
      exact H u u'
  have h0 : P 0 := by
    intro u u'
    have hx0 : F.flow x 0 ((0 : ℝ) • v) = x := by rw [zero_smul, F.flow_zero x hx]
    have hev : (fun x' => F.flow x' 0 ((0 : ℝ) • v)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => by
        change F.flow x' 0 ((0 : ℝ) • v) = x'
        rw [zero_smul, F.flow_zero x' hx']
    rw [hev.mfderiv_eq, mfderiv_id]
    exact L.inner_congr_point hx0 _ _
  have h1 : P 1 := (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0)
    (mem_univ 1)) ▸ h0
  intro u u'
  have h : L.metric.inner (F.flow x 0 ((1 : ℝ) • v))
      (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 ((1 : ℝ) • v)) x u)
      (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 ((1 : ℝ) • v)) x u') =
      L.metric.inner x u u' := h1 u u'
  rw [one_smul] at h
  exact h

end RicciFlow.Bamler.Structure
