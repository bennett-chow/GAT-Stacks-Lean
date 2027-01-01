/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialTranslationFlow

/-! # The cone map is isometric, closed over the link scaling child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step.
`coneFlowIsometry_of_linkScaling` proves `ConeFlowIsometryStatement` over one child:

* `ConeFlowLinkScalingStatement`: the differential of `Φ(·, s, v)` multiplies the metric by
  `e^{2s}` on `ker dq ∩ ker dy` (`L_{∇q/2} g = ∇²q = 2(g - Σ dyₐ²)`, and the `∇yₐ` are
  Killing fields).

`coneFlowLinkScaling_of_children` proves that child over two smaller ones,
`ConeFlowTimeScalingStatement` (the radial flow `Φ(·, s, 0)`) and
`ConeFlowTranslationIsometryStatement` (the translations `Φ(·, 0, v)`), using
`Φ(·, s, v) = Φ(·, s, 0) ∘ Φ(·, 0, v)`; `coneFlowIsometry_of_children` composes the two.

Proved here: in a link chart, `dΨ(v₁, ρ, b) = dΦ(d incl (dc⁻¹ v₁)) + (ρ / r) ∇q / 2 +
Σ bₐ ∇yₐ` (chain rule and the partial derivatives of the flow). The first term lies in
`ker dq ∩ ker dy` (`q ∘ Φ ∘ incl = r²` and `y ∘ Φ ∘ incl = v` are constant on the link), so
it is orthogonal to the normal part; and the normal part has `|∇q / (2r)| = 1`,
`∇q ⊥ ∇yₐ` and orthonormal `∇yₐ`.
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

/-- **Child (link scaling).** On a static split limit with the radial identities, the
differential of the joint flow `Φ(·, s, v)` at a point of `{q > 0}` multiplies the metric
by `e^{2s}` on `ker dq ∩ ker dy`. (Along `s ↦ Φ(x, s, 0)` the pairing `g(dΦ u, dΦ u')` has
derivative `(L_{∇q/2} g)(dΦ u, dΦ u') = 2 (g - Σ dyₐ²)(dΦ u, dΦ u') = 2 g(dΦ u, dΦ u')`, since
`y ∘ Φ = y + v`; and `Φ(·, 0, v)` is an isometry since `∇²yₐ = 0` in the splitting charts.) -/
def ConeFlowLinkScalingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
  ∀ (F : RadialTranslationFlow L) (x : L.Limit), 0 < L.radialPotential x →
  ∀ (s : ℝ) (v : 𝔼 k) (u u' : TangentSpace (𝓡 4) x),
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x u = 0 →
    (∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x u = 0) →
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x u' = 0 →
    (∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x u' = 0) →
    L.metric.inner (F.flow x s v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) x u') =
      Real.exp (2 * s) * L.metric.inner x u u'

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- `dq_p(w)` as a real number. -/
def dRad (L : SplitStaticLimit k X y t) (p : L.Limit) (w : TangentSpace (𝓡 4) p) : ℝ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential p w

/-- `dy_a(w)` at `p` as a real number. -/
def dCoord (L : SplitStaticLimit k X y t) (a : Fin k) (p : L.Limit)
    (w : TangentSpace (𝓡 4) p) : ℝ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) p w

/-- The normal part `σ ∇q / 2 + Σ bₐ ∇yₐ` of a cone derivative. -/
def coneNormal (L : SplitStaticLimit k X y t) (p : L.Limit) (σ : ℝ) (b : 𝔼 k) :
    TangentSpace (𝓡 4) p :=
  σ • L.jointField none p + ∑ a, b a • L.jointField (some a) p

/-- Pairing with the normal part. -/
theorem inner_coneNormal_right (L : SplitStaticLimit k X y t) (p : L.Limit) (σ : ℝ)
    (b : 𝔼 k) (w : TangentSpace (𝓡 4) p) :
    L.metric.inner p w (L.coneNormal p σ b) =
      σ * ((1 / 2) * L.dRad p w) + ∑ a, b a * L.dCoord a p w := by
  have h0 : L.metric.inner p w (L.jointField none p) =
      (1 / 2) * L.dRad p w := by
    change L.metric.inner p w ((1 / 2 : ℝ) • gradFun L.metric L.radialPotential p) = _
    rw [map_smul, inner_gradFun_right]
    rfl
  have h1 : ∀ a, L.metric.inner p w (L.jointField (some a) p) =
      L.dCoord a p w := fun a => inner_gradFun_right _ _ _ _
  unfold coneNormal
  rw [map_add, map_smul, map_sum, h0]
  simp_rw [map_smul, h1]
  rfl

/-- `dq` of the normal part. -/
theorem mfderiv_radialPotential_coneNormal (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (p : L.Limit) (σ : ℝ) (b : 𝔼 k) :
    L.dRad p (L.coneNormal p σ b) = σ * (2 * L.radialPotential p) := by
  unfold coneNormal dRad
  rw [map_add, map_smul, L.mfderiv_radialPotential_jointField hR,
    L.mfderiv_radialPotential_shift hR]
  change σ * (2 * L.radialPotential p) + 0 = _
  ring

/-- `dy_c` of the normal part. -/
theorem mfderiv_coordinate_coneNormal (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (p : L.Limit) (σ : ℝ) (b : 𝔼 k) (c : Fin k) :
    L.dCoord c p (L.coneNormal p σ b) = b c := by
  unfold coneNormal dCoord
  rw [map_add, map_smul, L.mfderiv_coordinate_jointField hR,
    L.mfderiv_coordinate_shift hR]
  change σ * 0 + b c = b c
  ring

/-- The normal parts pair as `σ σ' q + ⟨b, b'⟩`. -/
theorem inner_coneNormal_coneNormal (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (p : L.Limit) (σ σ' : ℝ) (b b' : 𝔼 k) :
    L.metric.inner p (L.coneNormal p σ b) (L.coneNormal p σ' b') =
      σ * σ' * L.radialPotential p + inner ℝ b b' := by
  rw [inner_coneNormal_right, mfderiv_radialPotential_coneNormal L hR]
  simp_rw [mfderiv_coordinate_coneNormal L hR]
  have hb : ∑ a, b' a * b a = inner ℝ b b' := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  rw [hb]
  ring

end SplitStaticLimit

section ConeDerivative
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- **The derivative of the cone map in a link chart**: `dΨ(v₁, ρ, b) =
dΦ(d incl (dc⁻¹ v₁)) + (ρ / r) ∇q / 2 + Σ bₐ ∇yₐ`. -/
theorem UnitLinkManifold.mfderiv_coneMap_chart (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (c : OpenPartialHomeomorph D.Link (𝔼 m))
    (hc : c ∈ atlas (𝔼 m) D.Link) (z : 𝔼 m × ℝ × 𝔼 k)
    (hz : z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k))))
    (v : 𝔼 m × ℝ × 𝔼 k) :
    mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
        (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z v =
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2) (D.incl (c.symm z.1))
          (mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)) +
        L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) (z.2.1⁻¹ * v.2.1)
          v.2.2 := by
  obtain ⟨hz1, hr, -⟩ := hz
  change 0 < z.2.1 at hr
  have hx₀ : 0 < L.radialPotential (D.incl (c.symm z.1)) := D.radialPotential_incl_pos _
  let G : L.Limit × ℝ × 𝔼 k → L.Limit := fun p => F.flow p.1 p.2.1 p.2.2
  have hGd : ∀ (p : L.Limit × ℝ × 𝔼 k), 0 < L.radialPotential p.1 →
      MDifferentiableAt ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) G p := by
    intro p hp
    have hU : IsOpen {p : L.Limit × ℝ × 𝔼 k | 0 < L.radialPotential p.1} :=
      isOpen_lt continuous_const (L.radialPotential_contMDiff.continuous.comp continuous_fst)
    exact ((F.flow_smooth p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcs' : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcs : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm z.1 :=
    ((hcs' z.1 hz1).contMDiffAt (c.open_target.mem_nhds hz1)).mdifferentiableAt (by simp)
  have hinc : MDifferentiableAt (𝓡 m) (𝓡 4) D.incl (c.symm z.1) :=
    (D.incl_smooth (c.symm z.1)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4) (fun z => D.incl (c.symm z.1)) z
      (((mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1)).comp
        (mfderiv (𝓡 m) (𝓡 m) c.symm z.1)).comp
        (ContinuousLinearMap.fst ℝ (𝔼 m) (ℝ × 𝔼 k))) :=
    (hinc.hasMFDerivAt.comp z.1 hcs.hasMFDerivAt).comp z
      (hasMFDerivAt_iff_hasFDerivAt.mpr hasFDerivAt_fst)
  have h2 : HasMFDerivAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) 𝓘(ℝ, ℝ) (fun z => Real.log z.2.1) z
      (z.2.1⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.snd ℝ (𝔼 m) (ℝ × 𝔼 k)))) := by
    have hf : HasFDerivAt (fun z : 𝔼 m × ℝ × 𝔼 k => z.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
          (ContinuousLinearMap.snd ℝ (𝔼 m) (ℝ × 𝔼 k))) z := hasFDerivAt_snd.fst
    have hl := (Real.hasDerivAt_log hr.ne').comp_hasFDerivAt z hf
    exact hasMFDerivAt_iff_hasFDerivAt.mpr hl
  have h3 : HasMFDerivAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) 𝓘(ℝ, 𝔼 k) (fun z => z.2.2) z
      ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.snd ℝ (𝔼 m) (ℝ × 𝔼 k))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hasFDerivAt_snd.snd
  have hP := hGd (D.incl (c.symm z.1), Real.log z.2.1, z.2.2) hx₀
  have hΨ := hP.hasMFDerivAt.comp z (h1.prodMk (h2.prodMk h3))
  have hΨ' : HasMFDerivAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
      (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z _ := hΨ
  rw [hΨ'.mfderiv]
  have hP2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)) (𝓡 4)
      (fun p' : ℝ × 𝔼 k => G (D.incl (c.symm z.1), p')) (Real.log z.2.1, z.2.2) :=
    hP.comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have htime : ∀ σ : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 4)
      (fun s' => F.flow (D.incl (c.symm z.1)) s' z.2.2) (Real.log z.2.1) σ =
      σ • L.jointField none (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) := by
    intro σ
    have h := F.deriv_time _ hx₀ (Real.log z.2.1) z.2.2
    have h' := (mfderiv 𝓘(ℝ, ℝ) (𝓡 4)
      (fun s' => F.flow (D.incl (c.symm z.1)) s' z.2.2) (Real.log z.2.1)).map_smul σ (1 : ℝ)
    rw [h] at h'
    convert h' using 2
    · exact congrArg _ (mul_one σ).symm
    · rfl
  have e1 : ∀ (a : TangentSpace (𝓡 4) (D.incl (c.symm z.1))) (σ : ℝ) (b : 𝔼 k),
      mfderiv ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) G
          (D.incl (c.symm z.1), Real.log z.2.1, z.2.2) (a, σ, b) =
        mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2)
            (D.incl (c.symm z.1)) a +
          L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) σ b := by
    intro a σ b
    refine (mfderiv_prod_eq_add_apply hP).trans (congrArg₂ (· + ·) rfl
      ((mfderiv_prod_eq_add_apply hP2).trans ?_))
    exact congrArg₂ (· + ·) (htime σ) (F.deriv_shift _ hx₀ (Real.log z.2.1) z.2.2 b)
  exact e1 _ _ _

/-- A function constant along a map has vanishing differential on its image. -/
theorem mfderiv_apply_eq_zero_of_comp_eq_const (D : UnitLinkManifold.{u} m L)
    {f : L.Limit → ℝ} {g : D.Link → L.Limit} {n : D.Link}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (g n)) (hg : MDifferentiableAt (𝓡 m) (𝓡 4) g n)
    {C : ℝ} (h : ∀ n', f (g n') = C) (a : TangentSpace (𝓡 m) n) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (g n) (mfderiv (𝓡 m) (𝓡 4) g n a) = 0 := by
  have hc : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (f ∘ g) n = 0 := by
    rw [show f ∘ g = fun _ => C from funext h]
    exact mfderiv_const
  rw [mfderiv_comp n hf hg] at hc
  exact congrArg (fun T => T a) hc

/-- The pairing of sums in a tangent space. -/
theorem inner_add_add (L : SplitStaticLimit k X y t) (p : L.Limit)
    (a b c d : TangentSpace (𝓡 4) p) :
    L.metric.inner p (a + b) (c + d) =
      L.metric.inner p a c + L.metric.inner p a d +
        (L.metric.inner p b c + L.metric.inner p b d) := by
  simp only [map_add, add_apply]
  ring

/-- Link directions pushed by the flow lie in `ker dq ∩ ker dy`. -/
theorem UnitLinkManifold.flow_incl_ker (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (n : D.Link) (s : ℝ) (v : 𝔼 k)
    (a : TangentSpace (𝓡 m) n) :
    L.dRad (F.flow (D.incl n) s v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) (D.incl n)
          (mfderiv (𝓡 m) (𝓡 4) D.incl n a)) = 0 ∧
      ∀ b : Fin k, L.dCoord b (F.flow (D.incl n) s v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) (D.incl n)
          (mfderiv (𝓡 m) (𝓡 4) D.incl n a)) = 0 := by
  have hx₀ := D.radialPotential_incl_pos n
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hΦ : MDifferentiableAt (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) (D.incl n) := by
    have hG : ContMDiffAt ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) ∞
        (fun p : L.Limit × ℝ × 𝔼 k => F.flow p.1 p.2.1 p.2.2) (D.incl n, s, v) :=
      (F.flow_smooth _ hx₀).contMDiffAt
        ((hU.preimage continuous_fst).mem_nhds (show 0 < L.radialPotential (D.incl n) from hx₀))
    exact MDifferentiableAt.comp (D.incl n) (f := fun x' : L.Limit => (x', s, v))
      (hG.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hinc : MDifferentiableAt (𝓡 m) (𝓡 4) D.incl n :=
    (D.incl_smooth n).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 m) (𝓡 4) (fun n' => F.flow (D.incl n') s v) n :=
    hΦ.comp n hinc
  have hcomp : mfderiv (𝓡 m) (𝓡 4) (fun n' => F.flow (D.incl n') s v) n a =
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) (D.incl n)
        (mfderiv (𝓡 m) (𝓡 4) D.incl n a) := by
    have h := mfderiv_comp n hΦ hinc
    exact congrArg (fun T => T a) h
  refine ⟨?_, fun b => ?_⟩
  · unfold SplitStaticLimit.dRad
    rw [← hcomp]
    refine mfderiv_apply_eq_zero_of_comp_eq_const D
      ((L.radialPotential_contMDiff _).mdifferentiableAt (by simp)) hg
      (C := Real.exp (2 * s)) (fun n' => ?_) a
    rw [F.potential_flow _ (D.radialPotential_incl_pos n'), D.radialPotential_incl, mul_one]
  · unfold SplitStaticLimit.dCoord
    rw [← hcomp]
    refine mfderiv_apply_eq_zero_of_comp_eq_const D
      (((L.coordinate_smooth b) _).mdifferentiableAt (by simp)) hg
      (C := v b) (fun n' => ?_) a
    rw [F.coordinate_flow _ (D.radialPotential_incl_pos n'), D.coordinate_incl, zero_add]

/-- Link directions lie in `ker dq ∩ ker dy`. -/
theorem UnitLinkManifold.incl_ker (D : UnitLinkManifold.{u} m L) (n : D.Link)
    (a : TangentSpace (𝓡 m) n) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (D.incl n) (mfderiv (𝓡 m) (𝓡 4) D.incl n a) = 0 ∧
      ∀ b : Fin k, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate b) (D.incl n)
        (mfderiv (𝓡 m) (𝓡 4) D.incl n a) = 0 := by
  have hinc : MDifferentiableAt (𝓡 m) (𝓡 4) D.incl n :=
    (D.incl_smooth n).mdifferentiableAt (by simp)
  refine ⟨mfderiv_apply_eq_zero_of_comp_eq_const D
      ((L.radialPotential_contMDiff _).mdifferentiableAt (by simp)) hinc
      (C := 1) D.radialPotential_incl a, fun b => ?_⟩
  exact mfderiv_apply_eq_zero_of_comp_eq_const D
    (((L.coordinate_smooth b) _).mdifferentiableAt (by simp)) hinc
    (C := 0) (fun n' => D.coordinate_incl n' b) a

end ConeDerivative

/-- **Child A (time scaling).** The differential of the time-`s` radial flow `Φ(·, s, 0)`
at a point of `{q > 0}` multiplies the metric by `e^{2s}` on `ker dq ∩ ker dy`: along
`s ↦ Φ(x, s, 0)`, `f(s) = g(dΦ u, dΦ u')` has `f' = (L_{∇q/2} g)(dΦ u, dΦ u') =
∇²q(dΦ u, dΦ u') = 2 f`, since `dy(dΦ u) = dy(u) = 0`. -/
def ConeFlowTimeScalingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
  ∀ (F : RadialTranslationFlow L) (x : L.Limit), 0 < L.radialPotential x →
  ∀ (s : ℝ) (u u' : TangentSpace (𝓡 4) x),
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x u = 0 →
    (∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x u = 0) →
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x u' = 0 →
    (∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x u' = 0) →
    L.metric.inner (F.flow x s 0)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s 0) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s 0) x u') =
      Real.exp (2 * s) * L.metric.inner x u u'

/-- **Child B (translations are isometric).** The differential of the translation
`Φ(·, 0, v)` at a point of `{q > 0}` preserves the metric: `Φ(·, 0, τ b)` is the flow of
`Σ bₐ ∇yₐ`, a Killing field since `∇²yₐ = 0` (in a splitting chart `yₐ = zₐ` and the metric
is `G₁(w) ⊕ id`). -/
def ConeFlowTranslationIsometryStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t),
  ∀ (F : RadialTranslationFlow L) (x : L.Limit), 0 < L.radialPotential x →
  ∀ (v : 𝔼 k) (u u' : TangentSpace (𝓡 4) x),
    L.metric.inner (F.flow x 0 v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 v) x u)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 v) x u') =
      L.metric.inner x u u'

/-- The metric pairing only depends on the base point through its value. -/
theorem SplitStaticLimit.inner_congr_point {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    {x x' : L.Limit} (h : x = x') (a b : 𝔼 4) :
    L.metric.inner x a b = L.metric.inner x' a b := by
  subst h
  rfl

/-- Each slice `Φ(·, s, v)` of the joint flow is differentiable on `{q > 0}`. -/
theorem RadialTranslationFlow.mdifferentiableAt_flow {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} {L : SplitStaticLimit k X y t} (F : RadialTranslationFlow L) (s : ℝ)
    (v : 𝔼 k) {x : L.Limit} (hx : 0 < L.radialPotential x) :
    MDifferentiableAt (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) x := by
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hG : ContMDiffAt ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) ∞
      (fun p : L.Limit × ℝ × 𝔼 k => F.flow p.1 p.2.1 p.2.2) (x, s, v) :=
    (F.flow_smooth _ hx).contMDiffAt
      ((hU.preimage continuous_fst).mem_nhds (show 0 < L.radialPotential x from hx))
  exact MDifferentiableAt.comp x (f := fun x' : L.Limit => (x', s, v))
    (hG.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

/-- **The link scaling child, closed over the time scaling and translation children**:
`Φ(·, s, v) = Φ(·, s, 0) ∘ Φ(·, 0, v)` on `{q > 0}`, and `Φ(·, 0, v)` preserves
`ker dq ∩ ker dy` since `q ∘ Φ(·, 0, v) = q` and `y ∘ Φ(·, 0, v) = y + v`. -/
theorem coneFlowLinkScaling_of_children {k : ℕ}
    (hA : ConeFlowTimeScalingStatement.{u} E k)
    (hB : ConeFlowTranslationIsometryStatement.{u} E k) :
    ConeFlowLinkScalingStatement.{u} E k := by
  intro X y t L hR F x hx s v u u' hu hyu hu' hyu'
  have hU : IsOpen {x : L.Limit | 0 < L.radialPotential x} :=
    isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hx₁ : 0 < L.radialPotential (F.flow x 0 v) := by
    rw [F.potential_flow x hx]
    simpa using hx
  have hev : (fun x' => F.flow x' s v) =ᶠ[𝓝 x]
      ((fun x'' => F.flow x'' s 0) ∘ fun x' => F.flow x' 0 v) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => by
      change F.flow x' s v = F.flow (F.flow x' 0 v) s 0
      rw [F.flow_add x' hx', zero_add, add_zero]
  have hd : ∀ w : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' s v) x w =
        mfderiv (𝓡 4) (𝓡 4) (fun x'' => F.flow x'' s 0) (F.flow x 0 v)
          (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 v) x w) := by
    intro w
    rw [hev.mfderiv_eq, mfderiv_comp x (F.mdifferentiableAt_flow s 0 hx₁)
      (F.mdifferentiableAt_flow 0 v hx)]
    rfl
  have hqd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (F.flow x 0 v) :=
    (L.radialPotential_contMDiff _).mdifferentiableAt (by simp)
  have hBq : ∀ w : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x w = 0 →
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (F.flow x 0 v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 v) x w) = 0 := by
    intro w hw
    have hev' : (L.radialPotential ∘ fun x' => F.flow x' 0 v) =ᶠ[𝓝 x] L.radialPotential :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => by
        change L.radialPotential (F.flow x' 0 v) = L.radialPotential x'
        rw [F.potential_flow x' hx']
        simp
    have h : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.radialPotential ∘ fun x' => F.flow x' 0 v) x =
        mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x := hev'.mfderiv_eq
    rw [mfderiv_comp x hqd (F.mdifferentiableAt_flow 0 v hx)] at h
    exact (congrArg (fun T => T w) h).trans hw
  have hBy : ∀ (w : TangentSpace (𝓡 4) x) (a : Fin k),
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x w = 0 →
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) (F.flow x 0 v)
        (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' 0 v) x w) = 0 := by
    intro w a hw
    have hyd : ∀ x' : L.Limit, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x' :=
      fun x' => ((L.coordinate_smooth a) x').mdifferentiableAt (by simp)
    have hev' : (L.coordinate a ∘ fun x' => F.flow x' 0 v) =ᶠ[𝓝 x]
        (L.coordinate a + fun _ => v a) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => by
        change L.coordinate a (F.flow x' 0 v) = L.coordinate a x' + v a
        rw [F.coordinate_flow x' hx']
    have hadd := ((hyd x).hasMFDerivAt.add (hasMFDerivAt_const (v a) x)).mfderiv
    have h : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a ∘ fun x' => F.flow x' 0 v) x =
        mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a + fun _ => v a) x := hev'.mfderiv_eq
    rw [mfderiv_comp x (hyd _) (F.mdifferentiableAt_flow 0 v hx), hadd] at h
    refine (congrArg (fun T => T w) h).trans ?_
    exact (add_zero _).trans hw
  have hAres := hA X y t L hR F (F.flow x 0 v) hx₁ s _ _ (hBq u hu)
    (fun a => hBy u a (hyu a)) (hBq u' hu') (fun a => hBy u' a (hyu' a))
  have hBres := hB X y t L F x hx v u u'
  have hp : F.flow x s v = F.flow (F.flow x 0 v) s 0 := by
    rw [F.flow_add x hx, zero_add, add_zero]
  rw [hd u, hd u']
  refine (L.inner_congr_point hp _ _).trans ?_
  rw [hAres, hBres]

/-- **The cone map is isometric in link charts, closed over the link scaling child.** -/
theorem coneFlowIsometry_of_linkScaling {k m : ℕ}
    (hS : ConeFlowLinkScalingStatement.{u} E k) : ConeFlowIsometryStatement.{u} E k m := by
  intro _ X y t L hR D F c hc z hz v w
  have hr : 0 < z.2.1 := hz.2.1
  rw [D.mfderiv_coneMap_chart F c hc z hz v, D.mfderiv_coneMap_chart F c hc z hz w]
  have hx₀ := D.radialPotential_incl_pos (c.symm z.1)
  have hq : L.radialPotential (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) =
      z.2.1 ^ 2 := D.radialPotential_coneMap F (c.symm z.1, z.2.1, z.2.2) hr
  have hexp : Real.exp (2 * Real.log z.2.1) = z.2.1 ^ 2 := by
    rw [show (2 : ℝ) * Real.log z.2.1 = ((2 : ℕ) : ℝ) * Real.log z.2.1 by norm_num,
      Real.exp_nat_mul, Real.exp_log hr]
  obtain ⟨hXq, hXy⟩ := D.flow_incl_ker F (c.symm z.1) (Real.log z.2.1) z.2.2
    (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
  obtain ⟨hYq, hYy⟩ := D.flow_incl_ker F (c.symm z.1) (Real.log z.2.1) z.2.2
    (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1)
  obtain ⟨hvq, hvy⟩ := D.incl_ker (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
  obtain ⟨hwq, hwy⟩ := D.incl_ker (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1)
  have hlink := hS X y t L hR F _ hx₀ (Real.log z.2.1) z.2.2 _ _ hvq hvy hwq hwy
  rw [← D.linkMetric_inner, hexp] at hlink
  have key := inner_add_add L
    (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2)
    (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2) (D.incl (c.symm z.1))
      (mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)))
    (L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) (z.2.1⁻¹ * v.2.1)
      v.2.2)
    (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2) (D.incl (c.symm z.1))
      (mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1)))
    (L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) (z.2.1⁻¹ * w.2.1)
      w.2.2)
  have t2 : L.metric.inner (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2)
      (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2) (D.incl (c.symm z.1))
        (mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)))
      (L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) (z.2.1⁻¹ * w.2.1)
        w.2.2) = 0 := by
    rw [L.inner_coneNormal_right, hXq]
    simp [hXy]
  have t3 : L.metric.inner (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2)
      (L.coneNormal (F.flow (D.incl (c.symm z.1)) (Real.log z.2.1) z.2.2) (z.2.1⁻¹ * v.2.1)
        v.2.2)
      (mfderiv (𝓡 4) (𝓡 4) (fun x' => F.flow x' (Real.log z.2.1) z.2.2) (D.incl (c.symm z.1))
        (mfderiv (𝓡 m) (𝓡 4) D.incl (c.symm z.1) (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1))) =
      0 := by
    rw [L.metric.symm, L.inner_coneNormal_right, hYq]
    simp [hYy]
  rw [hlink, t2, t3, L.inner_coneNormal_coneNormal hR, hq] at key
  refine key.trans ?_
  field_simp
  ring

/-- **The cone map is isometric in link charts, closed over the time scaling and
translation isometry children.** -/
theorem coneFlowIsometry_of_children {k m : ℕ}
    (hA : ConeFlowTimeScalingStatement.{u} E k)
    (hB : ConeFlowTranslationIsometryStatement.{u} E k) :
    ConeFlowIsometryStatement.{u} E k m :=
  coneFlowIsometry_of_linkScaling (coneFlowLinkScaling_of_children hA hB)

end RicciFlow.Bamler.Structure
