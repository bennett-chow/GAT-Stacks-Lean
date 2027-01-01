/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.LocalCircleLift
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import DifferentialGeometry.Geometry.Operator.Restriction

/-!
# Parallelism of a continuous real lift of two damped heat modes

On a time strip, remove the common scalar heat damping, construct a smooth
angular phase on each product neighborhood, and apply the evolving Bochner
identity on the restricted Ricci flow. Agreement on the prescribed slice
gives the Hessian and energy of the original real lift.
-/
noncomputable section
open Set Filter Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem undamped_mode {g : ℝ → SmoothRiemannianMetric I M}
    {U : Set ℝ} (hU : IsOpen U) {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ))
    (hpde : ∀ t ∈ U, ∀ x, HasDerivAt (fun s => w s x)
      (laplacian (LeviCivita (g t)) (g t) (w t) x) t) (K a : ℝ) :
    let C := fun t x => Real.exp (K*(t-a))*w t x
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry C) (U ×ˢ univ) ∧
      ∀ t ∈ U, ∀ x, HasDerivAt (fun s => C s x)
        (laplacian (LeviCivita (g t)) (g t) (C t) x + K*C t x) t := by
  let A := fun s : ℝ => Real.exp (K*(s-a))
  have hA : ContDiff ℝ ∞ A := Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨(hA.contMDiff.comp contMDiff_fst).contMDiffOn.mul hw,?_⟩
  intro t ht x
  have hs : ContMDiff I 𝓘(ℝ) ∞ (w t) := fun y =>
    (hw.contMDiffAt (x := (t,y)) ((hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ y⟩)).comp y
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hL := laplacian_const_smul (LeviCivita (g t)) (g t) (A t)
    (hs.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt (g t) (hs x)).mdifferentiableAt (by simp))
  have hd : HasDerivAt A (A t*K) t := by
    convert ((((hasDerivAt_id t).sub_const a).const_mul K).exp) using 1 <;> simp [A]
  apply (hd.mul (hpde t ht x)).congr_deriv
  change A t*K*w t x + A t*_ = laplacian _ _ (A t • w t) x + K*(A t*w t x)
  rw [hL]
  ring

private theorem rescaled_modulus {K a r c s : ℝ} (h : c ^ 2 + s ^ 2 = Real.exp (-2 * K * (r - a))) :
    (Real.exp (K*(r-a))*c)^2 + (Real.exp (K*(r-a))*s)^2 = 1 := by
  rw [show (Real.exp (K*(r-a))*c)^2 + (Real.exp (K*(r-a))*s)^2 =
      Real.exp (K*(r-a))*Real.exp (K*(r-a))*(c^2+s^2) by ring,h,
    ← Real.exp_add,← Real.exp_add,show K*(r-a)+(K*(r-a)) + -2*K*(r-a) = 0 by ring,Real.exp_zero]

/-- A continuous real phase on a time slice is smooth, with constant gradient
energy and zero Hessian, when its two damped components extend as heat modes. -/
theorem parallel_lift_of_heat_modes {J U : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : IsRicciFlowOn g J) (hU : IsOpen U) (hUJ : U ⊆ interior J) (K a : ℝ)
    {c s : ℝ → M → ℝ}
    (hc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry c) (U ×ˢ univ))
    (hs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry s) (U ×ˢ univ))
    (hc' : ∀ t ∈ U, ∀ x, HasDerivAt (fun r => c r x)
      (laplacian (LeviCivita (g t)) (g t) (c t) x) t)
    (hs' : ∀ t ∈ U, ∀ x, HasDerivAt (fun r => s r x)
      (laplacian (LeviCivita (g t)) (g t) (s t) x) t)
    (hmod : ∀ r ∈ U, ∀ x, (c r x) ^ 2 + (s r x) ^ 2 = Real.exp (-2 * K * (r - a)))
    {t : ℝ} (ht : t ∈ U) {f : M → ℝ} (hf : Continuous f)
    (hC : ∀ y, Real.cos (f y) = Real.exp (K * (t - a)) * c t y)
    (hS : ∀ y, Real.sin (f y) = Real.exp (K * (t - a)) * s t y) :
    ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x, normGradSqFun (g t) f x = K ∧
      ∀ v w : TangentSpace I x, hessFun (g t) f x v w = 0 := by
  let C := fun r y => Real.exp (K*(r-a))*c r y
  let S := fun r y => Real.exp (K*(r-a))*s r y
  obtain ⟨hcs,hcp⟩ := undamped_mode hU hc hc' K a
  obtain ⟨hss,hsp⟩ := undamped_mode hU hs hs' K a
  have hloc (x : M) := exists_local_smooth_circle_lift hU hcs hss
    (fun r hr y => rescaled_modulus (hmod r hr y)) ht x hf.continuousAt hC hS
  have hsm : ContMDiff I 𝓘(ℝ) ∞ f := by
    intro x
    obtain ⟨V,O,u,hV,htV,_,hx,heq,hu,_⟩ := hloc x
    have hslice : ContMDiffAt I 𝓘(ℝ) ∞ (u t) x :=
      (hu.contMDiffAt (x := (t,x)) ((hV.prod O.isOpen).mem_nhds ⟨htV,hx⟩)).comp x
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact hslice.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (O.isOpen.mem_nhds hx)).symm
  refine ⟨hsm,?_⟩
  intro p
  obtain ⟨V,O,u,hV,htV,hVU,hp,heq,hu,hcircle⟩ := hloc p
  let G := fun r => (g r).restrictOpen O
  let u' := fun r (z : O) => u r z.val
  have hu' : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u') (V ×ˢ univ) := by
    let hval := contMDiff_subtype_val (I := I) (U := O) (n := ∞)
    exact hu.comp (contMDiff_fst.prodMk (hval.comp contMDiff_snd)).contMDiffOn
      (fun y hy => ⟨hy.1,y.2.property⟩)
  have hrestrict (w : ℝ → M → ℝ) (φ : ℝ → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ))
      (hwp : ∀ r ∈ U, ∀ y, HasDerivAt (fun v => w v y)
        (laplacian (LeviCivita (g r)) (g r) (w r) y + K*w r y) r)
      (hwφ : ∀ r ∈ V, ∀ y ∈ O, φ (u r y) = w r y)
      (r : ℝ) (hr : r ∈ V) (z : O) : HasDerivAt (fun v => φ (u' v z))
        (laplacian (LeviCivita (G r)) (G r) (fun y => φ (u' r y)) z + K*φ (u' r z)) r := by
    have hfs : ContMDiff I 𝓘(ℝ) ∞ (w r) := fun y =>
      (hw.contMDiffAt (x := (r,y)) ((hU.prod isOpen_univ).mem_nhds ⟨hVU hr,mem_univ y⟩)).comp y
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hfe : (fun y => φ (u' r y)) = fun y : O => w r y.val := funext fun y => hwφ r hr _ y.2
    have htime : (fun v => φ (u' v z)) =ᶠ[𝓝 r] fun v => w v z.val := by
      filter_upwards [hV.mem_nhds hr] with v hv
      exact hwφ v hv _ z.property
    rw [hfe,hwφ r hr _ z.property,laplacian_restrictOpen _ _ _ hfs]
    exact (hwp r (hVU hr) z.val).congr_of_eventuallyEq htime
  have h := parallel_phase_of_circle_equations (hg.restrictOpen O) hV (hVU.trans hUJ) hu'
    (hrestrict C Real.cos hcs hcp (fun r hr y hy => (hcircle r hr y hy).1))
    (hrestrict S Real.sin hss hsp (fun r hr y hy => (hcircle r hr y hy).2)) htV (⟨p,hp⟩ : O)
  have hep : u' t = fun y : O => f y.val := funext fun y => heq y.property
  rw [hep] at h
  let z : O := ⟨p,hp⟩
  have hgr := gradFun_restrictOpen (g t) O f z (hsm.mdifferentiable (by simp) p)
  rw [mfderiv_subtype_val_apply] at hgr
  constructor
  · have he := h.1
    change (g t).inner p (gradFun ((g t).restrictOpen O) (fun y : O => f y.val) z)
      (gradFun ((g t).restrictOpen O) (fun y : O => f y.val) z) = K at he
    rwa [hgr] at he
  · intro v w
    have he := (hessFun_restrictOpen_of_contMDiff (g t) O f hsm z v w).symm.trans (h.2 v w)
    rw [mfderiv_subtype_val_apply (I := I) O z v,mfderiv_subtype_val_apply (I := I) O z w] at he
    exact he

end BryantBlueprint.SphericalEnd
