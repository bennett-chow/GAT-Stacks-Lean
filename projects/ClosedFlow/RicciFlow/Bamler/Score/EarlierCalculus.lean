/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Laplacian.ParameterDerivative
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
/-! # Actual earlier-time equations for frozen later-pole scores

Conditional on the same explicit K and hK. The numerator is the actual later
pole derivative, not an independent solution. Its adjoint equation is proved
by differentiating the kernel equation and commuting the fixed metric
Laplacian. The quotient law has the physical earlier-time sign. Ordinary
PDE derivatives are interior; joint score regularity includes the initial
outer endpoint using only the existing kernel local-extension contract.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open MeasureTheory DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual frozen later-pole derivative of the same kernel, as a function of earlier variables. -/
def kernelSourceDerivative (K : KernelFunction M) (t : ℝ) (x : M)
    (v : TangentSpace I x) (s : ℝ) (y : M) : ℝ :=
  mvfderiv I (fun z => K z t y s) x v

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (htb : t ≤ b)
include hK htb

omit [I.Boundaryless] in
private theorem source_sample_contMDiffOn :
    ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => K q.2 t q.1.2 q.1.1)
      ((Ioo a t ×ˢ univ) ×ˢ univ) :=
  hK.smooth.contMDiffOn.comp
    ((contMDiffOn_const.prodMk contMDiffOn_snd).prodMk contMDiffOn_fst)
    (fun _ hq => ⟨hq.1.1.1.le, hq.1.1.2, htb⟩)

omit [I.Boundaryless] in
/-- The actual numerator is smooth jointly in earlier time and sample. -/
theorem kernelSourceDerivative_contMDiffOn (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (kernelSourceDerivative K t x v)) (Ioo a t ×ˢ univ) := by
  intro p hp
  have hk : ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q z => K z t q.2 q.1)) (p, x) :=
    (source_sample_contMDiffOn hK htb).contMDiffAt
    (((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨hp,mem_univ x⟩)
  have hh := hk.tangentMap_const_apply x v (m := ∞) (by simp)
  have ht := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ)) (n := ∞)).contMDiffAt
    |>.comp p hh
  have hc := contDiff_snd.contMDiff.contMDiffAt.comp p ht
  convert! hc.contMDiffWithinAt using 1

omit [I.Boundaryless] in
/-- The actual score is jointly smooth at all positive interior earlier times. -/
theorem kernelScore_earlier_contMDiffOn (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => kernelScore K t p.1 x v p.2) (Ioo a t ×ˢ univ) := by
  intro p hp
  have hk : ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q z => K z t q.2 q.1)) (p, x) :=
    (source_sample_contMDiffOn hK htb).contMDiffAt
    (((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨hp,mem_univ x⟩)
  have hl : ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q z => Real.log (K z t q.2 q.1))) (p,x) :=
    (Real.contDiffAt_log.mpr (hK.positive p.1 t hp.1.1.le hp.1.2 htb x p.2).ne').comp_contMDiffAt
      (f := Function.uncurry (fun (q : ℝ × M) z => K z t q.2 q.1)) hk
  have hh := hl.tangentMap_const_apply x v (m := ∞) (by simp)
  have ht := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ)) (n := ∞)).contMDiffAt
    |>.comp p hh
  have hc := contDiff_snd.contMDiff.contMDiffAt.comp p ht
  convert! hc.contMDiffWithinAt using 1

omit [I.Boundaryless] in
/-- The actual source derivative is exactly kernel density times logarithmic score. -/
theorem kernelSourceDerivative_eq_mul_score (has : a ≤ s) (hst : s < t)
    (x : M) (v : TangentSpace I x) (y : M) :
    kernelSourceDerivative K t x v s y = K x t y s * kernelScore K t s x v y := by
  have hk : MDifferentiableAt I 𝓘(ℝ) (fun z => K z t y s) x :=
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x
  have he : kernelScore K t s x v y =
      (g t).inner x (gradientFun (g t) (fun z => Real.log (K z t y s)) x) v := by
    rw [inner_gradientFun, mvfderiv_real_eq_mfderiv]
    rfl
  rw [he, gradientFun_log (g t) hk (hK.positive s t has hst htb x y)]
  simp only [map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  unfold kernelSourceDerivative
  field_simp [(hK.positive s t has hst htb x y).ne']

/-- Differentiating the actual adjoint kernel equation in the fixed later pole.
The metric and volume-rate coefficients are independent of that pole. -/
theorem kernelSourceDerivative_adjoint (hs : s ∈ Ioo a t)
    (x : M) (v : TangentSpace I x) (y : M) :
    HasDerivAt (fun r => kernelSourceDerivative K t x v r y)
      (-laplacian (LeviCivita (g s)) (g s) (kernelSourceDerivative K t x v s) y -
        (1/2) * traceTimeDerivMetric I g s y * kernelSourceDerivative K t x v s y) s := by
  have hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => K p.2 t y p.1) (Ioo a t ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      ((contMDiffOn_const.prodMk contMDiffOn_snd).prodMk
        (contMDiffOn_fst.prodMk contMDiffOn_const))
      (fun p hp => ⟨hp.1.1.le,hp.1.2,htb⟩)
  have hd := hasDerivAt_mvfderiv_time_of_contMDiffOn (F := fun r z => K z t y r) isOpen_Ioo hs
    (hk.of_le (by simp)) (BoundarylessManifold.isInteriorPoint (I := I)) v
  have he : (fun z => deriv (fun r => K z t y r) s) = fun z =>
      -laplacian (LeviCivita (g s)) (g s) (fun u => K z t u s) y -
        (1/2) * traceTimeDerivMetric I g s y * K z t y s :=
    funext (fun z => (hK.adjoint_hasDerivAt hs htb z y).deriv)
  rw [he] at hd
  have hsp := hK.smooth.contMDiff_spatial hs.1.le hs.2 htb
  have hLs : ContMDiffOn (I.prod I) 𝓘(ℝ) ∞
      (fun p : M × M => laplacian (LeviCivita (g s)) (g s) (fun u => K p.1 t u s) p.2) univ :=
    contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := I)
      (f := fun z u => K z t u s) (g s) isOpen_univ hsp.contMDiffOn
  have hL : MDifferentiableAt I 𝓘(ℝ)
      (fun z => laplacian (LeviCivita (g s)) (g s) (fun u => K z t u s) y) x := by
    have hh : ContMDiffAt (I.prod I) 𝓘(ℝ) ∞
        (fun p : M × M => laplacian (LeviCivita (g s)) (g s) (fun u => K p.1 t u s) p.2)
        (x,y) := (hLs (x,y) (mem_univ _)).contMDiffAt (by simp)
    have harg : ContMDiffAt I (I.prod I) ∞ (fun z : M => (z,y)) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hn := hh.comp x harg
    exact hn.mdifferentiableAt (by simp)
  have hkd : MDifferentiableAt I 𝓘(ℝ) (fun z => K z t y s) x :=
    (hsp.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x
  have hc : MDifferentiableAt I 𝓘(ℝ)
      (fun _ : M => (1/2 : ℝ) * traceTimeDerivMetric I g s y) x := mdifferentiableAt_const
  apply hd.congr_deriv
  have hsub := mvfderiv_fun_sub hL.neg (hc.mul hkd)
  simp only [Pi.neg_apply, Pi.mul_apply] at hsub
  rw [hsub]
  rw [Pi.mul_def, mvfderiv_fun_mul hc hkd, mvfderiv_neg]
  simp only [mvfderiv_const, zero_apply, mul_zero, add_zero,
    sub_apply, neg_apply,
    add_apply, smul_apply, smul_eq_mul]
  change -mvfderiv I (fun z => laplacian (LeviCivita (g s)) (g s)
    (fun u => K z t u s) y) x v - _ = _
  rw [laplacian_parameter_mvfderiv (g s) (fun z u => K z t u s) hsp x v y]
  rfl
/-- The actual logarithmic score obeys the quotient adjoint equation at interior earlier times. -/
theorem kernelScore_earlier_hasDerivAt (hs : s ∈ Ioo a t)
    (x : M) (v : TangentSpace I x) (y : M) :
    HasDerivAt (fun r => kernelScore K t r x v y)
      (-laplacian (LeviCivita (g s)) (g s) (kernelScore K t s x v) y -
        2 * (g s).inner y (gradientFun (g s) (fun z => Real.log (K x t z s)) y)
          (gradientFun (g s) (kernelScore K t s x v) y)) s := by
  have hQ := kernelScore_earlier_contMDiffOn hK htb x v
  have hqs := kernelScore_contMDiff hK hs.1.le hs.2 htb x v
  have hus : ContMDiff I 𝓘(ℝ) ∞ (fun z => K x t z s) :=
    (hK.smooth.contMDiff_spatial hs.1.le hs.2 htb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hqt : DifferentiableAt ℝ (fun r => kernelScore K t r x v y) s := by
    have hh := hQ.contMDiffAt (x := (s,y)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs,mem_univ y⟩)
    have ha : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun r : ℝ => (r,y)) s :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hz := hh.comp s ha
    exact hz.contDiffAt.differentiableAt (by simp)
  have hprod := (hK.adjoint_hasDerivAt hs htb x y).mul hqt.hasDerivAt
  have he : (fun r => K x t y r * kernelScore K t r x v y) =ᶠ[𝓝 s]
      (fun r => kernelSourceDerivative K t x v r y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (kernelSourceDerivative_eq_mul_score hK htb hr.1.le hr.2 x v y).symm
  have hid := (hprod.congr_of_eventuallyEq he.symm).unique
    (kernelSourceDerivative_adjoint hK htb hs x v y)
  have hgu := gradientFun_smooth (g s) hus
  have hgq := gradientFun_smooth (g s) hqs
  have hLap := laplacian_mul (LeviCivita (g s)) (g s)
    (hus.mdifferentiable (by simp)) (hqs.mdifferentiable (by simp))
    (hgu.mdifferentiable (by simp) y) (hgq.mdifferentiable (by simp) y)
    ((hus.smul_section hgq).mdifferentiable (by simp) y)
    ((hqs.smul_section hgu).mdifferentiable (by simp) y)
  have hv : kernelSourceDerivative K t x v s =
      fun z => K x t z s * kernelScore K t s x v z :=
    funext (kernelSourceDerivative_eq_mul_score hK htb hs.1.le hs.2 x v)
  rw [hv] at hid
  rw [hLap] at hid
  apply hqt.hasDerivAt.congr_deriv
  rw [gradientFun_log (g s) (hus.mdifferentiable (by simp) y)
    (hK.positive s t hs.1.le hs.2 htb x y)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  apply (mul_left_cancel₀ (hK.positive s t hs.1.le hs.2 htb x y).ne')
  field_simp [(hK.positive s t hs.1.le hs.2 htb x y).ne']
  nlinarith [hid]

omit [I.Boundaryless] in
/-- Earlier-time score regularity includes the physical initial endpoint.
Only the kernel contract's local extension is used; no values outside the slab are constrained. -/
theorem kernelScore_earlier_contMDiffOn_Ico (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => kernelScore K t p.1 x v p.2) (Ico a t ×ˢ univ) := by
  intro p hp
  obtain ⟨U,hU,F,hF,heq⟩ := hK.smooth ((t,x),p) ⟨hp.1.1,hp.1.2,htb⟩
  let A : (ℝ × M) × M → (ℝ × M) × (ℝ × M) := fun z => ((t,z.2),z.1)
  have hA : ContMDiff ((𝓘(ℝ).prod I).prod I) ((𝓘(ℝ).prod I).prod (𝓘(ℝ).prod I)) ∞ A :=
    (contMDiff_const.prodMk contMDiff_snd).prodMk contMDiff_fst
  have hFu : ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q z => F ((t,z),q))) (p,x) :=
    (hF.contMDiffAt hU).comp (p,x) hA.contMDiffAt
  have hval : F ((t,x),p) = K x t p.2 p.1 :=
    heq ⟨mem_of_mem_nhds hU, ⟨hp.1.1,hp.1.2,htb⟩⟩
  have hlog : ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q z => Real.log (F ((t,z),q)))) (p,x) :=
    (Real.contDiffAt_log.mpr (show F ((t,x),p) ≠ 0 by
      rw [hval]; exact (hK.positive p.1 t hp.1.1 hp.1.2 htb x p.2).ne')).comp_contMDiffAt
      (f := Function.uncurry (fun (q : ℝ × M) z => F ((t,z),q))) hFu
  have hh := hlog.tangentMap_const_apply x v (m := ∞) (by simp)
  have ht := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ)) (n := ∞)).contMDiffAt
    |>.comp p hh
  have hc : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q => mvfderiv I (fun z => Real.log (F ((t,z),q))) x v) p := by
    convert! (contDiff_snd.contMDiff.contMDiffAt.comp p ht) using 1
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hA.continuous.continuousAt hU)
  apply hc.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with q hqV hq
  have he : (fun z => Real.log (K z t q.2 q.1)) =ᶠ[𝓝 x]
      (fun z => Real.log (F ((t,z),q))) := by
    filter_upwards [hW] with z hz
    have heU : ((t,z),q) ∈ U := hVW (show (q,z) ∈ V ×ˢ W from ⟨hqV,hz⟩)
    exact congrArg Real.log (heq (x := ((t,z),q)) ⟨heU, ⟨hq.1.1,hq.1.2,htb⟩⟩).symm
  have hd := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
  have hv := congrArg (fun L => L v) hd
  simpa only [kernelScore, manifoldDensityScore, mvfderiv_real_eq_mfderiv,
    ContinuousLinearMap.comp_apply, tangentSpaceCast, NormedSpace.fromTangentSpace,
    tangentSpaceCastModel, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk] using! hv

end RicciFlow.Bamler.Score
