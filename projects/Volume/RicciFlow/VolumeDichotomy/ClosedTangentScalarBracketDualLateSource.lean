/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketLateRows
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketLateGradientRows
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGreenTime
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualLateGradientRows
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEnergy

/-! # Vanishing of the actual scalar source against the true terminal dual

The exact same-kernel multiplier identity retains its additional gradient
term. The two original post-Green costs and the derived dual-gradient cost
all vanish on the given original rows. No source L1 Duhamel claim is made.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem abs_moving_product_integral_le {X : Type*} [MeasurableSpace X]
    (ν : ℝ → Measure X) (e v : ℝ → X → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hc : IntervalIntegrable (fun t => ∫ x, |e t x| * |v t x| ∂ν t) volume c d) :
    |∫ t in c..d, ∫ x, e t x*v t x ∂ν t| ≤ ∫ t in c..d, ∫ x, |e t x| * |v t x| ∂ν t := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t => ∫ x, e t x*v t x ∂ν t) hcd
    (Eventually.of_forall fun t _ => by
      simpa only [Real.norm_eq_abs,abs_mul] using
        MeasureTheory.norm_integral_le_integral_norm (μ := ν t) (fun x => e t x*v t x)) hc
  simpa only [Real.norm_eq_abs] using hb

private theorem abs_bounded_moving_multiplier_integral_le
    {X : Type*} [MeasurableSpace X] (ν : ℝ → Measure X) (e v G : ℝ → X → ℝ)
    {c d A : ℝ} (hcd : c ≤ d) (hamp : ∀ t ∈ Icc c d, ∀ x, |v t x| ≤ A)
    (hspace : ∀ t ∈ Icc c d, Integrable (fun x => |e t x| * |G t x|) (ν t))
    (hc : IntervalIntegrable (fun t => ∫ x, |e t x| * |G t x| ∂ν t) volume c d) :
    |∫ t in c..d, ∫ x, (e t x*v t x)*G t x ∂ν t| ≤
      A*(∫ t in c..d, ∫ x, |e t x| * |G t x| ∂ν t) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t => ∫ x, (e t x*v t x)*G t x ∂ν t) hcd
    (Eventually.of_forall fun t ht => by
      have hts : t ∈ Icc c d := ⟨ht.1.le,ht.2⟩
      have hs := MeasureTheory.norm_integral_le_of_norm_le
        (f := fun x => (e t x*v t x)*G t x) ((hspace t hts).const_mul A)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_mul,abs_mul]
          have hh := mul_le_mul_of_nonneg_right (hamp t hts x)
            (mul_nonneg (abs_nonneg (e t x)) (abs_nonneg (G t x)))
          nlinarith only [hh])
      simpa only [integral_const_mul] using hs) (hc.const_mul A)
  simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul] using hb

/-- The scalar-source gradient pairing against every literal terminal dual
vanishes on each fixed negative band of the original presenting rows.
The dual moment is derived, with no varying-pole entropy floor or assumed
source-gradient norm. The actual signed spacetime integral is retained. -/
theorem scalar_source_doob_dual_pairing_abs_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d C A C₁ : ℝ} (hcd : c < d) (hd : d < 0) (hC : 0 ≤ C)
    (ψ : ℕ → N → ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i))
    (hamp : ∀ i x, |ψ i x| ≤ A)
    (hterminal : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i d) (ψ i) x ≤ C₁)
    (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc c d ×ˢ univ))
    (hheat : ∀ᶠ i in atTop, ∀ t ∈ Ioo c d, ∀ x,
      HasDerivAt (fun r => u i r x) (sliceLaplacian (P.metric i) t (u i t) x) t)
    (hgrad : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let v i := closedTangentDoobDualTest (P.metric i) (K i) 0 (P.pole i) d (ψ i)
    let f i t := kernelPotential (P.metric i) (K i) t 0 (P.pole i)
    let w i t x := perelmanDifferentialBracket (P.metric i t) (0-t) (f i t) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let e i t x := P.unitNashAnchor i-w i t x
    let R i t := ∫ x, v i t x*(P.metric i t).inner x (gradientFun (P.metric i t) (e i t) x)
      (gradientFun (P.metric i t) (u i t) x) ∂ν i t
    (∀ᶠ i in atTop, IntervalIntegrable (R i) volume c d) ∧
      Tendsto (fun i => |∫ t in c..d, R i t|) atTop (𝓝 0) := by
  intro K v f w ν e R
  let G i t x := (P.metric i t).inner x (gradientFun (P.metric i t) (f i t) x)
    (gradientFun (P.metric i t) (u i t) x)
  let D i t := sliceLaplacian (P.metric i) t (u i t)
  let H i t x := (P.metric i t).inner x (gradientFun (P.metric i t) (v i t) x)
    (gradientFun (P.metric i t) (u i t) x)
  let CH i := ∫ t in c..d, ∫ x, |e i t x| * |H i t x| ∂ν i t
  let CG i := ∫ t in c..d, ∫ x, |e i t x| * |G i t x| ∂ν i t
  let CD i := ∫ t in c..d, ∫ x, |e i t x| * |D i t x| ∂ν i t
  have hg := P.scalar_defect_gradient_pairing_cost_tendsto_zero hε hgood hcd hd hC u hu hheat hgrad
  have hl := P.scalar_defect_laplacian_cost_tendsto_zero hε hgood hcd hd hC u hu hheat hgrad
  have hh := P.scalar_defect_doob_dual_gradient_cost_tendsto_zero hε hgood hcd hd hC
    ψ hψ hamp hterminal u hu hheat hgrad
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hbounds : ∀ᶠ i in atTop,
      IntervalIntegrable (R i) volume c d ∧ |∫ t in c..d, R i t| ≤ A*(CG i+CD i)+CH i := by
    filter_upwards [hg.1,hl.1,hh.1,hu,hψ,hdepth.eventually (eventually_gt_atTop (-c))]
      with i hgi hli hhi hui hψi hdepth
    let q := -((P.depth i : ℝ)+1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqc : q ≤ c := by dsimp only [q]; linarith only [hdepth]
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hmetric := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have he : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry (e i))
        (Icc c d ×ˢ univ) := contMDiffOn_const.sub
      (kernelPotential_bracket_contMDiffOn_closed_band hK hmetric hqc hd le_rfl (P.pole i))
    have hv := closedTangent_doob_dual_joint_smooth hK hmetric hqc hcd hd le_rfl
      (P.pole i) hψi
    have hvbound (t : ℝ) (ht : t ∈ Icc c d) (x : N) : |v i t x| ≤ A :=
      closedTangent_doob_dual_abs_le hK (hqc.trans ht.1) ht.2 hd le_rfl (P.pole i)
        hψi.continuous (hamp i) x
    have hi := closedTangent_source_defect_weighted_green_multiplier_time hK hmetric hqc
      hcd.le hd le_rfl (P.pole i) (e i) (u i) (v i) he hui hv
    have hGi : IntervalIntegrable (fun t => ∫ x, |e i t x| * |G i t x| ∂ν i t) volume c d :=
      IntegrableOn.intervalIntegrable (by
        simpa only [uIcc_of_le hcd.le,e,G,f,w,ν,K] using hgi.2)
    have hDi : IntervalIntegrable (fun t => ∫ x, |e i t x| * |D i t x| ∂ν i t) volume c d :=
      IntegrableOn.intervalIntegrable (by
        simpa only [uIcc_of_le hcd.le,e,D,f,w,ν,K] using hli.2)
    have hHi : IntervalIntegrable (fun t => ∫ x, |e i t x| * |H i t x| ∂ν i t) volume c d :=
      IntegrableOn.intervalIntegrable (by
        simpa only [uIcc_of_le hcd.le,e,H,v,f,w,ν,K] using hhi.2)
    have hG := abs_bounded_moving_multiplier_integral_le (ν i) (e i) (v i) (G i) hcd.le
      hvbound (by simpa only [e,G,f,w,ν,K] using hgi.1) hGi
    have hD := abs_bounded_moving_multiplier_integral_le (ν i) (e i) (v i) (D i) hcd.le
      hvbound (by simpa only [e,D,f,w,ν,K] using hli.1) hDi
    have hH := abs_moving_product_integral_le (ν i) (e i) (H i) hcd.le hHi
    refine ⟨hi.1,?_⟩
    rw [hi.2.2.2.2]
    have triangle (x y z : ℝ) : |x-y-z| ≤ |x|+|y|+|z| := by
      have h₁ : |x-y-z| ≤ |x-y|+|z| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (x-y) 0 z
      have h₂ : |x-y| ≤ |x|+|y| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
      linarith only [h₁,h₂]
    apply (triangle _ _ _).trans
    have hb := add_le_add (add_le_add hG hD) hH
    convert hb using 1
    ring
  have hlim : Tendsto (fun i => A*(CG i+CD i)+CH i) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using ((hg.2.add hl.2).const_mul A).add hh.2
  refine ⟨hbounds.mono (fun _ h => h.1),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) (hbounds.mono fun _ h => h.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
