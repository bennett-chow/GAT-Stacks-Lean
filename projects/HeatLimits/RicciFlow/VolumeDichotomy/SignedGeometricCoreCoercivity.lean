/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain
import RicciFlow.VolumeDichotomy.SignedRotationEveryGerm
import RicciFlow.VolumeDichotomy.SignedCoreParameterChoice
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor
import RicciFlow.VolumeDichotomy.SignedUniformTopDomain
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # The dissipative polynomial on the actual intrinsic ratio band -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One choice of k/N, A/N and α absorbs the physical first-order residual on
every remote inner band. The four-direction rotation, defect, gradients and
spectral functions in the inequality are the ones in the actual core operator.
This is the pointwise algebra after reserving the two divergence contributions. -/
theorem original_signed_core_coercive_on_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K₁ K₂ α c₁ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < α ∧ 0 < c₁ ∧ ∀ᶠ N : ℝ in atTop,
      let δ := 1/(Real.sqrt N)^3
      let k := K₁*N
      let A := K₂*N
      ∃ F D : ℝ, 11 ≤ F ∧ 0 < D ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let w := fun y => μ y 0
        let b := fun y => μ y 1+μ y 2
        let c := μ x 2-μ x 1
        b x/w x ≤ 4*δ →
        ∀ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
          (G : PotentialSynchronousFrameAt g f x (fun i => v i.succ)),
          pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal (μ x) →
          ∀ u : Fin 3 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ j, u j x = if j = 0 then 1 else 0) →
          let n := topCoefficientsField G.horizontal u
          let H := horizontalHodgeSectionalMatrix g G.horizontal
          (∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1 ∧ g.inner y (n y) (G.normal y) = 0 ∧
            H y *ᵥ (fun j => u j y) =
              Matrix.trace (H y * topLineProjection (H y)) • (fun j => u j y)) →
          let e := signedDifferentiationFrame g hdim x
          let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
            (metricCov g (fun y => n y) x (e i x)))
          let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
            (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (e i x))^2/(w x-μ x j)
          let Z := gradFun g b x-(b x/w x) • gradFun g w x
          let Y := Real.sqrt (g.inner x Z Z)
          let mixed := g.inner x (gradFun g w x) (gradFun g b x)
          signedCorePolynomial (w x) (b x) c K N A α mixed (g.inner x Z Z) +
            (4*(w x)^2-k*b x/w x)*b x-4*mixed +
            C*(X^2+(1+k)*X*Y+|b x| *X+|b x| *Y+(b x)^2+c) ≤
            -c₁*(k*(b x)^2+A*Y^2+N*X^2+α*c)+D*(signedBandError (f x))^2 := by
  obtain ⟨m,Fw,hm,_,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨γ,δ₁,hγ,hδ₁,hgap⟩ := original_inner_ratio_top_domain_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨_,δ₂,_,hδ₂,hsmall⟩ := original_signed_active_ratio_reaction_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨Fr,B,hFr,hB,hrot⟩ := original_signed_rotation_for_every_principal_germ_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hγ
  obtain ⟨K₁,K₂,α,c₁,N₀,h₁,h₂,hα,hc,hN₀,hnum⟩ :=
    signed_core_parameters_after_divergence hC hm (show (0:ℝ) < 5 by norm_num) hγ
  refine ⟨K₁,K₂,α,c₁,h₁,h₂,hα,hc,?_⟩
  have hρ : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hdlim : Tendsto (fun N : ℝ => 1/(Real.sqrt N)^3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρ.pow 3
  have ht : 0 < min (1/20:ℝ) (min δ₁ δ₂) := lt_min (by norm_num) (lt_min hδ₁ hδ₂)
  filter_upwards [eventually_ge_atTop N₀,hdlim.eventually (gt_mem_nhds ht),
    hρ.eventually (gt_mem_nhds (show 0 < 1/(20*K₂) by positivity))] with N hN hd hr
  intro δ k A
  have hp := zero_lt_one.trans_le (hN₀.trans hN)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hds := hd.le.trans (min_le_right _ _)
  obtain ⟨Fg,_,hg⟩ := hgap δ ⟨hδ,hds.trans (min_le_left _ _)⟩
  obtain ⟨Fs,_,hs⟩ := hsmall δ ⟨hδ,hds.trans (min_le_right _ _)⟩
  refine ⟨max (max Fw Fr) (max Fg Fs),N*B,
    hFr.trans ((le_max_right _ _).trans (le_max_left _ _)),by positivity,?_⟩
  intro x hfx hS μ w b c hratio v G hdg u hu n H hue e X K Z Y mixed
  obtain ⟨hl,hr'⟩ := max_le_iff.mp hfx
  obtain ⟨hFw,hFr'⟩ := max_le_iff.mp hl
  obtain ⟨hFg,hFs⟩ := max_le_iff.mp hr'
  obtain ⟨_,_,hw,hcap,_⟩ := hfloor x hFw hS
  obtain ⟨habs,_,_,hcn,_,_⟩ := hs x hFs hS hratio
  obtain ⟨hg₁,hdom⟩ := hg x hFg hS hratio
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    div_nonneg (sq_nonneg _) (hγ.le.trans (hg₁ j (Finset.ne_of_mem_erase hj)))
  have hxsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 4))) (fun i _ =>
    metric_inner_self_nonneg g x (metricCov g (fun y => n y) x (e i x)))
  have hX : X^2 = _ := Real.sq_sqrt hxsum
  have hY : Y^2 = _ := Real.sq_sqrt (metric_inner_self_nonneg g x Z)
  have hco := hrot x hFr' hS _ G (μ x) 0 (G.hodge_center.trans hdg) hg₁ (hdom v G hdg) u hu hue
  have hxe : γ*X^2 ≤ K+B*(signedBandError (f x))^2 := by rwa [hX]
  have hscale : N*δ = 1/Real.sqrt N := by
    change N*(1/(Real.sqrt N)^3) = 1/Real.sqrt N
    field_simp [(Real.sqrt_pos.mpr hp).ne']
    nlinarith only [Real.sq_sqrt hp.le]
  have hAd : K₂*N*|b x| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left habs (mul_nonneg h₂.le hp.le)
    have hh' := (le_div_iff₀ (show 0 < 20*K₂ by positivity)).mp hr.le
    rw [← hscale] at hh'
    linarith only [hh,hh']
  have hsml := hd.le.trans (min_le_left _ _)
  have hpay := hnum N hN (w x) (b x) c K mixed X Y (B*(signedBandError (f x))^2)
    (by linarith only [hm,hw]) hcap (by linarith only [habs,hsml]) hAd hcn hK
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hxe
  change signedCorePolynomial _ _ _ _ _ _ _ _ (Y^2) + _ - _ + _ ≤ _ at hpay
  rw [← hY]
  linarith only [hpay]

end RicciFlow.VolumeDichotomy
