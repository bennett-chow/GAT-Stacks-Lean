import IndexTheory.Geometry.CollarModeHeat
import IndexTheory.Analysis.APSHalfLineDerivativeBounds

/-!
# The weak heat equation for a single collar mode of `DD*` (the `Ω⁻` copy)

The adjoint (`DD*`) half-line kernel `k^adj_λ` (Robin `(-∂_u + λ) k = 0` for `λ ≥ 0`, Dirichlet for
`λ < 0`): smoothness and the heat equation, the cut-off profile `F_t(s) = ψ(-s) k^adj_λ(t, -s, v)`
(`adjProfile`), its commutator, and the weak heat equation of one cut-off mode
`F_t ξ` with `Bξ = μξ`, `μ² = λ²` (`hasDerivAt_adjModePairing`). For `μ = -λ` (the boundary
operator of the reversed orientation) the boundary term vanishes under the adjoint mode-wise
conditions (`hasDerivAt_adjModePairing_aps`).
-/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace SpectralEta

theorem contDiff_apsHeatKernelAdj (lam t v : ℝ) :
    ContDiff ℝ ∞ (fun u => apsHeatKernelAdj lam t u v) := by
  have hF := contDiff_freeHeatKernel t
  unfold apsHeatKernelAdj dirichletHeatKernel robinHeatKernel
  split_ifs
  swap
  · exact contDiff_const.mul ((hF.comp (contDiff_id.sub contDiff_const)).sub
      (hF.comp (contDiff_id.add contDiff_const)))
  · exact (contDiff_const.mul ((hF.comp (contDiff_id.sub contDiff_const)).add
      (hF.comp (contDiff_id.add contDiff_const)))).sub
      ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
        (contDiff_id.add contDiff_const)))).mul (contDiff_erfc.comp
        (((contDiff_id.add contDiff_const).div_const _).add contDiff_const)))

/-- The APS mode heat equation in `deriv` form: `∂_t K = ∂_u² K − λ² K`. -/
theorem hasDerivAt_apsHeatKernelAdj_time (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun τ => apsHeatKernelAdj lam τ u v)
      (deriv (deriv fun y => apsHeatKernelAdj lam t y v) u - lam ^ 2 * apsHeatKernelAdj lam t u v) t := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hT⟩ := apsHeatKernelAdj_heat lam ht u v
  have e1 : deriv (fun y => apsHeatKernelAdj lam t y v) = K₁ := funext fun x => (hK₁ x).deriv
  rw [e1, hK₂.deriv]
  exact hT

theorem contDiffOn_apsHeatKernelAdj_tu (lam v : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2 v) {z | 0 < z.1} := by
  have hF := contDiffOn_freeHeatKernel_tx
  have hsub : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => freeHeatKernel z.1 (z.2 - v)) {z | 0 < z.1} :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun z hz => hz
  have hadd : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => freeHeatKernel z.1 (z.2 + v)) {z | 0 < z.1} :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn fun z hz => hz
  have hexp : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.exp (-(lam ^ 2) * z.1)) := by fun_prop
  unfold apsHeatKernelAdj dirichletHeatKernel robinHeatKernel
  split_ifs
  swap
  · exact hexp.contDiffOn.mul (hsub.sub hadd)
  · refine (hexp.contDiffOn.mul (hsub.add hadd)).sub ?_
    refine ContDiffOn.mul ?_ ?_
    · exact (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_snd.add contDiff_const)))).contDiffOn
    · refine contDiff_erfc.comp_contDiffOn ?_
      refine ContDiffOn.add ?_ ?_
      · refine ContDiffOn.div ?_ ?_ ?_
        · exact (contDiff_snd.add contDiff_const).contDiffOn
        · exact contDiffOn_const.mul (contDiffOn_id.fst.sqrt fun z hz => (ne_of_gt hz))
        · intro z hz
          have : 0 < z.1 := hz
          positivity
      · exact contDiffOn_const.mul (contDiffOn_id.fst.sqrt fun z hz => (ne_of_gt hz))

end SpectralEta

namespace SpectralEta

/-- The collar profile `F_t(s) = ψ(-s) k_λ(t, -s, v)` of a cut-off mode. -/
def adjProfile (ψ : ℝ → ℝ) (lam v t : ℝ) (s : ℝ) : ℝ := ψ (-s) * apsHeatKernelAdj lam t (-s) v

/-- The cutoff commutator of a mode profile: `R_t(s) = ψ''(-s) k(-s) + 2 ψ'(-s) ∂_u k(-s)`. -/
def adjCommutator (ψ : ℝ → ℝ) (lam v t : ℝ) (s : ℝ) : ℝ :=
  deriv (deriv ψ) (-s) * apsHeatKernelAdj lam t (-s) v +
    2 * deriv ψ (-s) * deriv (fun u => apsHeatKernelAdj lam t u v) (-s)

theorem contDiff_adjProfile {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v t : ℝ) :
    ContDiff ℝ ∞ (adjProfile ψ lam v t) := by
  unfold adjProfile
  exact (hψ.comp contDiff_neg).mul ((contDiff_apsHeatKernelAdj lam t v).comp contDiff_neg)

/-- **The profile solves the collar heat equation up to the commutator**:
`∂_t F_t = F_t'' - λ² F_t - R_t`. -/
theorem hasDerivAt_adjProfile_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun τ => adjProfile ψ lam v τ s)
      (deriv (deriv (adjProfile ψ lam v t)) s - lam ^ 2 * adjProfile ψ lam v t s -
        adjCommutator ψ lam v t s) t := by
  set k : ℝ → ℝ := fun u => apsHeatKernelAdj lam t u v with hk
  have hkc : ContDiff ℝ ∞ k := contDiff_apsHeatKernelAdj lam t v
  have hk1 : ∀ u, HasDerivAt k (deriv k u) u := fun u =>
    (hkc.differentiable (by simp)).differentiableAt.hasDerivAt
  have hk2 : ∀ u, HasDerivAt (deriv k) (deriv (deriv k) u) u := fun u =>
    ((hkc.iterate_deriv 1 : ContDiff ℝ ∞ (deriv k)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hψ1 : ∀ u, HasDerivAt ψ (deriv ψ u) u := fun u =>
    (hψ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hψ2 : ∀ u, HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u := fun u =>
    ((hψ.iterate_deriv 1 : ContDiff ℝ ∞ (deriv ψ)).differentiable (by simp)).differentiableAt.hasDerivAt
  -- first derivative in s
  set F1 : ℝ → ℝ := fun s => -(deriv ψ (-s)) * k (-s) - ψ (-s) * deriv k (-s) with hF1
  have hd1 : ∀ s, HasDerivAt (adjProfile ψ lam v t) (F1 s) s := fun s => by
    have a := (hψ1 (-s)).comp s (hasDerivAt_neg s)
    have b := (hk1 (-s)).comp s (hasDerivAt_neg s)
    have := a.mul b
    have hfun : adjProfile ψ lam v t = fun x => (ψ ∘ Neg.neg) x * (k ∘ Neg.neg) x := by
      funext x
      rfl
    rw [hfun]
    convert this using 1
    simp only [Function.comp_apply, hF1]
    ring
  have hd2 : HasDerivAt F1 (deriv (deriv ψ) (-s) * k (-s) + 2 * deriv ψ (-s) * deriv k (-s) +
      ψ (-s) * deriv (deriv k) (-s)) s := by
    have a := (hψ2 (-s)).comp s (hasDerivAt_neg s)
    have b := (hk1 (-s)).comp s (hasDerivAt_neg s)
    have c := (hψ1 (-s)).comp s (hasDerivAt_neg s)
    have d := (hk2 (-s)).comp s (hasDerivAt_neg s)
    have := (a.neg.mul b).sub (c.mul d)
    have hfun : F1 = fun x => -(deriv ψ ∘ Neg.neg) x * (k ∘ Neg.neg) x -
        (ψ ∘ Neg.neg) x * (deriv k ∘ Neg.neg) x := by
      funext x
      rfl
    rw [hfun]
    convert this using 1
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  have hderiv1 : deriv (adjProfile ψ lam v t) = F1 := funext fun s => (hd1 s).deriv
  rw [hderiv1, hd2.deriv]
  -- time derivative
  have hT := (hasDerivAt_apsHeatKernelAdj_time lam ht (-s) v).const_mul (ψ (-s))
  unfold adjProfile adjCommutator
  convert hT using 1
  simp only [hk]
  ring

end SpectralEta

namespace SpectralEta

/-- The time derivative `∂_t k_λ(t, u, v)` through the joint derivative. -/
def adjKernelDt (lam v t u : ℝ) : ℝ :=
  fderiv ℝ (fun z : ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2 v) (t, u) (1, 0)

theorem hasDerivAt_adjKernelDt (lam v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun τ => apsHeatKernelAdj lam τ u v) (adjKernelDt lam v t u) t := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2 v) (t, u) :=
    ((contDiffOn_apsHeatKernelAdj_tu lam v).differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds ht)
  have hp : HasDerivAt (fun τ : ℝ => ((τ, u) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  exact hd.hasFDerivAt.comp_hasDerivAt t hp

theorem continuousOn_adjKernelDt (lam v : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => adjKernelDt lam v z.1 z.2) {z | 0 < z.1} := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have h := (contDiffOn_apsHeatKernelAdj_tu lam v).continuousOn_fderiv_of_isOpen hO (by simp)
  exact h.clm_apply continuousOn_const

/-- The time derivative of the mode profile, as a jointly continuous function. -/
def adjProfileDt (ψ : ℝ → ℝ) (lam v t s : ℝ) : ℝ := ψ (-s) * adjKernelDt lam v t (-s)

theorem hasDerivAt_adjProfileDt (ψ : ℝ → ℝ) (lam v : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun τ => adjProfile ψ lam v τ s) (adjProfileDt ψ lam v t s) t := by
  unfold adjProfile adjProfileDt
  exact (hasDerivAt_adjKernelDt lam v ht (-s)).const_mul (ψ (-s))

theorem continuousOn_adjProfileDt {ψ : ℝ → ℝ} (hψ : Continuous ψ) (lam v : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => adjProfileDt ψ lam v z.1 z.2) {z | 0 < z.1} := by
  unfold adjProfileDt
  refine (hψ.comp continuous_snd.neg).continuousOn.mul ?_
  exact (continuousOn_adjKernelDt lam v).comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
    fun z hz => hz

/-- The two forms of the time derivative agree: `∂_t F = F'' - λ² F - R`. -/
theorem adjProfileDt_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    adjProfileDt ψ lam v t s =
      deriv (deriv (adjProfile ψ lam v t)) s - lam ^ 2 * adjProfile ψ lam v t s -
        adjCommutator ψ lam v t s :=
  (hasDerivAt_adjProfileDt ψ lam v ht s).unique
    (hasDerivAt_adjProfile_time hψ lam v ht s)

end SpectralEta

namespace Collar

section AdjModeHeat

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

theorem contDiff_adjCommutator {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v t : ℝ) :
    ContDiff ℝ ∞ (adjCommutator ψ lam v t) := by
  unfold adjCommutator
  have hk := contDiff_apsHeatKernelAdj lam t v
  exact ((((hψ.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv ψ))).comp contDiff_neg).mul
    (hk.comp contDiff_neg)).add ((contDiff_const.mul
      ((hψ.iterate_deriv 1 : ContDiff ℝ ∞ (deriv ψ)).comp contDiff_neg)).mul
      ((hk.iterate_deriv 1 : ContDiff ℝ ∞ (deriv fun u => apsHeatKernelAdj lam t u v)).comp
        contDiff_neg)))

/-- **The collar heat equation for one cut-off mode, weakly** (product coordinates, slab
`Y × (-R, 0]`). For `φ_τ = modeForm (ψ(-s) k_λ(τ, -s, v)) ξ` with `Bξ = λξ` and `ψ = 0` on
`(R/2, ∞)`, and any `G ∈ Ω⁺`:
`d/dτ ∫ ⟪φ_τ, G⟫ = -∫ ⟪φ_t, D²G⟫ - ∫ ⟪modeForm R_t ξ, G⟫ - (boundary term)`,
the boundary term being `2 F(0) ⟨ξ, ν(DG)|₀⟩ - 2 (F'(0) - λ F(0)) ⟨x(G)|₀, ξ⟩`. -/
theorem hasDerivAt_adjModePairing
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam mu : ℝ} (hξ : IsBEigen h oY ξ mu) (hmu : mu ^ 2 = lam ^ 2)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ) {R : ℝ} (hR : 0 < R)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        tupleInnerAt (productMetric h) p
          (modeForm h oY (adjProfile ψ lam v τ) (contDiff_adjProfile hψ lam v τ) ξ) G
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (-(∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (adjProfile ψ lam v t) (contDiff_adjProfile hψ lam v t) ξ)
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G))
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (adjCommutator ψ lam v t) (contDiff_adjCommutator hψ lam v t) ξ) G
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (2 * adjProfile ψ lam v t 0 * pair4 h ξ (normals4 0
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)) -
          2 * (deriv (adjProfile ψ lam v t) 0 - mu * adjProfile ψ lam v t 0) *
            pair4 h (slices4 0 G) ξ)) t := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  set μP := riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)
  set B := (univ : Set Y) ×ˢ Ioc (-R) 0
  set H : Y × ℝ → ℝ := fun p => tupleInnerAt (productMetric h) p
    (modeForm h oY (fun _ => 1) contDiff_const ξ) G with hH
  have hHc : Continuous H := continuous_tupleInnerAt h _ _
  -- the pairing is a profile integral
  have hI : ∀ τ, (∫ p in B, tupleInnerAt (productMetric h) p
      (modeForm h oY (adjProfile ψ lam v τ) (contDiff_adjProfile hψ lam v τ) ξ) G ∂μP) =
      ∫ p in B, adjProfile ψ lam v τ p.2 * H p ∂μP := fun τ => by
    congr 1
    funext p
    exact tupleInnerAt_modeForm h oY _ _ ξ G p
  simp only [hI]
  have hd := hasDerivAt_setIntegral_profile h (a := adjProfile ψ lam v)
    (a' := adjProfileDt ψ lam v) (continuousOn_adjProfileDt hψ.continuous lam v)
    (fun τ hτ s => hasDerivAt_adjProfileDt ψ lam v hτ s)
    (fun τ _ => (contDiff_adjProfile hψ lam v τ).continuous) (R := R) hHc.continuousOn ht
  refine hd.congr_deriv ?_
  -- rewrite the derivative
  set F := adjProfile ψ lam v t with hFdef
  have hFc := contDiff_adjProfile hψ lam v t
  set Rt := adjCommutator ψ lam v t
  have hRc := contDiff_adjCommutator hψ lam v t
  set G2 : ℝ → ℝ := fun s => -deriv (deriv F) s + mu ^ 2 * F s
  have hG2c : ContDiff ℝ ∞ G2 := ((hFc.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv F))).neg).add
    (contDiff_const.mul hFc)
  have hAc : IsCompact ((univ : Set Y) ×ˢ Icc (-R) 0) := isCompact_univ.prod isCompact_Icc
  have hBA : B ⊆ (univ : Set Y) ×ˢ Icc (-R) 0 := prod_mono subset_rfl Ioc_subset_Icc_self
  have : IsFiniteMeasureOnCompacts μP := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hint : ∀ f : Y × ℝ → ℝ, Continuous f → IntegrableOn f B μP := fun f hf =>
    (hf.continuousOn.integrableOn_compact hAc).mono_set hBA
  have hpt : ∀ p : Y × ℝ, adjProfileDt ψ lam v t p.2 * H p =
      -(G2 p.2 * H p) - Rt p.2 * H p := fun p => by
    rw [adjProfileDt_eq hψ lam v ht p.2]
    simp only [G2, Rt, F]
    rw [hmu]
    ring
  simp only [hpt]
  have e1 := integral_sub (μ := μP.restrict B) (f := fun p : Y × ℝ => -(G2 p.2 * H p))
    (g := fun p : Y × ℝ => Rt p.2 * H p)
    ((hint _ ((hG2c.continuous.comp continuous_snd).mul hHc)).neg)
    (hint _ ((hRc.continuous.comp continuous_snd).mul hHc))
  have e2 := integral_neg (μ := μP.restrict B) (fun p : Y × ℝ => G2 p.2 * H p)
  rw [e1, e2]
  -- the commutator term
  have hR' : (∫ p in B, Rt p.2 * H p ∂μP) = ∫ p in B, tupleInnerAt (productMetric h) p
      (modeForm h oY Rt hRc ξ) G ∂μP := by
    congr 1
    funext p
    exact (tupleInnerAt_modeForm h oY _ _ ξ G p).symm
  -- the main term via D² and Green
  have hD2 : (∫ p in B, G2 p.2 * H p ∂μP) = ∫ p in B, tupleInnerAt (productMetric h) p
      (C.dirac (C.dirac (modeForm h oY F hFc ξ))) G ∂μP := by
    congr 1
    funext p
    rw [dirac_dirac_modeForm h oY hξ F hFc]
    exact (tupleInnerAt_modeForm h oY _ _ ξ G p).symm
  have hf0 : ∀ s, s < -R / 2 → F s = 0 := fun s hs => by
    simp only [hFdef, adjProfile]
    rw [hψ0 (-s) (by linarith), zero_mul]
  have hgreen := setIntegral_mode_green h oY hξ F hFc hR hf0 hG
  rw [integral_sub (μ := μP.restrict B) (hint _ (continuous_tupleInnerAt h _ _))
    (hint _ (continuous_tupleInnerAt h _ _))] at hgreen
  rw [hR', hD2]
  linarith

end AdjModeHeat

end Collar

namespace SpectralEta

/-- Boundary values of a cut-off mode profile with `ψ ≡ 1` near `0`:
`F(0) = k(t, 0, v)`, `F'(0) = -∂_u k(t, 0, v)`. -/
theorem adjProfile_boundary {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    (lam v t : ℝ) :
    adjProfile ψ lam v t 0 = apsHeatKernelAdj lam t 0 v ∧
      deriv (adjProfile ψ lam v t) 0 = -deriv (fun u => apsHeatKernelAdj lam t u v) 0 := by
  have h0 : ψ 0 = 1 := hψ1.self_of_nhds
  have hd0 : deriv ψ 0 = 0 := by
    have hEq : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hψ1
    rw [hEq.deriv_eq, deriv_const]
  refine ⟨by simp [adjProfile, h0], ?_⟩
  set k : ℝ → ℝ := fun u => apsHeatKernelAdj lam t u v
  have hkc : ContDiff ℝ ∞ k := contDiff_apsHeatKernelAdj lam t v
  have a := ((hψ.differentiable (by simp)).differentiableAt (x := -0)).hasDerivAt.comp (0 : ℝ)
    (hasDerivAt_neg 0)
  have b := ((hkc.differentiable (by simp)).differentiableAt (x := -0)).hasDerivAt.comp (0 : ℝ)
    (hasDerivAt_neg 0)
  have := a.mul b
  have hfun : adjProfile ψ lam v t = (ψ ∘ Neg.neg) * (k ∘ Neg.neg) := by
    funext x
    rfl
  rw [hfun, this.deriv]
  simp only [Function.comp_apply, neg_zero, hd0, h0]
  ring

/-- **The adjoint mode boundary term vanishes under the adjoint mode-wise conditions.** With
`ψ ≡ 1` near `0` the profile carries the adjoint condition of `k^adj_λ`; with `μ = -λ`, the
boundary term `2 F(0) a - 2 (F'(0) - μ F(0)) b` vanishes as soon as `a = 0` when `λ ≥ 0` (Robin)
and `b = 0` when `λ < 0` (Dirichlet). -/
theorem adjProfile_boundary_term_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (lam v : ℝ) {t : ℝ} (ht : 0 < t) {a b : ℝ}
    (ha : 0 ≤ lam → a = 0) (hb : lam < 0 → b = 0) :
    2 * adjProfile ψ lam v t 0 * a -
      2 * (deriv (adjProfile ψ lam v t) 0 - -lam * adjProfile ψ lam v t 0) * b = 0 := by
  obtain ⟨hF0, hF1⟩ := adjProfile_boundary hψ hψ1 lam v t
  rw [hF0, hF1]
  obtain ⟨hR, hD⟩ := apsHeatKernelAdj_boundary lam ht v
  rcases le_or_gt 0 lam with hl | hl
  · rw [ha hl, (hR hl).deriv]
    ring
  · rw [hb hl, hD hl]
    ring

end SpectralEta

namespace Collar

section AdjModeHeatAPS

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩


/-- **Weak heat equation of one adjoint mode, boundary term cancelled.** For `Bξ = -λξ` (the
boundary operator of the reversed orientation) and a test `G ∈ Ω⁺` of that orientation meeting the
adjoint mode-wise conditions (the normal part of `D G` at `s = 0` is orthogonal to `ξ` when
`λ ≥ 0`, the slice part when `λ < 0`):
`d/dt ∫ ⟨F_t ξ, G⟩ = -∫ ⟨F_t ξ, D² G⟩ - ∫ ⟨[∂², ψ] ξ, G⟩`. -/
theorem hasDerivAt_adjModePairing_aps
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ (-lam))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ) {R : ℝ} (hR : 0 < R)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hnormal : 0 ≤ lam → pair4 h ξ (normals4 0
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)) = 0)
    (hslice : lam < 0 → pair4 h (slices4 0 G) ξ = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        tupleInnerAt (productMetric h) p
          (modeForm h oY (adjProfile ψ lam v τ) (contDiff_adjProfile hψ lam v τ) ξ) G
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (-(∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (adjProfile ψ lam v t) (contDiff_adjProfile hψ lam v t) ξ)
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G))
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (adjCommutator ψ lam v t) (contDiff_adjCommutator hψ lam v t) ξ) G
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))) t := by
  have hd := hasDerivAt_adjModePairing h oY hξ (by ring) hψ v hR hψ0 hG ht
  rwa [adjProfile_boundary_term_eq_zero hψ hψ1 lam v ht hnormal hslice, sub_zero] at hd


end AdjModeHeatAPS

end Collar

end IndexTheory
