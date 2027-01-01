import IndexTheory.Analysis.APSHalfLineSmooth

/-!
# Cut-off collar mode profiles

The APS mode kernels are jointly smooth for positive time; the cut-off profile satisfies the
one-dimensional heat equation up to an explicit cutoff commutator term.
-/
noncomputable section
open Set
open scoped ContDiff Topology

namespace IndexTheory

namespace SpectralEta

/-- The free heat kernel is jointly smooth in `(t, x)` for `t > 0`. -/
theorem contDiffOn_freeHeatKernel_tx :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => freeHeatKernel z.1 z.2) {z | 0 < z.1} := by
  unfold freeHeatKernel
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  refine ContDiffOn.div ?_ ?_ ?_
  · refine (ContDiffOn.div ?_ ?_ ?_).exp
    · exact (contDiff_snd.pow 2).neg.contDiffOn
    · exact (contDiff_const.mul contDiff_fst).contDiffOn
    · intro z hz
      have : 0 < z.1 := hz
      positivity
  · refine ContDiffOn.sqrt ?_ ?_
    · exact (contDiff_const.mul contDiff_fst).contDiffOn
    · intro z hz
      have : 0 < z.1 := hz
      positivity
  · intro z hz
    have : 0 < z.1 := hz
    positivity

/-- **Joint smoothness of the APS mode kernel** in `(t, u)` for `t > 0`. -/
theorem contDiffOn_apsHeatKernel_tu (lam v : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => apsHeatKernel lam z.1 z.2 v) {z | 0 < z.1} := by
  have hF := contDiffOn_freeHeatKernel_tx
  have hsub : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => freeHeatKernel z.1 (z.2 - v)) {z | 0 < z.1} :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun z hz => hz
  have hadd : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => freeHeatKernel z.1 (z.2 + v)) {z | 0 < z.1} :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn fun z hz => hz
  have hexp : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.exp (-(lam ^ 2) * z.1)) := by fun_prop
  unfold apsHeatKernel dirichletHeatKernel robinHeatKernel
  split_ifs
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
def modeProfile (ψ : ℝ → ℝ) (lam v t : ℝ) (s : ℝ) : ℝ := ψ (-s) * apsHeatKernel lam t (-s) v

/-- The cutoff commutator of a mode profile: `R_t(s) = ψ''(-s) k(-s) + 2 ψ'(-s) ∂_u k(-s)`. -/
def modeCommutator (ψ : ℝ → ℝ) (lam v t : ℝ) (s : ℝ) : ℝ :=
  deriv (deriv ψ) (-s) * apsHeatKernel lam t (-s) v +
    2 * deriv ψ (-s) * deriv (fun u => apsHeatKernel lam t u v) (-s)

theorem contDiff_modeProfile {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v t : ℝ) :
    ContDiff ℝ ∞ (modeProfile ψ lam v t) := by
  unfold modeProfile
  exact (hψ.comp contDiff_neg).mul ((contDiff_apsHeatKernel lam t v).comp contDiff_neg)

/-- **The profile solves the collar heat equation up to the commutator**:
`∂_t F_t = F_t'' - λ² F_t - R_t`. -/
theorem hasDerivAt_modeProfile_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun τ => modeProfile ψ lam v τ s)
      (deriv (deriv (modeProfile ψ lam v t)) s - lam ^ 2 * modeProfile ψ lam v t s -
        modeCommutator ψ lam v t s) t := by
  set k : ℝ → ℝ := fun u => apsHeatKernel lam t u v with hk
  have hkc : ContDiff ℝ ∞ k := contDiff_apsHeatKernel lam t v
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
  have hd1 : ∀ s, HasDerivAt (modeProfile ψ lam v t) (F1 s) s := fun s => by
    have a := (hψ1 (-s)).comp s (hasDerivAt_neg s)
    have b := (hk1 (-s)).comp s (hasDerivAt_neg s)
    have := a.mul b
    have hfun : modeProfile ψ lam v t = fun x => (ψ ∘ Neg.neg) x * (k ∘ Neg.neg) x := by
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
  have hderiv1 : deriv (modeProfile ψ lam v t) = F1 := funext fun s => (hd1 s).deriv
  rw [hderiv1, hd2.deriv]
  -- time derivative
  have hT := (hasDerivAt_apsHeatKernel_time lam ht (-s) v).const_mul (ψ (-s))
  unfold modeProfile modeCommutator
  convert hT using 1
  simp only [hk]
  ring

end SpectralEta

namespace SpectralEta

/-- The time derivative `∂_t k_λ(t, u, v)` through the joint derivative. -/
def kernelTimeDeriv (lam v t u : ℝ) : ℝ :=
  fderiv ℝ (fun z : ℝ × ℝ => apsHeatKernel lam z.1 z.2 v) (t, u) (1, 0)

theorem hasDerivAt_kernelTimeDeriv (lam v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun τ => apsHeatKernel lam τ u v) (kernelTimeDeriv lam v t u) t := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => apsHeatKernel lam z.1 z.2 v) (t, u) :=
    ((contDiffOn_apsHeatKernel_tu lam v).differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds ht)
  have hp : HasDerivAt (fun τ : ℝ => ((τ, u) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  exact hd.hasFDerivAt.comp_hasDerivAt t hp

theorem continuousOn_kernelTimeDeriv (lam v : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => kernelTimeDeriv lam v z.1 z.2) {z | 0 < z.1} := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have h := (contDiffOn_apsHeatKernel_tu lam v).continuousOn_fderiv_of_isOpen hO (by simp)
  exact h.clm_apply continuousOn_const

/-- The time derivative of the mode profile, as a jointly continuous function. -/
def modeProfileTimeDeriv (ψ : ℝ → ℝ) (lam v t s : ℝ) : ℝ := ψ (-s) * kernelTimeDeriv lam v t (-s)

theorem hasDerivAt_modeProfileTimeDeriv (ψ : ℝ → ℝ) (lam v : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun τ => modeProfile ψ lam v τ s) (modeProfileTimeDeriv ψ lam v t s) t := by
  unfold modeProfile modeProfileTimeDeriv
  exact (hasDerivAt_kernelTimeDeriv lam v ht (-s)).const_mul (ψ (-s))

theorem continuousOn_modeProfileTimeDeriv {ψ : ℝ → ℝ} (hψ : Continuous ψ) (lam v : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => modeProfileTimeDeriv ψ lam v z.1 z.2) {z | 0 < z.1} := by
  unfold modeProfileTimeDeriv
  refine (hψ.comp continuous_snd.neg).continuousOn.mul ?_
  exact (continuousOn_kernelTimeDeriv lam v).comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
    fun z hz => hz

/-- The two forms of the time derivative agree: `∂_t F = F'' - λ² F - R`. -/
theorem modeProfileTimeDeriv_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    modeProfileTimeDeriv ψ lam v t s =
      deriv (deriv (modeProfile ψ lam v t)) s - lam ^ 2 * modeProfile ψ lam v t s -
        modeCommutator ψ lam v t s :=
  (hasDerivAt_modeProfileTimeDeriv ψ lam v ht s).unique
    (hasDerivAt_modeProfile_time hψ lam v ht s)

end SpectralEta

end IndexTheory
