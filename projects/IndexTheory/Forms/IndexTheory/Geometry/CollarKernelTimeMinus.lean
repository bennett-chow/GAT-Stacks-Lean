import IndexTheory.Geometry.CollarKernelTimeContinuity
import IndexTheory.Geometry.CollarKernelMinus
import IndexTheory.Geometry.CollarModeHeatAdj

/-!
Recovered from the existing QSP adjoint-collar development in `work/della/claude1015/OM`.

# Time continuity and time derivative of the `Ω⁻` collar kernel

The adjoint (`DD*`) copy of `CollarKernelTimeContinuity`: joint smoothness of the adjoint mode
kernel `k^adj_λ(t, u, v)` (Robin for `λ ≥ 0`, Dirichlet for `λ < 0`), the adjoint time-derivative
kernel and its uniform bound, joint continuity in `(t, p, q)` of the adjoint cylinder kernels and
their `u`- and `t`-derivatives, and the transported versions for
`K̃⁻_t = Emb⁻ ∘ K^{cyl,adj}_t ∘ Extr`: `hasDerivAt_cylKernel4Minus_time`,
`continuousOn_cylKernel4Minus_time`, `continuousOn_cylKernel4MinusDt_time`.
-/

noncomputable section
open Set Filter MeasureTheory
open Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace IndexTheory

namespace SpectralEta

/-- **Joint smoothness of the adjoint mode kernel** in `(t, u, v)` for `t > 0`. -/
theorem contDiffOn_apsHeatKernelAdj_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2) {z | 0 < z.1} := by
  have hF := contDiffOn_freeHeatKernel_tx
  have hfst : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.2.2) := contDiff_snd.comp contDiff_snd
  have hsub : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => freeHeatKernel z.1 (z.2.1 - z.2.2))
      {z | 0 < z.1} :=
    hF.comp (hfst.prodMk (hu.sub hv)).contDiffOn fun z hz => hz
  have hadd : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => freeHeatKernel z.1 (z.2.1 + z.2.2))
      {z | 0 < z.1} :=
    hF.comp (hfst.prodMk (hu.add hv)).contDiffOn fun z hz => hz
  have hexp : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => Real.exp (-(lam ^ 2) * z.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hfst)
  have hsq : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => Real.sqrt z.1) {z | 0 < z.1} :=
    hfst.contDiffOn.sqrt fun z hz => ne_of_gt hz
  unfold apsHeatKernelAdj dirichletHeatKernel robinHeatKernel
  split_ifs
  · refine (hexp.contDiffOn.mul (hsub.add hadd)).sub ?_
    refine ContDiffOn.mul ?_ ?_
    · exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (hu.add hv)))).contDiffOn
    · refine contDiff_erfc.comp_contDiffOn ?_
      refine ContDiffOn.add ?_ (contDiffOn_const.mul hsq)
      refine ContDiffOn.div (hu.add hv).contDiffOn (contDiffOn_const.mul hsq) ?_
      intro z hz
      have : 0 < z.1 := hz
      positivity
  · exact hexp.contDiffOn.mul (hsub.sub hadd)

private theorem kcm_isOpen : IsOpen {z : ℝ × ℝ × ℝ | 0 < z.1} :=
  isOpen_lt continuous_const continuous_fst

/-- The joint three-variable derivative represents the existing adjoint time derivative. -/
theorem adjKernelDt_eq_fderiv (lam v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    adjKernelDt lam v t u =
      fderiv ℝ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2) (t, u, v) (1, 0, 0) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2)
      (t, u, v) :=
    ((contDiffOn_apsHeatKernelAdj_tuv lam).differentiableOn (by simp)).differentiableAt
      (kcm_isOpen.mem_nhds ht)
  have hp : HasDerivAt (fun τ : ℝ => ((τ, u, v) : ℝ × ℝ × ℝ)) ((1, 0, 0) : ℝ × ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t v))
  have hD := hd.hasFDerivAt.comp_hasDerivAt t hp
  exact (hasDerivAt_adjKernelDt lam v ht u).unique hD

/-- The adjoint `u`-derivative kernel is the `(0,1,0)` partial derivative of the joint kernel. -/
theorem apsHeatKernelAdjDu_eq_fderiv (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    apsHeatKernelAdjDu lam t u v =
      fderiv ℝ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2) (t, u, v) (0, 1, 0) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2)
      (t, u, v) :=
    ((contDiffOn_apsHeatKernelAdj_tuv lam).differentiableOn (by simp)).differentiableAt
      (kcm_isOpen.mem_nhds ht)
  have hp : HasDerivAt (fun w : ℝ => ((t, w, v) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) u :=
    (hasDerivAt_const u t).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  have h2 := hd.hasFDerivAt.comp_hasDerivAt u hp
  exact (hasDerivAt_apsHeatKernelAdj lam ht u v).unique h2

/-- **Joint continuity** of the adjoint kernel, its `u`-derivative and its `t`-derivative. -/
theorem continuousOn_apsHeatKernelAdj_tuv (lam : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdj lam z.1 z.2.1 z.2.2) {z | 0 < z.1} ∧
      ContinuousOn (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdjDu lam z.1 z.2.1 z.2.2) {z | 0 < z.1} ∧
      ContinuousOn (fun z : ℝ × ℝ × ℝ => adjKernelDt lam z.2.2 z.1 z.2.1) {z | 0 < z.1} := by
  have hc := contDiffOn_apsHeatKernelAdj_tuv lam
  have hD := hc.continuousOn_fderiv_of_isOpen kcm_isOpen (by simp)
  refine ⟨hc.continuousOn, ?_, ?_⟩
  · refine (hD.clm_apply (continuousOn_const (c := ((0, 1, 0) : ℝ × ℝ × ℝ)))).congr fun z hz => ?_
    exact apsHeatKernelAdjDu_eq_fderiv lam hz z.2.1 z.2.2
  · refine (hD.clm_apply (continuousOn_const (c := ((1, 0, 0) : ℝ × ℝ × ℝ)))).congr fun z hz => ?_
    exact adjKernelDt_eq_fderiv lam z.2.2 hz z.2.1


/-- The adjoint time-derivative bound uniformly for `|u|, |v| ≤ A`. -/
theorem exists_abs_adjKernelDt_le_uniform {t₀ : ℝ} (ht₀ : 0 < t₀) (A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ lam τ u v, t₀ ≤ τ → τ ≤ 1 → |u| ≤ A → |v| ≤ A →
      |adjKernelDt lam v τ u| ≤ C * (1 + |lam|) ^ 3 * Real.exp (-lam ^ 2 * τ) := by
  set S0 : ℝ := 1 / Real.sqrt (4 * Real.pi * t₀)
  set S1 : ℝ → ℝ := fun x => (x ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) * S0
  set Am : ℝ := |A| + |A|
  set S1m : ℝ := (Am ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) * S0
  set S2 : ℝ := 2 / Real.sqrt Real.pi * (Am / (4 * t₀ * Real.sqrt t₀) + 1 / (2 * Real.sqrt t₀))
  have hS0 : 0 ≤ S0 := by positivity
  refine ⟨2 * S0 + S1m + S1m + S2, by positivity, fun lam τ u v hτ hτ1 hu hv => ?_⟩
  set w := u + v
  have hS1 : ∀ x, |x| ≤ Am → S1 x ≤ S1m := fun x hx => by
    simp only [S1, S1m]
    have : x ^ 2 ≤ Am ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    gcongr
  have hum : |u - v| ≤ Am :=
    (abs_sub _ _).trans (add_le_add (hu.trans (le_abs_self A)) (hv.trans (le_abs_self A)))
  have hwm : |w| ≤ Am := (abs_add_le _ _).trans (add_le_add (hu.trans (le_abs_self A)) (hv.trans (le_abs_self A)))
  have hτ0 : 0 < τ := lt_of_lt_of_le ht₀ hτ
  have hsτ : Real.sqrt t₀ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
  have hst0 : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀
  -- bounds for the free kernel and its time derivative
  have hG : ∀ x, |freeHeatKernel τ x| ≤ S0 := fun x => by
    unfold freeHeatKernel
    rw [abs_of_nonneg (by positivity)]
    calc Real.exp (-x ^ 2 / (4 * τ)) / Real.sqrt (4 * Real.pi * τ)
        ≤ 1 / Real.sqrt (4 * Real.pi * τ) := by
          gcongr
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ S0 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hdG : ∀ x, |(x ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ x| ≤ S1 x := fun x => by
    rw [abs_mul]
    refine mul_le_mul ?_ (hG x) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  set e := Real.exp (-lam ^ 2 * τ)
  have he : 0 < e := Real.exp_pos _
  have hpow : (1 : ℝ) ≤ (1 + |lam|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg lam])
  have hl2 : lam ^ 2 ≤ (1 + |lam|) ^ 3 := by nlinarith [sq_abs lam, abs_nonneg lam]
  have hl1 : |lam| ≤ (1 + |lam|) ^ 3 := by nlinarith [sq_abs lam, abs_nonneg lam]
  have hexp : HasDerivAt (fun σ => Real.exp (-(lam ^ 2) * σ)) (-(lam ^ 2) * e) τ := by
    have := (Real.hasDerivAt_exp (-(lam ^ 2) * τ)).comp τ
      ((hasDerivAt_id τ).const_mul (-(lam ^ 2)))
    convert this using 1
    · funext σ
      rfl
    · change -(lam ^ 2) * Real.exp (-lam ^ 2 * τ) = Real.exp (-(lam ^ 2) * τ) * (-(lam ^ 2) * 1)
      ring
  have dm := hasDerivAt_freeHeatKernel_time hτ0 (u - v)
  have dp := hasDerivAt_freeHeatKernel_time hτ0 w
  rcases lt_or_ge lam 0 with hl | hl
  · have hfun : (fun σ => apsHeatKernelAdj lam σ u v) =
        fun σ => Real.exp (-(lam ^ 2) * σ) * (freeHeatKernel σ (u - v) - freeHeatKernel σ w) := by
      funext σ
      simp only [apsHeatKernelAdj, not_le.mpr hl, ↓reduceIte, dirichletHeatKernel, w]
    have hD : HasDerivAt (fun σ => apsHeatKernelAdj lam σ u v)
        (-(lam ^ 2) * e * (freeHeatKernel τ (u - v) - freeHeatKernel τ w) +
          Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
            freeHeatKernel τ (u - v)) - ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
              freeHeatKernel τ w))) τ := by
      rw [hfun]
      exact hexp.mul (dm.sub dp)
    rw [(hasDerivAt_adjKernelDt lam v hτ0 u).unique hD]
    have e1 : |-(lam ^ 2) * e * (freeHeatKernel τ (u - v) - freeHeatKernel τ w)| ≤
        lam ^ 2 * e * (2 * S0) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos he]
      gcongr
      exact (abs_sub _ _).trans (by linarith [hG (u - v), hG w])
    have e2 : |Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        freeHeatKernel τ (u - v)) - ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ w))| ≤
        e * (S1 (u - v) + S1 w) := by
      rw [abs_mul, show Real.exp (-(lam ^ 2) * τ) = e from rfl, abs_of_pos he]
      gcongr
      exact (abs_sub _ _).trans (add_le_add (hdG _) (hdG _))
    calc _ ≤ lam ^ 2 * e * (2 * S0) + e * (S1 (u - v) + S1 w) := (abs_add_le _ _).trans
          (add_le_add e1 e2)
      _ ≤ (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e := by
          have hS2 : 0 ≤ S2 := by positivity
          have hS1' : S1 (u - v) + S1 w ≤ S1m + S1m := add_le_add (hS1 _ hum) (hS1 _ hwm)
          have hS1 : 0 ≤ S1 (u - v) + S1 w := by positivity
          have hP : (0 : ℝ) ≤ (1 + |lam|) ^ 3 := by positivity
          have h1 : lam ^ 2 * e * (2 * S0) ≤ (2 * S0) * (1 + |lam|) ^ 3 * e := by
            calc lam ^ 2 * e * (2 * S0) = lam ^ 2 * (2 * S0 * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * (2 * S0 * e) :=
                  mul_le_mul_of_nonneg_right hl2 (by positivity)
              _ = _ := by ring
          have h2 : e * (S1 (u - v) + S1 w) ≤ (S1m + S1m) * (1 + |lam|) ^ 3 * e := by
            calc e * (S1 (u - v) + S1 w) = 1 * ((S1 (u - v) + S1 w) * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * ((S1m + S1m) * e) :=
                  mul_le_mul hpow (mul_le_mul_of_nonneg_right hS1' he.le) (mul_nonneg hS1 he.le)
                    (by positivity)
              _ = _ := by ring
          have h3 : 0 ≤ S2 * ((1 + |lam|) ^ 3 * e) := mul_nonneg hS2 (mul_nonneg hP he.le)
          have hr : (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e =
              2 * S0 * (1 + |lam|) ^ 3 * e + (S1m + S1m) * (1 + |lam|) ^ 3 * e +
                S2 * ((1 + |lam|) ^ 3 * e) := by ring
          rw [hr]
          linarith
  · set a := |lam| with ha
    have ha0 : 0 ≤ a := abs_nonneg lam
    have ha2 : a ^ 2 = lam ^ 2 := sq_abs lam
    have hfun : (fun σ => apsHeatKernelAdj lam σ u v) = fun σ =>
        Real.exp (-(lam ^ 2) * σ) * (freeHeatKernel σ (u - v) + freeHeatKernel σ w) -
          a * robinTail σ a w := by
      funext σ
      simp only [apsHeatKernelAdj, hl, ↓reduceIte, robinHeatKernel, robinTail, w, a]
      ring
    have dR := hasDerivAt_robinTail_time hτ0 a w
    set z' := -w / (4 * τ * Real.sqrt τ) + a / (2 * Real.sqrt τ)
    set z := w / (2 * Real.sqrt τ) + a * Real.sqrt τ
    have hD : HasDerivAt (fun σ => apsHeatKernelAdj lam σ u v)
        (-(lam ^ 2) * e * (freeHeatKernel τ (u - v) + freeHeatKernel τ w) +
          Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
            freeHeatKernel τ (u - v)) + ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
              freeHeatKernel τ w)) -
          a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z'))) τ := by
      rw [hfun]
      exact (hexp.mul (dm.add dp)).sub (dR.const_mul a)
    rw [(hasDerivAt_adjKernelDt lam v hτ0 u).unique hD]
    have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
    have hid : Real.exp (a * w) * Real.exp (-z ^ 2) = e * Real.exp (-w ^ 2 / (4 * τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hst : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ0.le
      simp only [z]
      rw [← ha2]
      field_simp
      rw [hst]
      ring
    have hg1 : Real.exp (-w ^ 2 / (4 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hz' : |z'| ≤ Am / (4 * t₀ * Real.sqrt t₀) + a / (2 * Real.sqrt t₀) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4 * τ * Real.sqrt τ)]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul (by linarith) hsτ (le_of_lt hst0) (by positivity))).trans
          (div_le_div_of_nonneg_right hwm (by positivity))
      · rw [abs_div, abs_of_nonneg ha0, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt τ)]
        exact div_le_div_of_nonneg_left ha0 (by positivity) (by linarith)
    have e1 : |-(lam ^ 2) * e * (freeHeatKernel τ (u - v) + freeHeatKernel τ w)| ≤
        lam ^ 2 * e * (2 * S0) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos he]
      gcongr
      exact (abs_add_le _ _).trans (by linarith [hG (u - v), hG w])
    have e2 : |Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        freeHeatKernel τ (u - v)) + ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ w))| ≤
        e * (S1 (u - v) + S1 w) := by
      rw [abs_mul, show Real.exp (-(lam ^ 2) * τ) = e from rfl, abs_of_pos he]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (hdG _) (hdG _))
    have e3 : |a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z'))| ≤
        e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
          a ^ 2 / (2 * Real.sqrt t₀))) := by
      have hre : a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z')) =
          -(2 / Real.sqrt Real.pi) * a * (Real.exp (a * w) * Real.exp (-z ^ 2)) * z' := by ring
      rw [hre, hid, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity :
        (0:ℝ) < 2 / Real.sqrt Real.pi), abs_of_nonneg ha0, abs_of_pos (by positivity :
        (0:ℝ) < e * Real.exp (-w ^ 2 / (4 * τ)))]
      have hb : e * Real.exp (-w ^ 2 / (4 * τ)) ≤ e := by
        calc e * Real.exp (-w ^ 2 / (4 * τ)) ≤ e * 1 := by gcongr
          _ = e := mul_one e
      calc 2 / Real.sqrt Real.pi * a * (e * Real.exp (-w ^ 2 / (4 * τ))) * |z'|
          ≤ 2 / Real.sqrt Real.pi * a * e *
              (Am / (4 * t₀ * Real.sqrt t₀) + a / (2 * Real.sqrt t₀)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ lam ^ 2 * e * (2 * S0) + e * (S1 (u - v) + S1 w) +
          e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
            a ^ 2 / (2 * Real.sqrt t₀))) :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
      _ ≤ (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e := by
          have hS1' : S1 (u - v) + S1 w ≤ S1m + S1m := add_le_add (hS1 _ hum) (hS1 _ hwm)
          have hS1 : 0 ≤ S1 (u - v) + S1 w := by positivity
          have hP : (0 : ℝ) ≤ (1 + |lam|) ^ 3 := by positivity
          have hal : a ≤ (1 + |lam|) ^ 3 := hl1
          have ha2l : a ^ 2 ≤ (1 + |lam|) ^ 3 := by rw [ha2]; exact hl2
          have h1 : lam ^ 2 * e * (2 * S0) ≤ (2 * S0) * (1 + |lam|) ^ 3 * e := by
            calc lam ^ 2 * e * (2 * S0) = lam ^ 2 * (2 * S0 * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * (2 * S0 * e) :=
                  mul_le_mul_of_nonneg_right hl2 (by positivity)
              _ = _ := by ring
          have h2 : e * (S1 (u - v) + S1 w) ≤ (S1m + S1m) * (1 + |lam|) ^ 3 * e := by
            calc e * (S1 (u - v) + S1 w) = 1 * ((S1 (u - v) + S1 w) * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * ((S1m + S1m) * e) :=
                  mul_le_mul hpow (mul_le_mul_of_nonneg_right hS1' he.le) (mul_nonneg hS1 he.le)
                    (by positivity)
              _ = _ := by ring
          have h3 : e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
              a ^ 2 / (2 * Real.sqrt t₀))) ≤ S2 * (1 + |lam|) ^ 3 * e := by
            have hX : 0 ≤ Am / (4 * t₀ * Real.sqrt t₀) := by positivity
            have hY : 0 ≤ 1 / (2 * Real.sqrt t₀) := by positivity
            have hc : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
            have i1 : a * (Am / (4 * t₀ * Real.sqrt t₀)) ≤
                (1 + |lam|) ^ 3 * (Am / (4 * t₀ * Real.sqrt t₀)) :=
              mul_le_mul_of_nonneg_right hal hX
            have i2 : a ^ 2 / (2 * Real.sqrt t₀) ≤ (1 + |lam|) ^ 3 * (1 / (2 * Real.sqrt t₀)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right ha2l hY
            calc e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
                  a ^ 2 / (2 * Real.sqrt t₀)))
                ≤ e * (2 / Real.sqrt Real.pi * ((1 + |lam|) ^ 3 * (Am / (4 * t₀ * Real.sqrt t₀)) +
                  (1 + |lam|) ^ 3 * (1 / (2 * Real.sqrt t₀)))) := by gcongr
              _ = S2 * (1 + |lam|) ^ 3 * e := by simp only [S2]; ring
          have hr : (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e =
              2 * S0 * (1 + |lam|) ^ 3 * e + (S1m + S1m) * (1 + |lam|) ^ 3 * e +
                S2 * (1 + |lam|) ^ 3 * e := by ring
          rw [hr]
          linarith



end SpectralEta

section CylinderKernelAdjTimeContinuity

open SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  (W : Whitney.Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 3)

/-- **Joint continuity in `(t, p, q)`** of the adjoint (`DD*`) cylinder kernels and their `u`-derivatives
(even and odd halves) for `t ∈ [t₀, 1]`, `u, v ≥ 0`. -/
theorem continuousOn_apsCylinderKernelAdj_time {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) :
    ContinuousOn (fun w : ℝ × (ℝ × M) × (ℝ × M) => apsCylinderKernelAdj W g o w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} ∧
      ContinuousOn (fun w : ℝ × (ℝ × M) × (ℝ × M) => apsCylinderKernelOddAdj W g o w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} ∧
      ContinuousOn (fun w : ℝ × (ℝ × M) × (ℝ × M) => apsCylinderKernelAdjDu W g o w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} ∧
      ContinuousOn (fun w : ℝ × (ℝ × M) × (ℝ × M) => apsCylinderKernelOddAdjDu W g o w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_pairKernel_le g
  obtain ⟨D, hD0, hD⟩ := W.exists_norm_oddPairKernel_le g
  obtain ⟨m, hm, -, hdom⟩ := exists_apsMode_uniform_le g o ht₀ ht₀1
  have hpos : ∀ z : ℝ × ℝ × ℝ, z ∈ {z : ℝ × ℝ × ℝ | z.1 ∈ Icc t₀ 1} → z ∈ {z | 0 < z.1} :=
    fun z hz => lt_of_lt_of_le ht₀ hz.1
  have hk0 := fun i => (continuousOn_apsHeatKernelAdj_tuv (evenSigEigenvalue g o i)).1.mono (hpos)
  have hk1 := fun i => (continuousOn_apsHeatKernelAdj_tuv (evenSigEigenvalue g o i)).2.1.mono (hpos)
  refine ⟨W.continuousOn_modeKernelSeries_time g hC0 hC hm hk0
      fun i t ht u v y y' hu hv => (hdom i t ht.1 ht.2 u v y y' hu hv).2.1,
    W.continuousOn_oddModeKernelSeries_time g hD0 hD hm hk0
      fun i t ht u v y y' hu hv => ?_,
    W.continuousOn_modeKernelSeries_time g hC0 hC hm hk1
      fun i t ht u v y y' hu hv => (hdom i t ht.1 ht.2 u v y y' hu hv).2.2.2,
    W.continuousOn_oddModeKernelSeries_time g hD0 hD hm hk1
      fun i t ht u v y y' hu hv => ?_⟩
  · rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
    exact (hdom i t ht.1 ht.2 u v y y' hu hv).2.1
  · rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
    exact (hdom i t ht.1 ht.2 u v y y' hu hv).2.2.2

end CylinderKernelAdjTimeContinuity

section CylinderKernelAdjTimeDeriv

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- `∂_t` of the even `DD*` cylinder kernel, as a mode series. -/
def apsCylinderKernelAdjDt (t : ℝ) (p q : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n →L[ℝ] Whitney.Data.EvenFibre WY.n :=
  WY.modeKernelSeries h (fun i u v => adjKernelDt (evenSigEigenvalue h oY i) v t u)
    (evenSigForm h oY) p q

/-- `∂_t` of the odd `DD*` cylinder kernel, as a mode series. -/
def apsCylinderKernelOddAdjDt (t : ℝ) (p q : ℝ × Y) :
    Whitney.Data.OddFibre WY.n →L[ℝ] Whitney.Data.OddFibre WY.n :=
  WY.oddModeKernelSeries h (fun i u v => adjKernelDt (evenSigEigenvalue h oY i) v t u)
    (fun i => Collar.evenOddStar h oY (evenSigForm h oY i)) p q

/-- **Uniform domination of the time-derivative modes** for `t ∈ [t₀, 1]`, `|u|, |v| ≤ A`. -/
theorem exists_adjKernelDt_dom {t₀ : ℝ} (ht₀ : 0 < t₀) (A : ℝ) :
    ∃ m : evenSigIdx h oY → ℝ, Summable m ∧ (∀ i, 0 ≤ m i) ∧
      ∀ i τ, t₀ ≤ τ → τ ≤ 1 → ∀ u v y y', |u| ≤ A → |v| ≤ A →
        |adjKernelDt (evenSigEigenvalue h oY i) v τ u| *
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_adjKernelDt_le_uniform ht₀ A
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨fun i => C * B * ((evenSigEigenvalue h oY i ^ 2 + 2) ^ (q + 3) *
      Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)),
    (Collar.summable_modePoly_heat h oY ht₀ (q + 3)).mul_left _, fun i => by positivity,
    fun i τ hτ hτ1 u v y y' hu hv => ?_⟩
  set l := evenSigEigenvalue h oY i
  set X := l ^ 2 + 2
  have hX1 : 1 ≤ X := by nlinarith [sq_nonneg l]
  have hρ0 : ∀ z, 0 ≤ evenModeDensity h oY i z := fun z =>
    add_nonneg (metricExteriorInnerAt_self_nonneg _ _ _) (metricExteriorInnerAt_self_nonneg _ _ _)
  have hsq : Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ B * X ^ q := by
    have hb := hρ i y
    have hb' := hρ i y'
    calc Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')
        ≤ Real.sqrt ((B * X ^ q) * (B * X ^ q)) :=
          Real.sqrt_le_sqrt (mul_le_mul hb hb' (hρ0 _) (by positivity))
      _ = B * X ^ q := Real.sqrt_mul_self (by positivity)
  have hk := hC l τ u v hτ hτ1 hu hv
  have hl : (1 + |l|) ^ 3 ≤ X ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith [sq_abs l, abs_nonneg l]
  have he : Real.exp (-l ^ 2 * τ) ≤ Real.exp (-l ^ 2 * t₀) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg l])
  calc |adjKernelDt l v τ u| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')
      ≤ (C * (1 + |l|) ^ 3 * Real.exp (-l ^ 2 * τ)) * (B * X ^ q) :=
        mul_le_mul hk hsq (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (C * X ^ 3 * Real.exp (-l ^ 2 * t₀)) * (B * X ^ q) := by gcongr
    _ = C * B * (X ^ (q + 3) * Real.exp (-l ^ 2 * t₀)) := by rw [pow_add]; ring

/-- **Joint continuity of the time-derivative cylinder kernels** on `[t₀, 1] × [-A, A]²`. -/
theorem continuousOn_apsCylinderKernelAdjDt_time {t₀ : ℝ} (ht₀ : 0 < t₀) (A : ℝ) :
    ContinuousOn (fun w : ℝ × (ℝ × Y) × (ℝ × Y) => apsCylinderKernelAdjDt WY h oY w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Icc (-A) A ∧ w.2.2.1 ∈ Icc (-A) A} ∧
      ContinuousOn (fun w : ℝ × (ℝ × Y) × (ℝ × Y) =>
          apsCylinderKernelOddAdjDt WY h oY w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Icc (-A) A ∧ w.2.2.1 ∈ Icc (-A) A} := by
  obtain ⟨C, hC0, hC⟩ := WY.exists_norm_pairKernel_le h
  obtain ⟨D, hD0, hD⟩ := WY.exists_norm_oddPairKernel_le h
  obtain ⟨m, hm, -, hdom⟩ := exists_adjKernelDt_dom h oY ht₀ A
  have hpos : ∀ z : ℝ × ℝ × ℝ, z ∈ {z : ℝ × ℝ × ℝ | z.1 ∈ Icc t₀ 1} → z ∈ {z | 0 < z.1} :=
    fun z hz => lt_of_lt_of_le ht₀ hz.1
  have hk := fun i => (continuousOn_apsHeatKernelAdj_tuv (evenSigEigenvalue h oY i)).2.2.mono hpos
  refine ⟨WY.continuousOn_modeKernelSeries_time h hC0 hC
      (k := fun i t u v => adjKernelDt (evenSigEigenvalue h oY i) v t u) hm hk
      fun i t ht u v y y' hu hv => hdom i t ht.1 ht.2 u v y y' (abs_le.mpr hu) (abs_le.mpr hv),
    WY.continuousOn_oddModeKernelSeries_time h hD0 hD
      (k := fun i t u v => adjKernelDt (evenSigEigenvalue h oY i) v t u) hm hk
      fun i t ht u v y y' hu hv => ?_⟩
  rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
  exact hdom i t ht.1 ht.2 u v y y' (abs_le.mpr hu) (abs_le.mpr hv)

/-- **Termwise time derivative of the cylinder kernels**: for `0 < t < 1` and `u, v ≥ 0`,
`∂_t K_t(p, q) = K^{(t)}_t(p, q)` (even and odd halves). -/
theorem hasDerivAt_apsCylinderKernelAdj_time {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (p q : ℝ × Y)
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    HasDerivAt (fun τ => apsCylinderKernelAdj WY h oY τ p q) (apsCylinderKernelAdjDt WY h oY t p q) t ∧
      HasDerivAt (fun τ => apsCylinderKernelOddAdj WY h oY τ p q)
        (apsCylinderKernelOddAdjDt WY h oY t p q) t := by
  obtain ⟨C, hC0, hC⟩ := WY.exists_norm_pairKernel_le h
  obtain ⟨D, hD0, hD⟩ := WY.exists_norm_oddPairKernel_le h
  set A := |p.1| + |q.1|
  obtain ⟨m, hm, -, hdom⟩ := exists_adjKernelDt_dom h oY (half_pos ht) A
  obtain ⟨m', hm', -, hdom'⟩ := exists_apsMode_uniform_le h oY ht ht1.le
  have hpA : |p.1| ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  have hqA : |q.1| ≤ A := le_add_of_nonneg_left (abs_nonneg _)
  set J : Set ℝ := Ioo (t / 2) 1
  have htJ : t ∈ J := ⟨by linarith, ht1⟩
  have hτpos : ∀ τ ∈ J, 0 < τ := fun τ hτ => lt_trans (half_pos ht) hτ.1
  constructor
  · refine hasDerivAt_tsum_of_isPreconnected (u := fun i => C * m i)
      (g := fun i τ => WY.modeKernelTerm h (apsHeatKernelAdj (evenSigEigenvalue h oY i) τ p.1 q.1)
        (evenSigForm h oY i) p.2 q.2)
      (g' := fun i τ => WY.modeKernelTerm h (adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1)
        (evenSigForm h oY i) p.2 q.2) (hm.mul_left C) isOpen_Ioo
      isPreconnected_Ioo (fun i τ hτ => WY.hasDerivAt_modeKernelTerm h
        (hasDerivAt_adjKernelDt _ q.1 (hτpos τ hτ) p.1) _ _ _) (fun i τ hτ => ?_) htJ ?_ htJ
    · rw [Whitney.Data.norm_modeKernelTerm]
      have hk : ‖WY.pairKernel h (evenSigForm h oY i) p.2 q.2‖ ≤
          C * (Real.sqrt (pairDensity h (evenSigForm h oY i) p.2) *
            Real.sqrt (pairDensity h (evenSigForm h oY i) q.2)) := hC (evenSigForm h oY i) p.2 q.2
      rw [← Real.sqrt_mul (pairDensity_nonneg h _ p.2)] at hk
      calc |adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            ‖WY.pairKernel h (evenSigForm h oY i) p.2 q.2‖
          ≤ |adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            (C * Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = C * (|adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) := by ring
        _ ≤ C * m i := mul_le_mul_of_nonneg_left
            (hdom i τ hτ.1.le hτ.2.le p.1 q.1 p.2 q.2 hpA hqA) hC0
    · refine Summable.of_norm_bounded (hm'.mul_left C) fun i => ?_
      rw [Whitney.Data.norm_modeKernelTerm]
      have hk : ‖WY.pairKernel h (evenSigForm h oY i) p.2 q.2‖ ≤
          C * (Real.sqrt (pairDensity h (evenSigForm h oY i) p.2) *
            Real.sqrt (pairDensity h (evenSigForm h oY i) q.2)) := hC (evenSigForm h oY i) p.2 q.2
      rw [← Real.sqrt_mul (pairDensity_nonneg h _ p.2)] at hk
      calc |apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            ‖WY.pairKernel h (evenSigForm h oY i) p.2 q.2‖
          ≤ |apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            (C * Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = C * (|apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) := by ring
        _ ≤ C * m' i := mul_le_mul_of_nonneg_left
            (hdom' i t le_rfl ht1.le p.1 q.1 p.2 q.2 hp hq).2.1 hC0
  · refine hasDerivAt_tsum_of_isPreconnected (u := fun i => D * m i)
      (g := fun i τ => WY.oddModeKernelTerm h (apsHeatKernelAdj (evenSigEigenvalue h oY i) τ p.1 q.1)
        (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2)
      (g' := fun i τ => WY.oddModeKernelTerm h
        (adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1)
        (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2) (hm.mul_left D) isOpen_Ioo
      isPreconnected_Ioo (fun i τ hτ => WY.hasDerivAt_oddModeKernelTerm h
        (hasDerivAt_adjKernelDt _ q.1 (hτpos τ hτ) p.1) _ _ _) (fun i τ hτ => ?_) htJ ?_ htJ
    · rw [Whitney.Data.norm_oddModeKernelTerm]
      have hk : ‖WY.oddPairKernel h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2‖ ≤
          D * (Real.sqrt (oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2) *
            Real.sqrt (oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) q.2)) :=
        hD (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2
      rw [← Real.sqrt_mul (oddPairDensity_nonneg h _ p.2),
        oddPairDensity_evenOddStar, oddPairDensity_evenOddStar] at hk
      calc |adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            ‖WY.oddPairKernel h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2‖
          ≤ |adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            (D * Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = D * (|adjKernelDt (evenSigEigenvalue h oY i) q.1 τ p.1| *
            Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) := by ring
        _ ≤ D * m i := mul_le_mul_of_nonneg_left
            (hdom i τ hτ.1.le hτ.2.le p.1 q.1 p.2 q.2 hpA hqA) hD0
    · refine Summable.of_norm_bounded (hm'.mul_left D) fun i => ?_
      rw [Whitney.Data.norm_oddModeKernelTerm]
      have hk : ‖WY.oddPairKernel h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2‖ ≤
          D * (Real.sqrt (oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2) *
            Real.sqrt (oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) q.2)) :=
        hD (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2
      rw [← Real.sqrt_mul (oddPairDensity_nonneg h _ p.2),
        oddPairDensity_evenOddStar, oddPairDensity_evenOddStar] at hk
      calc |apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            ‖WY.oddPairKernel h (Collar.evenOddStar h oY (evenSigForm h oY i)) p.2 q.2‖
          ≤ |apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            (D * Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = D * (|apsHeatKernelAdj (evenSigEigenvalue h oY i) t p.1 q.1| *
            Real.sqrt (pairDensity h (evenSigForm h oY i) p.2 *
              pairDensity h (evenSigForm h oY i) q.2)) := by ring
        _ ≤ D * m' i := mul_le_mul_of_nonneg_left
            (hdom' i t le_rfl ht1.le p.1 q.1 p.2 q.2 hp hq).2.1 hD0

end CylinderKernelAdjTimeDeriv

namespace Collar

section CylKernelMinusTime

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

/-- The block-diagonal time derivative of the adjoint cylinder kernel. -/
def cylBlockAdjDt (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (apsCylinderKernelAdjDt WY h oY t q q').prodMap (apsCylinderKernelOddAdjDt WY h oY t q q')

/-- **The transported time derivative** `∂_tK̃⁻_t(x, x') = Emb⁻_x ∘ ∂_tK^{cyl,adj}_t ∘ Extr_{σ x'}`. -/
def cylKernel4MinusDt (t : ℝ) (x x' : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embMinus WY WM h oY σ x).comp ((cylBlockAdjDt WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **`∂_t K̃⁻_t = cylKernel4MinusDt`** at collar points, `0 < t < 1`. -/
theorem hasDerivAt_cylKernel4Minus_time {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x x' : M)
    (hx : (σ x).2 ≤ 0) (hx' : (σ x').2 ≤ 0) :
    HasDerivAt (fun τ => cylKernel4Minus WY WM h oY c σ τ x x')
      (cylKernel4MinusDt WY WM h oY c σ t x x') t := by
  have hp : 0 ≤ (cylPoint σ x).1 := by simp only [cylPoint]; linarith
  have hq : 0 ≤ (cylPoint σ x').1 := by simp only [cylPoint]; linarith
  obtain ⟨he, ho⟩ := hasDerivAt_apsCylinderKernelAdj_time WY h oY ht ht1 _ _ hp hq
  have hB : HasDerivAt (fun τ => cylBlockAdj WY h oY τ (cylPoint σ x) (cylPoint σ x'))
      (cylBlockAdjDt WY h oY t (cylPoint σ x) (cylPoint σ x')) t := by
    have := (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
      (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n)
      (Whitney.Data.OddFibre WY.n)).hasFDerivAt.comp_hasDerivAt t (he.prodMk ho)
    exact this
  have h2 := hB.clm_comp
    (hasDerivAt_const t ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))
  have h3 := (hasDerivAt_const t (embMinus WY WM h oY σ x)).clm_comp h2
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.zero_comp,
    add_zero] at h3
  exact h3

variable {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem kcm_cylPoint_pair :
    ContinuousOn (fun w : ℝ × M × M => (w.1, cylPoint σ w.2.1, cylPoint σ w.2.2))
      {w : ℝ × M × M | w.2.1 ∈ T ∧ w.2.2 ∈ T} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hcyl : ContinuousOn (cylPoint σ) T := (hσc.snd.neg).prodMk hσc.fst
  exact continuous_fst.continuousOn.prodMk
    ((hcyl.comp (continuous_fst.comp continuous_snd).continuousOn fun w hw => hw.1).prodMk
      (hcyl.comp (continuous_snd.comp continuous_snd).continuousOn fun w hw => hw.2))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS in
/-- **Joint continuity of the `Ω⁻` kernels** `K̃⁻_t`, `∂_uK̃⁻_t` on `[t₀, 1] ×` collar. -/
theorem continuousOn_cylKernel4Minus_time {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) :
    ContinuousOn (fun w : ℝ × M × M => cylKernel4Minus WY WM h oY c σ w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧ (σ w.2.1).2 ≤ 0 ∧ (σ w.2.2).2 ≤ 0} ∧
      ContinuousOn (fun w : ℝ × M × M => cylKernel4MinusDu WY WM h oY c σ w.1 w.2.1 w.2.2)
        {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧ (σ w.2.1).2 ≤ 0 ∧ (σ w.2.2).2 ≤ 0} := by
  obtain ⟨k0, k1, k2, k3⟩ := continuousOn_apsCylinderKernelAdj_time WY h oY ht₀ ht₀1
  have hmaps : Set.MapsTo (fun w : ℝ × M × M => (w.1, cylPoint σ w.2.1, cylPoint σ w.2.2))
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧ (σ w.2.1).2 ≤ 0 ∧ (σ w.2.2).2 ≤ 0}
      {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} := fun w hw => by
    refine ⟨hw.1, ?_, ?_⟩
    · show (0 : ℝ) ≤ -(σ w.2.1).2
      linarith [hw.2.2.1]
    · show (0 : ℝ) ≤ -(σ w.2.2).2
      linarith [hw.2.2.2]
  have hpair := (kcm_cylPoint_pair σ hσ).mono
    (t := {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧ (σ w.2.1).2 ≤ 0 ∧ (σ w.2.2).2 ≤ 0})
    fun w hw => show w.2.1 ∈ T ∧ w.2.2 ∈ T from hw.2.1
  have hprod := (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous
  refine ⟨continuousOn_transport_time WY WM h oY.opposite c σ hS hc hT hσ hσS (fun w hw => hw.2.1)
      (B := fun t q q' => cylBlockAdj WY h oY t q q') ?_,
    continuousOn_transport_time WY WM h oY.opposite c σ hS hc hT hσ hσS (fun w hw => hw.2.1)
      (B := fun t q q' => cylBlockAdjDu WY h oY t q q') ?_⟩
  · exact hprod.comp_continuousOn ((k0.comp hpair hmaps).prodMk (k1.comp hpair hmaps))
  · exact hprod.comp_continuousOn ((k2.comp hpair hmaps).prodMk (k3.comp hpair hmaps))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS in
/-- **Joint continuity of the transported time derivative** `∂_tK̃⁻_t` on `[t₀, 1] ×` collar
points with `u ≤ A`. -/
theorem continuousOn_cylKernel4MinusDt_time {t₀ : ℝ} (ht₀ : 0 < t₀) (A : ℝ) :
    ContinuousOn (fun w : ℝ × M × M => cylKernel4MinusDt WY WM h oY c σ w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧
        ((σ w.2.1).2 ≤ 0 ∧ -A ≤ (σ w.2.1).2) ∧ ((σ w.2.2).2 ≤ 0 ∧ -A ≤ (σ w.2.2).2)} := by
  obtain ⟨k0, k1⟩ := continuousOn_apsCylinderKernelAdjDt_time WY h oY ht₀ A
  have hmaps : Set.MapsTo (fun w : ℝ × M × M => (w.1, cylPoint σ w.2.1, cylPoint σ w.2.2))
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧
        ((σ w.2.1).2 ≤ 0 ∧ -A ≤ (σ w.2.1).2) ∧ ((σ w.2.2).2 ≤ 0 ∧ -A ≤ (σ w.2.2).2)}
      {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Icc (-A) A ∧ w.2.2.1 ∈ Icc (-A) A} := fun w hw => by
    refine ⟨hw.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show -A ≤ -(σ w.2.1).2
      linarith [hw.2.2.1.1, hw.2.2.1.2]
    · show -(σ w.2.1).2 ≤ A
      linarith [hw.2.2.1.2]
    · show -A ≤ -(σ w.2.2).2
      linarith [hw.2.2.2.1, hw.2.2.2.2]
    · show -(σ w.2.2).2 ≤ A
      linarith [hw.2.2.2.2]
  have hpair := (kcm_cylPoint_pair σ hσ).mono
    (t := {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ T ∧ w.2.2 ∈ T) ∧
        ((σ w.2.1).2 ≤ 0 ∧ -A ≤ (σ w.2.1).2) ∧ ((σ w.2.2).2 ≤ 0 ∧ -A ≤ (σ w.2.2).2)})
    fun w hw => show w.2.1 ∈ T ∧ w.2.2 ∈ T from hw.2.1
  have hprod := (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous
  exact continuousOn_transport_time WY WM h oY.opposite c σ hS hc hT hσ hσS (fun w hw => hw.2.1)
    (B := fun t q q' => cylBlockAdjDt WY h oY t q q')
    (hprod.comp_continuousOn ((k0.comp hpair hmaps).prodMk (k1.comp hpair hmaps)))

end CylKernelMinusTime

end Collar

end IndexTheory
