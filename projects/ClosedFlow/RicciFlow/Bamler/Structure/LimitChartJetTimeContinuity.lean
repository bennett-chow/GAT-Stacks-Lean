/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabTraceIdentityProof
import RicciFlow.Bamler.Structure.Thm1569TensorFatouProof
import RicciFlow.Bamler.Structure.ConvergenceChartJointFormSmoothProof
import RicciFlow.Geometry.Operator.Family.WithinRegularity

/-! # Joint 2-jets of the limit potential on a regular chart, and time continuity (J718)

Bamler II (arXiv:2008.09298v2) Theorem 9.12(a), (f): the regular part of a metric flow is a
smooth Ricci flow space-time and `K(x₀; ·)` is smooth and positive on `ℛ_{< 𝔱(x₀)}`. Used in
Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) Theorem 15.69 (`Thm_limit_from_selfsimilar`,
proof second paragraph, l.5607–5614).

Shared jet transport. On a regular chart `c` of a metric flow pair (times order-connected, no
least time), on the chart time set
`limitChartJetTimes c x₀ = {t ∈ c.openTimes | t < 𝔱(x₀)} ∩ interior c.times`:

* `limitChartJetTimes_metric_contMDiffOn`: the chart metric `(t, q) ↦ g_t(q)` is jointly smooth
  (`isRicciFlowOn_contMDiffOn_interior`);
* `limitChartPotential_contMDiffOn`: the chart potential
  `(t, q) ↦ f(c(q, t)) = -log K(x₀; c(q, t)) - (n/2) log(4π(𝔱(x₀) - t))`
  (`limitChartPotential`, equal to `thm1569Potential` on chart slices,
  `limitChartPotential_of_mem`) is jointly smooth (`contMDiffOn_regularPartHeatKernel`,
  `thm1569ChartKernel_pos`).

Consequences:

* (2b-C) `limitChartTraceTimeContinuity : LimitChartTraceTimeContinuityStatement`, proved: the
  actual scalar curvature and Laplacian are jointly smooth for jointly smooth metric and function
  families (`contMDiffOn_scalar_of_joint_metric`, `contMDiffOn_laplacian_of_joint_metric_within`).
* (T-2-C) `thm1569ChartFrameDefectTimeContinuity_of_joint` over the generic child
  (T-2-C-j) `FrameDefectJointTimeContinuityStatement` (jointly smooth metric and function
  families give a frame defect continuous in time at a fixed point).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), unproved (g)-type
Statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall`
lemma, `Box216BridgeTransport`, `Thm1569TensorStatement`, `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`,
spine box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Jets

variable {I : Set ℝ}

/-- **The chart time set of the jet transport**: relatively open chart times before `𝔱(x₀)` in
the interior of the chart interval. -/
def limitChartJetTimes {F : MetricFlow.{u} I} (c : F.RegularChart) (x₀ : F.SpaceTime) :
    Set ℝ :=
  {t | t ∈ c.openTimes ∧ t < x₀.time} ∩ interior c.times

/-- **The chart potential** `(t, q) ↦ -log K(x₀; c(q, t)) - (n/2) log(4π(𝔱(x₀) - t))`
(the kernel extended by `0` off the chart interval). -/
def limitChartPotential (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) (c : F.RegularChart)
    (t : ℝ) (q : c.Carrier) : ℝ :=
  -Real.log (c.chartValue (F.regularPartHeatKernel x₀) t q) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - t))

/-- On a chart slice the chart potential is `thm1569Potential`. -/
theorem limitChartPotential_of_mem (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) {t : ℝ} (ht : t ∈ c.times) :
    limitChartPotential F n x₀ c t =
      fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨t, ht⟩)) := by
  funext q
  simp only [limitChartPotential, thm1569Potential, c.chartValue_of_mem _ ht]
  rfl

/-- **Joint smoothness of the chart metric** on the jet time set. -/
theorem limitChartJetTimes_metric_contMDiffOn {F : MetricFlow.{u} I} (c : F.RegularChart)
    (x₀ : F.SpaceTime) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim))
      ((𝓡 c.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) →L[ℝ]
        EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × c.Carrier => (⟨p.2, (c.metric p.1).inner p.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 c.dim) x →L[ℝ] TangentSpace (𝓡 c.dim) x →L[ℝ] ℝ)))
      (limitChartJetTimes c x₀ ×ˢ univ) :=
  (isRicciFlowOn_contMDiffOn_interior c.isRicciFlowOn).mono
    (prod_mono inter_subset_right subset_rfl)

/-- **Joint smoothness of the chart potential** on the jet time set (Bamler II Thm 9.12(f)). -/
theorem limitChartPotential_contMDiffOn {I₀ : Set ℝ} (P : MetricFlowPair.{u} I₀)
    (hI : P.times.OrdConnected) (hIl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (n : ℕ)
    (x₀ : P.flow.SpaceTime) (c : P.flow.RegularChart) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (limitChartPotential P.flow n x₀ c))
      (limitChartJetTimes c x₀ ×ˢ univ) := by
  have hK := (contMDiffOn_regularPartHeatKernel hI hIl c x₀).mono
    (prod_mono (inter_subset_left (t := interior c.times)) subset_rfl)
  intro z hz
  have hzt : z.1 ∈ c.openTimes := hz.1.1.1
  have hzx : z.1 < x₀.time := hz.1.1.2
  have hpos : 0 < c.chartValue (P.flow.regularPartHeatKernel x₀) z.1 z.2 := by
    rw [c.chartValue_of_mem _ hzt.1]
    exact thm1569ChartKernel_pos P hI hIl x₀ c hzt hzx z.2
  have hKz := hK z hz
  have hlog := ContDiffAt.comp_contMDiffWithinAt (x := z)
    (f := fun q : ℝ × c.Carrier => c.chartValue (P.flow.regularPartHeatKernel x₀) q.1 q.2)
    (Real.contDiffAt_log.2 hpos.ne') hKz
  have hτ : 0 < 4 * Real.pi * ((x₀.time : ℝ) - z.1) := by
    have := Real.pi_pos
    have : 0 < (x₀.time : ℝ) - z.1 := sub_pos.2 hzx
    positivity
  have htime : ContDiffAt ℝ ∞
      (fun t : ℝ => (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - t))) z.1 :=
    contDiffAt_const.mul ((Real.contDiffAt_log.2 hτ.ne').comp z.1
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)))
  have htime' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × c.Carrier =>
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - q.1)))
      (limitChartJetTimes c x₀ ×ˢ univ) z :=
    (htime.contMDiffAt.comp z contMDiffAt_fst).contMDiffWithinAt
  exact hlog.neg.sub htime'

end Jets

/-! ## (2b-C) -/

section Trace

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- **(2b-C) `LimitChartTraceTimeContinuityStatement`, proved.** On the jet time set the chart
metric and potential are jointly smooth, so `R(g_t)(p) + Δ_{g_t} f_t(p)` is continuous in `t`
there; `s` lies in it (`𝓝[≤ 0] s = 𝓝 s` for `s < 0`), and so do the `σₖ` eventually. -/
theorem limitChartTraceTimeContinuity : LimitChartTraceTimeContinuityStatement.{u} := by
  intro R hR n x₀ hx₀ c s hs hs0 p σ hσ hσs
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hsint : s ∈ interior c.times := by
    rw [mem_interior_iff_mem_nhds]
    have hIic : R.times ∈ 𝓝 s := by rw [hR]; exact Iic_mem_nhds hs0
    have h := hs.2
    rwa [nhdsWithin_eq_nhds.2 hIic] at h
  have hsJ : s ∈ limitChartJetTimes c x₀ := ⟨⟨hs, by rw [hx₀]; exact hs0⟩, hsint⟩
  have hg := limitChartJetTimes_metric_contMDiffOn c x₀
  have hu := limitChartPotential_contMDiffOn R hI hIl n x₀ c
  have hV := ((contMDiffOn_scalar_of_joint_metric c.metric hg).add
    (contMDiffOn_laplacian_of_joint_metric_within c.metric hg hu)).continuousOn
  have hVt : ContinuousOn (fun t : ℝ => metricScalarAt (c.metric t) p +
      laplacian (LeviCivita (c.metric t)) (c.metric t) (limitChartPotential R.flow n x₀ c t) p)
      (limitChartJetTimes c x₀) :=
    hV.comp (f := fun t : ℝ => (t, p)) (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hσJ : Tendsto σ atTop (𝓝[limitChartJetTimes c x₀] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hσs, ?_⟩
    filter_upwards [hσs.eventually (Iio_mem_nhds hs0),
      hσs.eventually (isOpen_interior.mem_nhds hsint)] with k hk0 hkint
    exact ⟨⟨hσ k, by rw [hx₀]; exact hk0⟩, hkint⟩
  have h := (hVt s hsJ).tendsto.comp hσJ
  have heq : ∀ t (ht : t ∈ c.times), limitChartTraceValue R.flow n x₀ c ht p =
      metricScalarAt (c.metric t) p + laplacian (LeviCivita (c.metric t)) (c.metric t)
        (limitChartPotential R.flow n x₀ c t) p := by
    intro t ht
    unfold limitChartTraceValue
    rw [limitChartPotential_of_mem R.flow n x₀ c ht]
  rw [heq s hs.1]
  exact h.congr fun k => (heq (σ k) (hσ k).1).symm

end Trace

/-! ## (T-2-C) over the generic frame-defect child -/

section Frame

/-- **(T-2-C-j) Jointly smooth metric and function families give a frame defect continuous in
time.** For an open time set `J`, a smooth Riemannian family `g` and a function family `u` on
`ℝⁿ`-modelled `M`, both jointly smooth on `J ×ˢ M`, and `c` smooth on `J`, the frame defect
`|Ric(g_t) + ∇²_{g_t} u_t - c(t) g_t|²_{g_t}(p)` (`thm1569FrameDefect`) is continuous on `J` at
each fixed `p`.

*Why true.* `thm1569FrameDefect_eq_ofReal_frameNormSq` makes it `ofReal |A_t|²_{g_t}(p)`; in a
chart at `p`, `|A|² = g^{ia} g^{jb} A_{ij} A_{ab}` (`normSq0S_jointContMDiffOn`) with
`A_{ij} = Ric_{ij} + ∂_i∂_j u - Γ^k_{ij} ∂_k u - c g_{ij}`, every entry jointly smooth from the
chart Gram matrix and the chart jets of `u` (`chartRicci_joint_within`, and as in
`contMDiffOn_laplacian_of_joint_metric_within`). *Model:* flat `g`, `u = |x|²/4`, `c = 1/2`:
defect `0`. *Size:* 100–150. -/
def FrameDefectJointTimeContinuityStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ), IsOpen J →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ)))
      (J ×ˢ univ) →
    ∀ (u : ℝ → M → ℝ), ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (J ×ˢ univ) →
    ∀ (c : ℝ → ℝ), ContDiffOn ℝ ∞ c J → ∀ p : M,
      ContinuousOn (fun t => thm1569FrameDefect (g t) (u t) (c t) p) J

/-- **(T-2-C) `Thm1569ChartFrameDefectTimeContinuityStatement` over (T-2-C-j).** The chart metric
and potential are jointly smooth on the jet time set (`limitChartJetTimes_metric_contMDiffOn`,
`limitChartPotential_contMDiffOn`), which is open (`isOpen_openTimes_inter_Iio`),
`t ↦ 1/(2(𝔱(x₀) - t))` is smooth there, `s` lies in it and so do the `σₖ` eventually. -/
theorem thm1569ChartFrameDefectTimeContinuity_of_joint
    (hjoint : FrameDefectJointTimeContinuityStatement.{u}) :
    Thm1569ChartFrameDefectTimeContinuityStatement.{u} := by
  intro R hR n x₀ hx₀ c s hs hs0 p σ hσ hσs
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hsint : s ∈ interior c.times := by
    rw [mem_interior_iff_mem_nhds]
    have hIic : R.times ∈ 𝓝 s := by rw [hR]; exact Iic_mem_nhds hs0
    have h := hs.2
    rwa [nhdsWithin_eq_nhds.2 hIic] at h
  have hsJ : s ∈ limitChartJetTimes c x₀ := ⟨⟨hs, by rw [hx₀]; exact hs0⟩, hsint⟩
  have hg := limitChartJetTimes_metric_contMDiffOn c x₀
  have hu := limitChartPotential_contMDiffOn R hI hIl n x₀ c
  have hc : ContDiffOn ℝ ∞ (fun t : ℝ => 1 / (2 * ((x₀.time : ℝ) - t)))
      (limitChartJetTimes c x₀) :=
    contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
      fun t ht => (mul_pos two_pos (sub_pos.2 ht.1.2)).ne'
  have hJo : IsOpen (limitChartJetTimes c x₀) :=
    (Bamler.MetricFlow.isOpen_openTimes_inter_Iio hI hIl c x₀.time x₀.time.2).inter
      isOpen_interior
  have hVt := hjoint c.dim c.Carrier c.metric (limitChartJetTimes c x₀) hJo hg
    (limitChartPotential R.flow n x₀ c) hu _ hc p
  have hσJ : Tendsto σ atTop (𝓝[limitChartJetTimes c x₀] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hσs, ?_⟩
    filter_upwards [hσs.eventually (Iio_mem_nhds hs0),
      hσs.eventually (isOpen_interior.mem_nhds hsint)] with k hk0 hkint
    exact ⟨⟨hσ k, by rw [hx₀]; exact hk0⟩, hkint⟩
  have h := (hVt s hsJ).tendsto.comp hσJ
  rw [← limitChartPotential_of_mem R.flow n x₀ c hs.1]
  refine h.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [limitChartPotential_of_mem R.flow n x₀ c (hσ k).1]

end Frame

end RicciFlow.Bamler.Structure
