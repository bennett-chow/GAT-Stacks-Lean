import IndexTheory.Geometry.ProductNeckCylindricalEnd

/-!
# An isometric elongation of a product-neck domain

Setting of `ProductNeckCylindricalEnd`: `K ⊆ M` bounded by a product neck `c : Y × (-ε, ε) → M`.
* `neckReparam ε = endReparam ε ∘ neckKappa ε`: a diffeomorphism `ℝ ≃ (-ε, 0)` with a slope-one
  window, `neckReparam ε u = u - ε/2` for `|u| ≤ ε/8` (`neckReparam_eq`, `neckReparamDeriv_eq_one`).
* `exists_cylindricalEnd_metric_scaled`: `exists_cylindricalEnd_metric` with the mixing done on a
  scale `a` and the explicit mixing formula.
* `exists_cylindricalEnd_interior_iso`: if `c` is an isometry from `h + dt²` on the neck, then
  `int K` carries a metric `ĝ` with a cylindrical end `E(y, u) = c(y, neckReparam ε u)` and
  `ĝ = g` off `E(Y × [ε/8, ∞))`. In particular `E` is an isometry for `g` on `|u| < ε/8`, so
  `K`-side solutions and `ĝ`-solutions agree on `E(Y × (-ε/8, ε/8))`.
-/

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

section NeckReparam

/-- The cut-off `χ`: `1` on `[-ε/8, ε/8]`, `0` off `(-ε/4, ε/4)`. -/
def neckChi (ε u : ℝ) : ℝ :=
  Real.smoothTransition ((u + 2 * (ε / 8)) / (ε / 8)) *
    Real.smoothTransition ((2 * (ε / 8) - u) / (ε / 8))

theorem contDiff_neckChi (ε : ℝ) : ContDiff ℝ ∞ (neckChi ε) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.add contDiff_const).div_const _)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))

theorem neckChi_mem (ε u : ℝ) : neckChi ε u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold neckChi
  have h1 := Real.smoothTransition.nonneg ((u + 2 * (ε / 8)) / (ε / 8))
  have h2 := Real.smoothTransition.le_one ((u + 2 * (ε / 8)) / (ε / 8))
  have h3 := Real.smoothTransition.nonneg ((2 * (ε / 8) - u) / (ε / 8))
  have h4 := Real.smoothTransition.le_one ((2 * (ε / 8) - u) / (ε / 8))
  exact ⟨mul_nonneg h1 h3, (mul_le_mul h2 h4 h3 zero_le_one).trans_eq (one_mul 1)⟩

theorem neckChi_eq_one {ε u : ℝ} (hε : 0 < ε) (hu1 : -(ε / 8) ≤ u) (hu2 : u ≤ ε / 8) :
    neckChi ε u = 1 := by
  have ha : 0 < ε / 8 := by positivity
  unfold neckChi
  rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith)), one_mul]

theorem neckChi_eq_zero_of_le {ε u : ℝ} (hε : 0 < ε) (hu : u ≤ -(2 * (ε / 8))) :
    neckChi ε u = 0 := by
  have ha : 0 < ε / 8 := by positivity
  unfold neckChi
  rw [Real.smoothTransition.zero_of_nonpos (show (u + 2 * (ε / 8)) / (ε / 8) ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), zero_mul]

theorem neckChi_eq_zero_of_ge {ε u : ℝ} (hε : 0 < ε) (hu : 2 * (ε / 8) ≤ u) :
    neckChi ε u = 0 := by
  have ha : 0 < ε / 8 := by positivity
  unfold neckChi
  rw [Real.smoothTransition.zero_of_nonpos (show (2 * (ε / 8) - u) / (ε / 8) ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), mul_zero]

/-- The derivative `(σ⁻¹)'(u - ε/2)` of the inverse reparametrization, `σ = endReparam ε`. -/
def neckK1 (ε u : ℝ) : ℝ := 1 / (u + ε / 2) + 1 / (ε / 2 - u)

/-- `σ⁻¹(u - ε/2) = log(u + ε/2) - log(ε/2 - u)`. -/
def neckKappa1 (ε u : ℝ) : ℝ := Real.log (u + ε / 2) - Real.log (ε / 2 - u)

theorem neckK1_pos {ε u : ℝ} (hu1 : -(ε / 2) < u) (hu2 : u < ε / 2) :
    0 < neckK1 ε u := by
  unfold neckK1
  have h1 : 0 < u + ε / 2 := by linarith
  have h2 : 0 < ε / 2 - u := by linarith
  positivity

theorem hasDerivAt_neckKappa1 {ε u : ℝ} (hu1 : -(ε / 2) < u) (hu2 : u < ε / 2) :
    HasDerivAt (neckKappa1 ε) (neckK1 ε u) u := by
  have h1 : u + ε / 2 ≠ 0 := by linarith
  have h2 : ε / 2 - u ≠ 0 := by linarith
  have hd := (((hasDerivAt_id u).add_const (ε / 2)).log h1).sub
    (((hasDerivAt_const u (ε / 2)).sub (hasDerivAt_id u)).log h2)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)).congr_deriv ?_
  unfold neckK1
  simp only [id, Pi.sub_apply]
  ring

/-- The derivative of the reparametrization: `χ σ⁻¹' + (1 - χ)`. -/
def neckKd (ε u : ℝ) : ℝ := neckChi ε u * neckK1 ε u + (1 - neckChi ε u)

theorem contDiff_neckKd {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (neckKd ε) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h1 : u < -(2 * (ε / 8))
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with v hv
    unfold neckKd
    rw [neckChi_eq_zero_of_le hε (le_of_lt hv)]
    ring
  by_cases h2 : 2 * (ε / 8) < u
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h2] with v hv
    unfold neckKd
    rw [neckChi_eq_zero_of_ge hε (le_of_lt hv)]
    ring
  have h1' := not_lt.mp h1
  have h2' := not_lt.mp h2
  have hK : ContDiffAt ℝ ∞ (neckK1 ε) u :=
    (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const)
      (ne_of_gt (by simp only [id_eq]; linarith))).add
      (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
        (ne_of_gt (by linarith)))
  exact (((contDiff_neckChi ε).contDiffAt.mul hK).add
    (contDiffAt_const.sub (contDiff_neckChi ε).contDiffAt))

theorem neckKd_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < neckKd ε u := by
  have hχ := neckChi_mem ε u
  by_cases h1 : u ≤ -(2 * (ε / 8))
  · unfold neckKd
    rw [neckChi_eq_zero_of_le hε h1]
    norm_num
  by_cases h2 : 2 * (ε / 8) ≤ u
  · unfold neckKd
    rw [neckChi_eq_zero_of_ge hε h2]
    norm_num
  have h1' := not_le.mp h1
  have h2' := not_le.mp h2
  have hK := neckK1_pos (ε := ε) (u := u) (by linarith) (by linarith)
  unfold neckKd
  rcases eq_or_lt_of_le hχ.1 with h | h
  · rw [← h]
    norm_num
  · nlinarith [hχ.2]

/-- The reparametrization of the line, `κ(u) = ∫₀ᵘ κ'`. -/
def neckKappa (ε u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, neckKd ε v

theorem hasDerivAt_neckKappa {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (neckKappa ε) (neckKd ε u) u :=
  ((contDiff_neckKd hε).continuous.integral_hasStrictDerivAt 0 u).hasDerivAt

theorem contDiff_neckKappa {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (neckKappa ε) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun u => (hasDerivAt_neckKappa hε u).differentiableAt, ?_⟩
  rw [show deriv (neckKappa ε) = neckKd ε from funext fun u => (hasDerivAt_neckKappa hε u).deriv]
  exact contDiff_neckKd hε

theorem strictMono_neckKappa {ε : ℝ} (hε : 0 < ε) : StrictMono (neckKappa ε) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_neckKappa hε u).deriv]
    exact neckKd_pos hε u

theorem neckKappa_eq {ε u : ℝ} (hε : 0 < ε) (hu1 : -(ε / 8) ≤ u) (hu2 : u ≤ ε / 8) :
    neckKappa ε u = neckKappa1 ε u := by
  have h0 : neckKappa1 ε 0 = 0 := by
    unfold neckKappa1
    rw [zero_add, sub_zero, sub_self]
  have hsub : Set.uIcc (0 : ℝ) u ⊆ Set.Icc (-(ε / 8)) (ε / 8) := by
    intro x hx
    rcases le_total 0 u with h | h
    · rw [Set.uIcc_of_le h] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [Set.uIcc_of_ge h] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold neckKappa
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := neckKappa1 ε) (fun x hx => ?_)
    ((contDiff_neckKd hε).continuous.intervalIntegrable _ _), h0, sub_zero]
  have hx' := hsub hx
  have hd := hasDerivAt_neckKappa1 (ε := ε) (u := x) (by linarith [hx'.1]) (by linarith [hx'.2])
  have hk : neckKd ε x = neckK1 ε x := by
    unfold neckKd
    rw [neckChi_eq_one hε hx'.1 hx'.2]
    ring
  rw [hk]
  exact hd

theorem neckKappa_of_ge {ε u : ℝ} (hε : 0 < ε) (hu : 2 * (ε / 8) ≤ u) :
    neckKappa ε u = neckKappa ε (2 * (ε / 8)) + (u - 2 * (ε / 8)) := by
  have hc := (contDiff_neckKd hε).continuous
  unfold neckKappa
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * (ε / 8)))
    (hc.intervalIntegrable (2 * (ε / 8)) u)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => ?_),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [Set.uIcc_of_le hu] at hx
  show neckKd ε x = 1
  unfold neckKd
  rw [neckChi_eq_zero_of_ge hε hx.1]
  ring

theorem neckKappa_of_le {ε u : ℝ} (hε : 0 < ε) (hu : u ≤ -(2 * (ε / 8))) :
    neckKappa ε u = neckKappa ε (-(2 * (ε / 8))) + (u + 2 * (ε / 8)) := by
  have hc := (contDiff_neckKd hε).continuous
  unfold neckKappa
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (-(2 * (ε / 8)))) (hc.intervalIntegrable (-(2 * (ε / 8))) u)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => ?_),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · ring
  rw [Set.uIcc_of_ge hu] at hx
  show neckKd ε x = 1
  unfold neckKd
  rw [neckChi_eq_zero_of_le hε hx.2]
  ring

theorem surjective_neckKappa {ε : ℝ} (hε : 0 < ε) : Function.Surjective (neckKappa ε) := by
  refine (contDiff_neckKappa hε).continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨max (2 * (ε / 8))
      (b - neckKappa ε (2 * (ε / 8)) + 2 * (ε / 8)), fun u hu => ?_⟩
    rw [neckKappa_of_ge hε ((le_max_left _ _).trans hu)]
    linarith [(le_max_right _ _).trans hu]
  · refine Filter.tendsto_atBot_atBot.mpr fun b => ⟨min (-(2 * (ε / 8)))
      (b - neckKappa ε (-(2 * (ε / 8))) - 2 * (ε / 8)), fun u hu => ?_⟩
    rw [neckKappa_of_le hε (hu.trans (min_le_left _ _))]
    linarith [hu.trans (min_le_right _ _)]

/-- **A neck reparametrization with a slope-one window**: `φ = σ ∘ κ : ℝ ≃ (-ε, 0)` with
`φ(u) = u - ε/2` on `[-ε/8, ε/8]` (`σ = endReparam ε`). -/
def neckReparam (ε u : ℝ) : ℝ := endReparam ε (neckKappa ε u)

/-- The derivative of `neckReparam`. -/
def neckReparamDeriv (ε u : ℝ) : ℝ :=
  ε * Real.exp (neckKappa ε u) / (1 + Real.exp (neckKappa ε u)) ^ 2 * neckKd ε u

theorem neckReparam_mem {ε : ℝ} (hε : 0 < ε) (u : ℝ) : neckReparam ε u ∈ Set.Ioo (-ε) 0 :=
  endReparam_mem hε _

theorem neckReparam_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (neckReparam ε) :=
  (endReparam_strictMono hε).comp (strictMono_neckKappa hε)

theorem contDiff_neckReparam {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (neckReparam ε) :=
  (contDiff_endReparam ε).comp (contDiff_neckKappa hε)

theorem hasDerivAt_neckReparam {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (neckReparam ε) (neckReparamDeriv ε u) u :=
  (hasDerivAt_endReparam ε (neckKappa ε u)).comp u (hasDerivAt_neckKappa hε u)

theorem neckReparamDeriv_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < neckReparamDeriv ε u :=
  mul_pos (deriv_endReparam_pos hε _) (neckKd_pos hε u)

theorem neckReparam_surjOn {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Ioo (-ε) 0) :
    ∃ u, neckReparam ε u = t := by
  obtain ⟨s, hs⟩ := endReparam_surjOn hε ht
  obtain ⟨u, rfl⟩ := surjective_neckKappa hε s
  exact ⟨u, hs⟩

/-- **The slope-one window**: `φ(u) = u - ε/2` for `|u| ≤ ε/8`. -/
theorem neckReparam_eq {ε u : ℝ} (hε : 0 < ε) (hu1 : -(ε / 8) ≤ u) (hu2 : u ≤ ε / 8) :
    neckReparam ε u = u - ε / 2 := by
  unfold neckReparam endReparam
  rw [neckKappa_eq hε hu1 hu2]
  unfold neckKappa1
  have h1 : 0 < u + ε / 2 := by linarith
  have h2 : 0 < ε / 2 - u := by linarith
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  have h2' : ε / 2 - u ≠ 0 := h2.ne'
  have h3 : (1 : ℝ) + (u + ε / 2) / (ε / 2 - u) = ε / (ε / 2 - u) := by
    rw [eq_div_iff h2', add_mul, div_mul_cancel₀ _ h2']
    ring
  rw [h3, neg_div, div_div_cancel₀ hε.ne']
  ring

theorem neckReparamDeriv_eq_one {ε u : ℝ} (hε : 0 < ε) (hu1 : -(ε / 8) < u) (hu2 : u < ε / 8) :
    neckReparamDeriv ε u = 1 := by
  have h1 : HasDerivAt (neckReparam ε) 1 u := by
    refine ((hasDerivAt_id u).sub_const (ε / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu1 hu2] with v hv
    exact neckReparam_eq hε hv.1.le hv.2.le
  exact (hasDerivAt_neckReparam hε u).unique h1

end NeckReparam

end IndexTheory

end

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

open IndexTheory.Topology
open DifferentialGeometry.Topology (SmoothBoundaryAtlas)
open DifferentialGeometry Set

section EndMetricScaled

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **A metric with a cylindrical end, mixing on a scale `a`.** As `exists_cylindricalEnd_metric`,
with the convex combination `χ(u) = smoothTransition(u/a + 1)` (so `g = g₀` off `c(Y × [-a, ∞))`),
and the explicit mixing formula on the image of `c`. -/
theorem exists_cylindricalEnd_metric_scaled
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (c : Y × ℝ → U)
    (hc : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ c)
    (hemb : Topology.IsOpenEmbedding c)
    (dc : ∀ p : Y × ℝ, TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (c p))
    (hdc : ∀ p v, dc p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c p v)
    (hor : ∀ p : Y × ℝ, 0 ≤ p.2 →
      Orientation.map (Fin 4) (dc p).toLinearEquiv
        ((timeFirstOrientation h oY).orientation p) = o.orientation (c p))
    (hcpt : IsCompact (c '' {p | 0 < p.2})ᶜ)
    (hcl : ∀ T : ℝ, IsClosed (c '' {p | T ≤ p.2})) {a : ℝ} (ha : 0 < a) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U,
      ∃ C : CylindricalEnd U Y g o h oY, C.toFun = c ∧
        (∀ x, x ∉ c '' {p | -a ≤ p.2} → g.inner x = g₀.inner x) ∧
        ∀ p v w, g.inner (c p) (dc p v) (dc p w) =
          Real.smoothTransition (p.2 / a + 1) * (Collar.productMetric h).inner p v w +
            (1 - Real.smoothTransition (p.2 / a + 1)) * g₀.inner (c p) (dc p v) (dc p w) := by
  classical
  have hloc : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ c := by
    intro p
    refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ p) hc.contMDiffOn ⟨dc p, ?_⟩
    ext v
    exact hdc p v
  let d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage c hloc hemb.injective
  let gcyl : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) hloc.image :=
    Diffeomorph.pullbackMetricCross (Collar.productMetric h) d.symm
  let χ : hloc.image → ℝ := fun x => Real.smoothTransition ((d.symm x).2 / a + 1)
  have hχ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      (((contMDiff_snd.comp d.symm.contMDiff).div_const a).add contMDiff_const)
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let gW := metricConvexComb gcyl (g₀.restrictOpen hloc.image) χ hχ hχ01
  have hsub : c '' {p | -a ≤ p.2} ⊆ (hloc.image : Set U) := by
    rintro _ ⟨p, -, rfl⟩
    show c p ∈ (hloc.image).1
    rw [hloc.image_coe]
    exact ⟨p, rfl⟩
  have hagree : ∀ (x : hloc.image), (x : U) ∉ c '' {p | -a ≤ p.2} →
      ∀ v w, gW.inner x v w = g₀.inner x v w := by
    intro x hx v w
    have hu : (d.symm x).2 / a + 1 ≤ 0 := by
      by_contra hn
      apply hx
      refine ⟨d.symm x, ?_, DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage_symm_apply
        c hloc hemb.injective x⟩
      show -a ≤ (d.symm x).2
      have h1 : -1 < (d.symm x).2 / a := by linarith [not_le.mp hn]
      have h2 := (lt_div_iff₀ ha).mp h1
      linarith
    have h0 : χ x = 0 := Real.smoothTransition.zero_of_nonpos hu
    rw [metricConvexComb_inner, h0, zero_smul, zero_add, sub_zero, one_smul,
      SmoothRiemannianMetric.restrictOpen_inner]
  obtain ⟨G, hG1, hG2⟩ := exists_finiteGlueMetric (J := Unit) g₀ (fun _ => hloc.image)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => gW)
    (fun _ => c '' {p | -a ≤ p.2}) (fun _ => hcl (-a)) (fun _ => hsub) (fun _ => hagree)
  have hkey : ∀ (p : Y × ℝ) (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) d.symm (d p) (dc p v) = v := by
    intro p v
    have h1 : dc p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) d p v := by
      rw [hdc, ← DifferentialGeometry.mfderiv_subtypeVal_comp]
      rfl
    have hcomp := mfderiv_comp p (d.symm.contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))
    have hid : (d.symm ∘ d : Y × ℝ → Y × ℝ) = id := funext fun q => d.symm_apply_apply q
    rw [hid, mfderiv_id] at hcomp
    rw [h1]
    exact (congrArg (fun L => L v) hcomp).symm
  have hmix : ∀ p v w, G.inner (c p) (dc p v) (dc p w) =
      Real.smoothTransition (p.2 / a + 1) * (Collar.productMetric h).inner p v w +
        (1 - Real.smoothTransition (p.2 / a + 1)) * g₀.inner (c p) (dc p v) (dc p w) := by
    intro p v w
    have h1 : G.inner (c p) = gW.inner (d p) := hG1 () (d p)
    have hχp : χ (d p) = Real.smoothTransition (p.2 / a + 1) := by
      show Real.smoothTransition ((d.symm (d p)).2 / a + 1) = _
      rw [d.symm_apply_apply]
    have e1 : gcyl.inner (d p) (dc p v) (dc p w) = (Collar.productMetric h).inner p v w :=
      (Diffeomorph.pullbackMetricCross_inner (Collar.productMetric h) d.symm (d p) (dc p v)
        (dc p w)).trans
        ((congrArg₂ (fun a b => (Collar.productMetric h).inner (d.symm (d p)) a b) (hkey p v)
          (hkey p w)).trans
          (congrArg (fun q : Y × ℝ => (Collar.productMetric h).inner q v w) (d.symm_apply_apply p)))
    have e2 : (g₀.restrictOpen hloc.image).inner (d p) (dc p v) (dc p w) =
        g₀.inner (c p) (dc p v) (dc p w) := rfl
    rw [h1]
    refine (metricConvexComb_inner gcyl (g₀.restrictOpen hloc.image) χ hχ hχ01 (d p) (dc p v)
      (dc p w)).trans ?_
    rw [hχp, smul_eq_mul, smul_eq_mul, e1, e2]
  refine ⟨G, ⟨c, hc, hemb, dc, hdc, ?_, hor, hcpt, hcl⟩, rfl, fun x hx => hG2 x fun _ => hx,
    hmix⟩
  intro p hp v w
  rw [hmix p v w, Real.smoothTransition.one_of_one_le
    (by have := div_nonneg hp ha.le; linarith)]
  ring

end EndMetricScaled

section NeckReparamMap

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] in
theorem contMDiff_neckReparamMap {ε : ℝ} (hε : 0 < ε) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Y → Y) (neckReparam ε)) :=
  contMDiff_id.prodMap (contDiff_neckReparam hε).contMDiff

omit [IsManifold (𝓡 3) ∞ Y] in
theorem mfderiv_neckReparamMap {ε : ℝ} (hε : 0 < ε) (p : Y × ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Prod.map (id : Y → Y) (neckReparam ε))
      p v = (v.1, neckReparamDeriv ε p.2 * v.2) := by
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((contDiff_neckReparam hε).contMDiff.mdifferentiableAt (by simp)), mfderiv_id,
    mfderiv_eq_fderiv, (hasDerivAt_neckReparam hε p.2).hasFDerivAt.fderiv]
  exact Prod.ext rfl (mul_comm _ _)

theorem isLocalDiffeomorph_neckReparamMap {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Y → Y) (neckReparam ε)) := by
  intro p
  refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ p) (contMDiff_neckReparamMap hε).contMDiffOn
    ⟨timeScaleEquiv _ (neckReparamDeriv_pos hε p.2).ne', ?_⟩
  ext1 v
  exact (mfderiv_neckReparamMap hε p v).symm

end NeckReparamMap


section NeckInteriorIso

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {K : Set M}

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The end map of a product neck.** Reparametrizing the inner half `Y × (-ε, 0)` of a neck
by `neckReparam ε` gives a smooth open embedding `Y × ℝ → int K` which is a local
diffeomorphism. -/
theorem exists_neckEnd_map_iso (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hin : ∀ z t, t ∈ Ioo (-ε) 0 → c (z, t) ∈ interior K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    ∃ e : Y × ℝ → interiorOpens (n := 3) (M := K),
      (∀ p, (e p).val.val = c (p.1, neckReparam ε p.2)) ∧ Topology.IsOpenEmbedding e ∧
        ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e p := by
  intro _ _ _
  have hmem : ∀ p : Y × ℝ, (p.1, neckReparam ε p.2) ∈ c.source := fun p =>
    hsrc ⟨mem_univ _, (neckReparam_mem hε p.2).1, (neckReparam_mem hε p.2).2.trans hε⟩
  have hinK : ∀ p : Y × ℝ, c (p.1, neckReparam ε p.2) ∈ interior K := fun p =>
    hin p.1 _ (neckReparam_mem hε p.2)
  let e : Y × ℝ → interiorOpens (n := 3) (M := K) := fun p =>
    ⟨⟨c (p.1, neckReparam ε p.2), interior_subset (hinK p)⟩,
      (mem_interiorOpens_iff_of_atlas C hzero _).mpr (hinK p)⟩
  have hι := isLocalDiffeomorph_interiorOpens_val C hzero
  have hf₀ : ∀ p : Y × ℝ, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (c ∘ Prod.map (id : Y → Y) (neckReparam ε)) p := fun p =>
    (isLocalDiffeomorph_neckReparamMap hε p).comp (K := 𝓡 4) (P := M)
      (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (hmem p))
  have hind : Topology.IsInducing (fun x : interiorOpens (n := 3) (M := K) => x.val.val) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hcont : Continuous e := by
    rw [hind.continuous_iff]
    exact continuous_iff_continuousAt.mpr fun p =>
      (IsLocalDiffeomorphAt.contMDiffAt (hf₀ p)).continuousAt
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      e p := fun p =>
    isLocalDiffeomorphAt_of_comp_left (hι (e p)) (hf₀ p) hcont.continuousAt
  have hinj : Function.Injective e := by
    intro p q hpq
    have h1 : c (p.1, neckReparam ε p.2) = c (q.1, neckReparam ε q.2) :=
      congrArg (fun x : interiorOpens (n := 3) (M := K) => x.val.val) hpq
    have h2 := c.toOpenPartialHomeomorph.injOn (hmem p) (hmem q) h1
    have h3 : neckReparam ε p.2 = neckReparam ε q.2 := congrArg Prod.snd h2
    have h4 : p.1 = q.1 := by
      have := congrArg Prod.fst h2
      exact this
    exact Prod.ext h4 ((neckReparam_strictMono hε).injective h3)
  refine ⟨e, fun p => rfl, ?_, hloc⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (IsLocalDiffeomorph.isOpenMap (fun p => hloc p))

/-- **Orientation of the end map.** If the neck carries the time-first orientation to `o` on its
inner half, then the end map carries it to the interior orientation of `int K`. -/
theorem neckEnd_orientation_iso [IsManifold (𝓡 4) ∞ M] (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (o : ManifoldOrientation (𝓡 4) M 4) (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (e : Y × ℝ → interiorOpens (n := 3) (M := K))
      (_he : ∀ p, (e p).val.val = c (p.1, neckReparam ε p.2))
      (hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        e p) (p : Y × ℝ),
      Orientation.map (Fin 4) ((hloc p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation p) =
      (interiorOrientation (C.orientation o)).orientation (e p) := by
  intro _ _ _ _ e he hloc p
  have hmem : (p.1, neckReparam ε p.2) ∈ c.source :=
    hsrc ⟨mem_univ _, (neckReparam_mem hε p.2).1, (neckReparam_mem hε p.2).2.trans hε⟩
  have hd := neckReparamDeriv_pos hε p.2
  -- the chain rule for `ι ∘ e = c ∘ φ`
  have hfun : (fun y : interiorOpens (n := 3) (M := K) => y.val.val) ∘ e =
      c ∘ Prod.map (id : Y → Y) (neckReparam ε) := funext fun p' => he p'
  have hval := hasMFDerivAt_val_interiorOpens (n := 3) (K := K) (e p)
  have hvalK : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (e p).val :=
    (C.contMDiff_subtype_val (e p).val).mdifferentiableAt (by simp)
  have hιd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (e p).val := by
    have h1 := mfderiv_comp (e p) hvalK hval.mdifferentiableAt
    rw [hval.mfderiv] at h1
    exact h1
  have hιmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p) :=
    hvalK.comp (e p) hval.mdifferentiableAt
  have hemd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p :=
    (hloc p).contMDiffAt.mdifferentiableAt (by simp)
  have hcmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, neckReparam ε p.2) :=
    (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hφmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : Y → Y) (neckReparam ε)) p :=
    (contMDiff_neckReparamMap hε p).mdifferentiableAt (by simp)
  have hchain : ∀ v, C.inclusionDifferentialEquiv (e p).val
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p v) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, neckReparam ε p.2)
        (timeScaleEquiv _ hd.ne' v) := by
    intro v
    have h1 := mfderiv_comp p hιmd hemd
    have h2 := mfderiv_comp p hcmd hφmd
    rw [hfun, h2, hιd] at h1
    have h3 := congrArg (fun L => L v) h1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h3
    exact h3.symm.trans (congrArg _ (mfderiv_neckReparamMap hε p v))
  -- orientations
  let Lc := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ hmem).mfderivToContinuousLinearEquiv
      (by simp)
  let dcL := ((hloc p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let inclL := (C.inclusionDifferentialEquiv (e p).val).toLinearEquiv
  have htrans : dcL.trans inclL = (timeScaleEquiv _ hd.ne').toLinearEquiv.trans Lc.toLinearEquiv :=
    LinearEquiv.ext fun v => hchain v
  have hO := C.orientation_map_inclusion o (e p).val
  apply (Orientation.map (Fin 4) inclL).injective
  have s1 : Orientation.map (Fin 4) inclL
      (Orientation.map (Fin 4) dcL ((timeFirstOrientation h oY).orientation p)) =
      Orientation.map (Fin 4) (dcL.trans inclL) ((timeFirstOrientation h oY).orientation p) :=
    (orientation_map_trans _ _ _).symm
  have s2 := congrArg (fun L => Orientation.map (Fin 4) L
    ((timeFirstOrientation h oY).orientation p)) htrans
  have s3 : Orientation.map (Fin 4)
      ((timeScaleEquiv _ hd.ne').toLinearEquiv.trans Lc.toLinearEquiv)
      ((timeFirstOrientation h oY).orientation p) =
      Orientation.map (Fin 4) Lc.toLinearEquiv (Orientation.map (Fin 4)
        (timeScaleEquiv _ hd.ne').toLinearEquiv ((timeFirstOrientation h oY).orientation p)) :=
    orientation_map_trans _ _ _
  have s4 := congrArg (Orientation.map (Fin 4) Lc.toLinearEquiv)
    (timeFirstOrientation_map_timeScale h oY p (neckReparam ε p.2) hd
      (timeScaleEquiv _ hd.ne').toLinearEquiv fun _ => rfl)
  have s5 := hor p.1 (neckReparam ε p.2) (neckReparam_mem hε p.2)
  have s6 : o.orientation (c (p.1, neckReparam ε p.2)) =
      Orientation.map (Fin 4) inclL ((interiorOrientation (C.orientation o)).orientation (e p)) := by
    rw [← he p]
    exact hO.symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))




omit [IsManifold (𝓡 3) ∞ Y] in
/-- **The chain rule for the end map**: `dι (de v) = dc (v₁, φ' v₂)`. -/
theorem neckEnd_mfderiv_iso (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (e : Y × ℝ → interiorOpens (n := 3) (M := K))
      (_he : ∀ p, (e p).val.val = c (p.1, neckReparam ε p.2))
      (_hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        e p) (p : Y × ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
          (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p)
          (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p v) =
        mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, neckReparam ε p.2)
          (v.1, neckReparamDeriv ε p.2 * v.2) := by
  intro _ _ _ _ e he hloc p v
  have hmem : (p.1, neckReparam ε p.2) ∈ c.source :=
    hsrc ⟨mem_univ _, (neckReparam_mem hε p.2).1, (neckReparam_mem hε p.2).2.trans hε⟩
  have hfun : (fun y : interiorOpens (n := 3) (M := K) => y.val.val) ∘ e =
      c ∘ Prod.map (id : Y → Y) (neckReparam ε) := funext fun p' => he p'
  have hval := hasMFDerivAt_val_interiorOpens (n := 3) (K := K) (e p)
  have hvalK : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (e p).val :=
    (C.contMDiff_subtype_val (e p).val).mdifferentiableAt (by simp)
  have hιmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p) :=
    hvalK.comp (e p) hval.mdifferentiableAt
  have hemd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p :=
    (hloc p).contMDiffAt.mdifferentiableAt (by simp)
  have hcmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, neckReparam ε p.2) :=
    (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hφmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : Y → Y) (neckReparam ε)) p :=
    (contMDiff_neckReparamMap hε p).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp p hιmd hemd
  have h2 := mfderiv_comp p hcmd hφmd
  rw [hfun, h2] at h1
  have h3 := congrArg (fun L => L v) h1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h3
  exact h3.symm.trans (congrArg _ (mfderiv_neckReparamMap hε p v))

end NeckInteriorIso

section InteriorEndIso

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **E0b for a product-neck domain.** Let `K ⊆ M` (`M` compact) be a domain bounded by a
product neck `c : Y × (-ε, ε) → M` (as in `productNeckDomain_structure`), with a smooth boundary
atlas `C` whose boundary points are `c(Y × {0})`, and suppose `c` carries the time-first
orientation of `Y × ℝ` to `o` on the inner half `Y × (-ε, 0)`. Then the interior `int K` carries a
metric `ĝ` and a cylindrical end `E` (for the interior orientation and `(Y, h, o_Y)`), with
`E(y, s) = c(y, neckReparam ε s)`, and `ĝ = g` (on `int K ⊆ M`) off `E(Y × [-1, ∞))`. -/
theorem exists_cylindricalEnd_interior_iso [CompactSpace M]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)),
      ∃ E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
          (interiorOrientation (C.orientation o)) h oY,
        (∀ p, (E.toFun p).val.val = c (p.1, neckReparam ε p.2)) ∧
        ∀ x, x ∉ E.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w) := by
  intro _ _ _ _
  have hfront := frontier_productNeckDomain c hε hsrc hK hside hfr
  have hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := fun x => by
    rw [hfront]
    exact hC x
  -- the inner half of the neck lies in the interior
  have hin : ∀ z t, t ∈ Ioo (-ε) 0 → c (z, t) ∈ interior K := by
    intro z t ht
    have hV : IsOpen (c '' (univ ×ˢ Ioo (-ε) 0)) :=
      c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hsrc ⟨mem_univ _, hw.2.1, lt_trans hw.2.2 hε⟩)
    have hVK : c '' (univ ×ˢ Ioo (-ε) 0) ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hside w.1 w.2 ⟨hw.2.1, lt_trans hw.2.2 hε⟩).mpr hw.2.2.le
    exact interior_maximal hVK hV ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hnotfr : ∀ z, c (z, 0) ∉ interior K := by
    intro z hz
    have h1 : c (z, 0) ∈ frontier K := by
      rw [hfront]
      exact ⟨z, rfl⟩
    exact h1.2 hz
  obtain ⟨e, he, hemb, hloc⟩ := exists_neckEnd_map_iso C hzero c hε hsrc hin
  have hι := isLocalDiffeomorph_interiorOpens_val C hzero
  let ι : interiorOpens (n := 3) (M := K) → M := fun y => y.val.val
  have hιinj : Function.Injective ι := fun a b hab =>
    Subtype.val_injective (Subtype.val_injective hab)
  have hιemb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hint : ∀ x : interiorOpens (n := 3) (M := K), ι x ∈ interior K := fun x =>
    (mem_interiorOpens_iff_of_atlas C hzero x.val).mp x.property
  have hcmem : ∀ z t, t ∈ Ioo (-ε) ε → (z, t) ∈ c.source := fun z t ht => hsrc ⟨mem_univ z, ht⟩
  -- from a point of the neck in the interior back to the end map
  have hback : ∀ (x : interiorOpens (n := 3) (M := K)) z t, t ∈ Ioo (-ε) ε → ι x = c (z, t) →
      t < 0 ∧ ∃ s, neckReparam ε s = t ∧ e (z, s) = x := by
    intro x z t ht hx
    have htle : t ≤ 0 := (hside z t ht).mp (hx ▸ interior_subset (hint x))
    have htne : t ≠ 0 := by
      rintro rfl
      exact hnotfr z (hx ▸ hint x)
    have htlt : t < 0 := lt_of_le_of_ne htle htne
    obtain ⟨s, hs⟩ := neckReparam_surjOn hε ⟨ht.1, htlt⟩
    refine ⟨htlt, s, hs, hιinj ?_⟩
    show (e (z, s)).val.val = ι x
    rw [he, hx]
    exact congrArg (fun r => c (z, r)) hs
  -- closed far parts
  have hcl : ∀ T : ℝ, IsClosed (e '' {p | T ≤ p.2}) := by
    intro T
    have hS : IsCompact (c '' (univ ×ˢ Icc (neckReparam ε T) 0)) := by
      refine (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        (c.contMDiffOn_toFun.continuousOn.mono ?_)
      rintro ⟨z, t⟩ ⟨-, ht⟩
      exact hcmem z t ⟨lt_of_lt_of_le (neckReparam_mem hε T).1 ht.1, lt_of_le_of_lt ht.2 hε⟩
    have heq : e '' {p | T ≤ p.2} = ι ⁻¹' (c '' (univ ×ˢ Icc (neckReparam ε T) 0)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(p.1, neckReparam ε p.2), ⟨mem_univ _,
          (neckReparam_strictMono hε).monotone hp, (neckReparam_mem hε p.2).2.le⟩, (he p).symm⟩
      · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hx⟩
        obtain ⟨-, s, hs, hes⟩ := hback x z t
          ⟨lt_of_lt_of_le (neckReparam_mem hε T).1 ht.1, lt_of_le_of_lt ht.2 hε⟩ hx.symm
        refine ⟨(z, s), ?_, hes⟩
        show T ≤ s
        rw [← (neckReparam_strictMono hε).le_iff_le, hs]
        exact ht.1
    rw [heq]
    exact hS.isClosed.preimage hιemb.continuous
  -- compact complement of the end
  have hcpt : IsCompact (e '' {p | 0 < p.2})ᶜ := by
    rw [hιemb.isCompact_iff]
    have hO : IsOpen (c '' (univ ×ˢ Ioo (neckReparam ε 0) ε)) :=
      c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hcmem w.1 w.2 ⟨lt_trans (neckReparam_mem hε 0).1 hw.2.1, hw.2.2⟩)
    have hB : IsCompact (K ∩ (c '' (univ ×ˢ Ioo (neckReparam ε 0) ε))ᶜ) :=
      hK.isCompact.inter_right hO.isClosed_compl
    have hset : ι '' (e '' {p | 0 < p.2})ᶜ =
        K ∩ (c '' (univ ×ˢ Ioo (neckReparam ε 0) ε))ᶜ := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨interior_subset (hint x), ?_⟩
        rintro ⟨⟨y, t⟩, ⟨-, ht⟩, hyt⟩
        obtain ⟨-, s, hs, hes⟩ := hback x y t
          ⟨lt_trans (neckReparam_mem hε 0).1 ht.1, ht.2⟩ hyt.symm
        apply hx
        refine ⟨(y, s), ?_, hes⟩
        show 0 < s
        rw [← (neckReparam_strictMono hε).lt_iff_lt, hs]
        exact ht.1
      · rintro ⟨hzK, hzc⟩
        have hzi : z ∈ interior K := by
          refine (mem_interior_iff_notMem_frontier hzK).mpr fun hzf => ?_
          rw [hfront] at hzf
          obtain ⟨y, rfl⟩ := hzf
          exact hzc ⟨(y, 0), ⟨mem_univ _, (neckReparam_mem hε 0).2, hε⟩, rfl⟩
        refine ⟨⟨⟨z, hzK⟩, (mem_interiorOpens_iff_of_atlas C hzero ⟨z, hzK⟩).mpr hzi⟩, ?_, rfl⟩
        rintro ⟨p, hp, hpe⟩
        apply hzc
        refine ⟨(p.1, neckReparam ε p.2), ⟨mem_univ _, (neckReparam_strictMono hε) hp,
          lt_trans (neckReparam_mem hε p.2).2 hε⟩, ?_⟩
        have h1 := congrArg ι hpe
        rw [← he p]
        exact h1
    rw [hset]
    exact hB
  have hcont : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e := fun p =>
    (hloc p).contMDiffAt
  let g₀ := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g ι hι
    hιinj
  have hg0 : ∀ (x : interiorOpens (n := 3) (M := K)) (v w : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x), g₀.inner x v w =
        g.inner x.val.val (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w) := fun x v w =>
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g ι hι
      hιinj x v w
  obtain ⟨ĝ, E, hE, hagree, hmix⟩ := exists_cylindricalEnd_metric_scaled g₀
    (interiorOrientation (C.orientation o)) h oY e hcont hemb
    (fun p => (hloc p).mfderivToContinuousLinearEquiv (by simp)) (fun p v => rfl)
    (fun p _ => neckEnd_orientation_iso C c hε hsrc o h oY hor e he hloc p) hcpt hcl
    (a := ε / 16) (by positivity)
  refine ⟨ĝ, E, fun p => by rw [hE]; exact he p, fun x hx v w => ?_⟩
  rw [hE] at hx
  refine Eq.trans ?_ (hg0 x v w)
  by_cases hx2 : x ∈ e '' {p | -(ε / 16) ≤ p.2}
  · obtain ⟨p, hp, rfl⟩ := hx2
    have hp1 : -(ε / 16) ≤ p.2 := hp
    have hp2 : p.2 < ε / 8 := by
      by_contra hn
      exact hx ⟨p, not_lt.mp hn, rfl⟩
    have hd1 : neckReparamDeriv ε p.2 = 1 :=
      neckReparamDeriv_eq_one hε (by linarith) hp2
    set L := (hloc p).mfderivToContinuousLinearEquiv (by simp) with hLdef
    have hq : ∀ v' w', g₀.inner (e p) (L v') (L w') = (Collar.productMetric h).inner p v' w' := by
      intro v' w'
      rw [hg0]
      have c1 := neckEnd_mfderiv_iso C c hε hsrc e he hloc p v'
      have c2 := neckEnd_mfderiv_iso C c hε hsrc e he hloc p w'
      rw [hd1, one_mul] at c1 c2
      have hLv : ∀ u, L u = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p u :=
        fun u => rfl
      rw [hLv, hLv, c1, c2]
      have hmem : (p.1, neckReparam ε p.2) ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
        ⟨mem_univ _, (neckReparam_mem hε p.2).1, (neckReparam_mem hε p.2).2.trans hε⟩
      have hι' : (e p).val.val = c (p.1, neckReparam ε p.2) := he p
      rw [hι']
      refine (hiso _ hmem (v'.1, v'.2) (w'.1, w'.2)).trans ?_
      exact (Collar.productMetric_inner h _ _ _).trans (Collar.productMetric_inner h p v' w').symm
    have key : ∀ v' w', ĝ.inner (e p) (L v') (L w') = g₀.inner (e p) (L v') (L w') := by
      intro v' w'
      rw [hmix p v' w', hq v' w']
      ring
    have := key (L.symm v) (L.symm w)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  · rw [hagree x hx2]

end InteriorEndIso
end IndexTheory

end
