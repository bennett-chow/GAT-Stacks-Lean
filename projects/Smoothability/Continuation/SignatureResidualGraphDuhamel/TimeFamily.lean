import Continuation.SignatureResidualGraphDuhamel.Pointwise
import Continuation.SignatureResidualGraphDuhamel.MetricParameter
import Mathlib.Analysis.Calculus.MeanValue

/-! # L² continuity and L² time derivatives of time-dependent smooth forms

A time-dependent form is a map `σ : ℝ → DifferentialForm I M k` on a compact manifold.
Joint smoothness on an open time set `J` is expressed by smoothness of the total-space map
`(s, x) ↦ ⟨x, σ s x⟩` on `J ×ˢ univ`.

* `continuousOn_smoothFormToAlternatingL2_of_contMDiffOn`: a jointly smooth family is a
  continuous curve in the actual alternating L² space.
* `hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn`: if the pointwise time derivative
  `σ'` is jointly smooth, then the L² curve is differentiable with derivative the class of `σ'`.

The intermediate statements with explicit uniform pointwise hypotheses are public as well. -/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory Filter Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace IndexTheory.Analysis

/-- Expansion of the square of a difference for a symmetric form that is linear on the left. -/
private theorem form_sub_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ) (hsymm : ∀ u v, B u v = B v u)
    (hadd : ∀ u v w, B (u + v) w = B u w + B v w)
    (hsmul : ∀ (c : ℝ) u w, B (c • u) w = c * B u w) (a b : V) :
    B (a - b) (a - b) = B a a - 2 * B a b + B b b := by
  have e : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, hadd, hsmul, hsymm a (a + (-1 : ℝ) • b), hsymm b (a + (-1 : ℝ) • b), hadd, hadd,
    hsmul, hsmul, hsymm b a]
  ring

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
private theorem form_cauchySchwarz {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ) (hsymm : ∀ u v, B u v = B v u)
    (hadd : ∀ u v w, B (u + v) w = B u w + B v w)
    (hsmul : ∀ (c : ℝ) u w, B (c • u) w = c * B u w)
    (hpos : ∀ u, 0 ≤ B u u) (u v : V) : B u v ^ 2 ≤ B u u * B v v := by
  have h : ∀ t : ℝ, 0 ≤ B v v * (t * t) + 2 * B u v * t + B u u := by
    intro t
    have ht := hpos (u + t • v)
    rw [hadd, hsmul, hsymm u (u + t • v), hsymm v (u + t • v), hadd, hadd, hsmul, hsmul,
      hsymm v u] at ht
    have e : B v v * (t * t) + 2 * B u v * t + B u u =
        B u u + t * B u v + t * (B u v + t * B v v) := by ring
    rw [e]
    exact ht
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith [hd]

/-- A continuous linear functional may be applied under a derivative of a curve in a
topological vector space. -/
private theorem clm_hasDerivAt {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousSMul ℝ V] (ℓ : V →L[ℝ] ℝ) {c : ℝ → V} {c' : V} {s : ℝ}
    (h : HasDerivAt c c' s) : HasDerivAt (fun r => ℓ (c r)) (ℓ c') s := by
  have h1 := hasFDerivAt_iff_isLittleOTVS.mp (hasDerivAt_iff_hasFDerivAt.mp h)
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hasFDerivAt_iff_isLittleOTVS.mpr
  refine ((ℓ.isBigOTVS_fun_comp).trans_isLittleOTVS h1).congr_left ?_
  intro x
  simp only [map_sub, ContinuousLinearMap.toSpanSingleton_apply, map_smul]

/-- The mean value inequality for a curve in a finite-dimensional space, measured by a
positive semidefinite symmetric form. -/
private theorem form_meanValue {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (B : V → V → ℝ) (hsymm : ∀ u v, B u v = B v u)
    (hadd : ∀ u v w, B (u + v) w = B u w + B v w)
    (hsmul : ∀ (c : ℝ) u w, B (c • u) w = c * B u w)
    (hpos : ∀ u, 0 ≤ B u u)
    (c c' : ℝ → V) (s r D : ℝ)
    (hd : ∀ ρ ∈ Set.uIcc s r, HasDerivAt c (c' ρ) ρ)
    (hb : ∀ ρ ∈ Set.uIcc s r, B (c' ρ - c' s) (c' ρ - c' s) ≤ D) :
    B (c r - c s - (r - s) • c' s) (c r - c s - (r - s) • c' s) ≤ D * (r - s) ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = c r - c s - (r - s) • c' s := ⟨_, rfl⟩
  rw [← hw]
  let ℓ₀ : V →ₗ[ℝ] ℝ := IsLinearMap.mk' (fun v => B v w)
    ⟨fun u v => hadd u v w, fun a u => hsmul a u w⟩
  let ℓ : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ₀
  have hℓ : ∀ v, ℓ v = B v w := fun v => rfl
  let φ : ℝ → ℝ := fun ρ => ℓ (c ρ) - (ρ - s) * ℓ (c' s)
  have hφ : ∀ ρ ∈ Set.uIcc s r,
      HasDerivWithinAt φ (ℓ (c' ρ) - ℓ (c' s)) (Set.uIcc s r) ρ := by
    intro ρ hρ
    have h1 := clm_hasDerivAt ℓ (hd ρ hρ)
    have h2 : HasDerivAt (fun ρ : ℝ => (ρ - s) * ℓ (c' s)) (ℓ (c' s)) ρ := by
      simpa only [one_mul] using ((hasDerivAt_id' ρ).sub_const s).mul_const (ℓ (c' s))
    exact (h1.fun_sub h2).hasDerivWithinAt
  have hq : 0 ≤ B w w := hpos w
  have hD : 0 ≤ D := (hpos _).trans (hb s Set.left_mem_uIcc)
  have hbound : ∀ ρ ∈ Set.uIcc s r, ‖ℓ (c' ρ) - ℓ (c' s)‖ ≤ Real.sqrt (D * B w w) := by
    intro ρ hρ
    rw [← map_sub, hℓ, Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    exact (form_cauchySchwarz B hsymm hadd hsmul hpos _ _).trans
      (mul_le_mul_of_nonneg_right (hb ρ hρ) hq)
  have hmv := (convex_uIcc s r).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hval : φ r - φ s = B w w := by
    have hlw : ℓ w = ℓ (c r) - ℓ (c s) - (r - s) * ℓ (c' s) := by
      rw [hw, map_sub, map_sub, map_smul, smul_eq_mul]
    rw [← hℓ w, hlw]
    simp only [φ, sub_self, zero_mul, sub_zero]
    ring
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq] at hmv
  have hK2 : Real.sqrt (D * B w w) ^ 2 = D * B w w := Real.sq_sqrt (mul_nonneg hD hq)
  have hsq : B w w ^ 2 ≤ D * B w w * (r - s) ^ 2 := by
    have h2 := pow_le_pow_left₀ hq hmv 2
    rw [mul_pow, hK2, sq_abs] at h2
    exact h2
  by_contra hcon'
  have hcon := not_le.mp hcon'
  have hpos' : 0 < B w w := lt_of_le_of_lt (mul_nonneg hD (sq_nonneg _)) hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hpos']

/-- A continuous function that vanishes on a compact slice is uniformly small on nearby
slices. -/
private theorem eventually_forall_lt_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {h : X × Y → ℝ} {J : Set X} (hJ : IsOpen J)
    (hh : ContinuousOn h (J ×ˢ Set.univ)) {s : X} (hs : s ∈ J) (h0 : ∀ y, h (s, y) = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝 s, ∀ y, h (r, y) < ε := by
  have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s)
    (K := (Set.univ : Set Y)) (P := fun r y => h (r, y) < ε) (by
      intro y _
      have hc : ContinuousAt h (s, y) :=
        hh.continuousAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ y⟩)
      exact hc.tendsto.eventually_lt_const (by rw [h0 y]; exact hε))
  exact key.mono fun r hr y => hr y (Set.mem_univ y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

omit [FiniteDimensional ℝ E] in
private theorem form_sub_apply {k : ℕ} (α β : DifferentialForm I M k) (x : M) :
    (α - β) x = α x - β x := rfl

omit [FiniteDimensional ℝ E] in
private theorem form_smul_apply {k : ℕ} (r : ℝ) (α : DifferentialForm I M k) (x : M) :
    (r • α) x = r • α x := rfl

private local instance (x : M) (k : ℕ) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The squared exterior norm of the difference between a jointly smooth family and one of
its time slices is jointly continuous. -/
private theorem continuousOn_exterior_normSq_sub {k : ℕ} (g : SmoothRiemannianMetric I M)
    (σ : ℝ → DifferentialForm I M k) {J : Set ℝ}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (J ×ˢ Set.univ)) (s : ℝ) :
    ContinuousOn (fun z : ℝ × M => metricExteriorInnerAt g z.2 (σ z.1 z.2 - σ s z.2)
      (σ z.1 z.2 - σ s z.2)) (J ×ˢ Set.univ) := by
  have hconst : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ s z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (J ×ˢ Set.univ) :=
    ((σ s).contMDiff.comp contMDiff_snd).contMDiffOn
  have h1 := (contMDiffOn_metricExteriorInnerAt_partial g (α := fun r x => σ r x)
    (β := fun r x => σ r x) hσ hσ).continuousOn
  have h2 := (contMDiffOn_metricExteriorInnerAt_partial g (α := fun r x => σ r x)
    (β := fun _ x => σ s x) hσ hconst).continuousOn
  have h3 := (contMDiffOn_metricExteriorInnerAt_partial g (α := fun _ x => σ s x)
    (β := fun _ x => σ s x) hconst hconst).continuousOn
  refine ((h1.sub ((continuousOn_const (c := (2 : ℝ))).mul h2)).add h3).congr ?_
  intro z _
  exact form_sub_sub (metricExteriorInnerAt g z.2) (metricExteriorInnerAt_symm g z.2)
    (metricExteriorInnerAt_add_left g z.2) (metricExteriorInnerAt_smul_left g z.2) _ _

variable [CompactSpace M]

/-- Joint smoothness of a time-dependent form on an open time set gives closeness of nearby
time slices in the exterior metric, uniformly over the compact manifold. -/
theorem eventually_forall_metricExteriorInnerAt_sub_le_of_contMDiffOn {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ : ℝ → DifferentialForm I M k) {J : Set ℝ}
    (hJ : IsOpen J)
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (J ×ˢ Set.univ))
    {s : ℝ} (hs : s ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 s, ∀ y : M,
      metricExteriorInnerAt g y (σ r y - σ s y) (σ r y - σ s y) ≤ ε := by
  have h0 : ∀ y : M, (fun z : ℝ × M => metricExteriorInnerAt g z.2 (σ z.1 z.2 - σ s z.2)
      (σ z.1 z.2 - σ s z.2)) (s, y) = 0 := by
    intro y
    change metricExteriorInnerAt g y (σ s y - σ s y) (σ s y - σ s y) = 0
    rw [sub_self]
    exact metricExteriorInnerAt_zero_left g y 0
  exact (eventually_forall_lt_of_continuousOn hJ (continuousOn_exterior_normSq_sub g σ hσ s)
    hs h0 hε).mono fun r hr y => (hr y).le

variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_L2_bound (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : DifferentialForm I M k) (C : ℝ),
      (∀ x, metricExteriorInnerAt g x (α x) (α x) ≤ C) →
      ‖smoothFormToAlternatingL2 g k α‖ ^ 2 ≤ K * C :=
  ⟨(k.factorial : ℝ) * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ,
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg,
    fun α C hC => smoothFormToAlternatingL2_norm_sq_le_of_pointwise g α C hC⟩

/-- Uniform smallness of the pointwise exterior norm of the error gives convergence in the
actual alternating L² space. -/
theorem tendsto_smoothFormToAlternatingL2_of_uniform_exterior_normSq {ι : Type*}
    {l : Filter ι} {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : ι → DifferentialForm I M k) (β : DifferentialForm I M k)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ y,
      metricExteriorInnerAt g y (α i y - β y) (α i y - β y) ≤ ε) :
    Tendsto (fun i => smoothFormToAlternatingL2 g k (α i)) l
      (𝓝 (smoothFormToAlternatingL2 g k β)) := by
  obtain ⟨K, hK, hbound⟩ := exists_L2_bound g k
  rw [Metric.tendsto_nhds]
  intro η hη
  have hK1 : 0 < K + 1 := by linarith
  have hε : 0 < η ^ 2 / (2 * (K + 1)) := div_pos (pow_pos hη 2) (mul_pos two_pos hK1)
  filter_upwards [h _ hε] with i hi
  have hb := hbound (α i - β) _ (fun y => by rw [form_sub_apply]; exact hi y)
  rw [map_sub] at hb
  rw [dist_eq_norm]
  have hlt : K * (η ^ 2 / (2 * (K + 1))) < η ^ 2 := by
    have h1 : K * (η ^ 2 / (2 * (K + 1))) ≤ (K + 1) * (η ^ 2 / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    have h2 : (K + 1) * (η ^ 2 / (2 * (K + 1))) = η ^ 2 / 2 := by field_simp
    have h3 : 0 < η ^ 2 := pow_pos hη 2
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hη.le (hb.trans_lt hlt)

/-- Uniform closeness of nearby time slices in the exterior metric gives continuity of the
L² class at that time. -/
theorem continuousAt_smoothFormToAlternatingL2_of_uniform_exterior_normSq {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ : ℝ → DifferentialForm I M k) (s : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 s, ∀ y,
      metricExteriorInnerAt g y (σ r y - σ s y) (σ r y - σ s y) ≤ ε) :
    ContinuousAt (fun r => smoothFormToAlternatingL2 g k (σ r)) s :=
  tendsto_smoothFormToAlternatingL2_of_uniform_exterior_normSq g σ (σ s) h

/-- If the first-order remainder of a time-dependent form is `o(r - s)` in the exterior
metric, uniformly over the manifold, then its L² class is differentiable at `s`. -/
theorem hasDerivAt_smoothFormToAlternatingL2_of_uniform_remainder {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ : ℝ → DifferentialForm I M k)
    (τ : DifferentialForm I M k) (s : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 s, ∀ y,
      metricExteriorInnerAt g y (σ r y - σ s y - (r - s) • τ y)
        (σ r y - σ s y - (r - s) • τ y) ≤ ε * (r - s) ^ 2) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 g k (σ r))
      (smoothFormToAlternatingL2 g k τ) s := by
  obtain ⟨K, hK, hbound⟩ := exists_L2_bound g k
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hK1 : 0 < K + 1 := by linarith
  have hε : 0 < c ^ 2 / (K + 1) := div_pos (pow_pos hc 2) hK1
  filter_upwards [h _ hε] with r hr
  have hb := hbound (σ r - σ s - (r - s) • τ) _ (fun y => by
    rw [form_sub_apply, form_sub_apply, form_smul_apply]
    exact hr y)
  rw [map_sub, map_sub, map_smul] at hb
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (abs_nonneg _))).mp
  rw [mul_pow, sq_abs]
  refine hb.trans ?_
  have h1 : K * (c ^ 2 / (K + 1) * (r - s) ^ 2) ≤
      (K + 1) * (c ^ 2 / (K + 1) * (r - s) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le (sq_nonneg _))
  have h2 : (K + 1) * (c ^ 2 / (K + 1) * (r - s) ^ 2) = c ^ 2 * (r - s) ^ 2 := by
    field_simp
  linarith

/-- If a time-dependent form has pointwise time derivative `σ'` near `s`, and `σ'` is
continuous at `s` in the exterior metric uniformly over the manifold, then the L² class is
differentiable at `s` with derivative the L² class of `σ' s`. -/
theorem hasDerivAt_smoothFormToAlternatingL2_of_uniform_deriv {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ σ' : ℝ → DifferentialForm I M k) (s : ℝ)
    (hd : ∀ᶠ r in 𝓝 s, ∀ y : M, HasDerivAt (fun ρ => σ ρ y) (σ' r y) r)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 s, ∀ y,
      metricExteriorInnerAt g y (σ' r y - σ' s y) (σ' r y - σ' s y) ≤ ε) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 g k (σ r))
      (smoothFormToAlternatingL2 g k (σ' s)) s := by
  apply hasDerivAt_smoothFormToAlternatingL2_of_uniform_remainder
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hd.and (h ε hε))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr y => ?_⟩
  have hin : ∀ ρ ∈ Set.uIcc s r, dist ρ s < δ := fun ρ hρ => by
    rw [Real.dist_eq] at hr ⊢
    exact (Set.abs_sub_left_of_mem_uIcc hρ).trans_lt hr
  exact form_meanValue (metricExteriorInnerAt g y) (metricExteriorInnerAt_symm g y)
    (metricExteriorInnerAt_add_left g y) (metricExteriorInnerAt_smul_left g y)
    (metricExteriorInnerAt_self_nonneg g y) (fun ρ => σ ρ y) (fun ρ => σ' ρ y) s r ε
    (fun ρ hρ => (hball (hin ρ hρ)).1 y) (fun ρ hρ => (hball (hin ρ hρ)).2 y)

/-- **L² continuity.** A time-dependent form that is jointly smooth on an open time set is
continuous there as a curve in the actual alternating L² space. -/
theorem continuousOn_smoothFormToAlternatingL2_of_contMDiffOn {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ : ℝ → DifferentialForm I M k) {J : Set ℝ}
    (hJ : IsOpen J)
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (J ×ˢ Set.univ)) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g k (σ s)) J := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_smoothFormToAlternatingL2_of_uniform_exterior_normSq g σ s
    (fun _ hε => eventually_forall_metricExteriorInnerAt_sub_le_of_contMDiffOn g σ hJ hσ hs hε)

/-- **L² time derivative.** If the pointwise time derivative `σ'` of a time-dependent form
is jointly smooth on an open time set, then the L² class is differentiable there, with
derivative the L² class of `σ'`. -/
theorem hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn {k : ℕ}
    (g : SmoothRiemannianMetric I M) (σ σ' : ℝ → DifferentialForm I M k) {J : Set ℝ}
    (hJ : IsOpen J)
    (hσ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ' z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (J ×ˢ Set.univ))
    (hd : ∀ s ∈ J, ∀ y : M, HasDerivAt (fun r => σ r y) (σ' s y) s)
    {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 g k (σ r))
      (smoothFormToAlternatingL2 g k (σ' s)) s :=
  hasDerivAt_smoothFormToAlternatingL2_of_uniform_deriv g σ σ' s
    (Filter.eventually_of_mem (hJ.mem_nhds hs) fun r hr y => hd r hr y)
    (fun _ hε => eventually_forall_metricExteriorInnerAt_sub_le_of_contMDiffOn g σ' hJ hσ' hs hε)

end IndexTheory.Analysis
