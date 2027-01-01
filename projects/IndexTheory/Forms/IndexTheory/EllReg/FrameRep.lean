import IndexTheory.EllReg.ColumnCalculus
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Geometry.MetricFormPairingParameter
import IndexTheory.Integration.MetricFormL2Pairing

/-!
# Frame coordinates and an integrable limit of an `L²`-Cauchy sequence of forms

On a closed manifold, fix a base point `c` and the form-bundle trivialization at `c` with a basis
`b` of the model fibre. The frame `frame c i x = e.symmL x (b i)` and the coordinates
`crd c i u = (b.repr (e ⟨x, u⟩).2) i` satisfy `u = ∑ᵢ crd c i u • frame c i x` over the base set,
and on a compact part `K₀` of the base set coordinates and frame are bounded by the metric norm.

`exists_frame_limit`: for a sequence of smooth forms which is Cauchy in `L²`, the functions
`x ↦ ⟨αₙ x, frame c i x⟩` converge in `L¹(K₀)` to integrable functions `f i`.
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section L1Limit

/-- **An `L¹`-Cauchy sequence of integrable functions has an integrable limit.** -/
theorem exists_integrable_limit_of_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} (hu : ∀ n, Integrable (u n) μ)
    (hc : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀, ∫ x, |u n x - u k x| ∂μ ≤ ε) :
    ∃ f : X → ℝ, Integrable f μ ∧ Tendsto (fun n => ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0) := by
  let U : ℕ → X →₁[μ] ℝ := fun n => (hu n).toL1 (u n)
  have hdist : ∀ n k, dist (U n) (U k) = ∫ x, |u n x - u k x| ∂μ := by
    intro n k
    rw [dist_eq_norm, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm ((hu n).sub (hu k)).aestronglyMeasurable]
    rfl
  have hcs : CauchySeq U := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hc (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [hdist]
    linarith [hn₀ n hn n₀ le_rfl]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨F, L1.integrable_coeFn F, ?_⟩
  have h : ∀ n, ∫ x, |u n x - F x| ∂μ = dist (U n) F := by
    intro n
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(hu n).coeFn_toL1, Lp.coeFn_sub (U n) F] with x h1 h2
    rw [h2, Pi.sub_apply, h1, Real.norm_eq_abs]
  simp_rw [h]
  exact tendsto_iff_dist_tendsto_zero.mp hF

end L1Limit

section Frame

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance frameFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- A basis of the model fibre of degree-`m` forms. -/
abbrev fibreBasis (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.Basis (Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  Module.finBasis ℝ _

/-- The `i`-th frame section of the form-bundle trivialization at `c`. -/
def frame (c : M) (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  (formTriv (m := m) (E := E) c).symmL ℝ x (fibreBasis m E i)

/-- The `i`-th coordinate of a fibre vector in the frame at `c`. -/
def crd (c : M) (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) {x : M}
    (u : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) : ℝ :=
  (fibreBasis m E).repr ((formTriv (m := m) (E := E) c ⟨x, u⟩).2) i

theorem crd_smul (c : M) (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) (r : ℝ)
    (u : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) : crd c i (r • u) = r * crd c i u := by
  rw [crd, crd, ((formTriv (m := m) (E := E) c).linear ℝ hx).map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

theorem crd_add (c : M) (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet)
    (u v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) : crd c i (u + v) = crd c i u + crd c i v := by
  rw [crd, crd, crd, ((formTriv (m := m) (E := E) c).linear ℝ hx).map_add, map_add,
    Finsupp.add_apply]

theorem crd_frame (c : M) (i j : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) :
    crd c i (frame c j x) = if i = j then 1 else 0 := by
  simp [crd, frame, Trivialization.symmL_apply _ hx, Trivialization.apply_mk_symm _ hx,
    Finsupp.single_apply, eq_comm]

theorem sum_crd_smul_frame (c : M) {x : M} (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet)
    (u : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    ∑ i, crd c i u • frame c i x = u := by
  simp only [crd, frame]
  set v := (formTriv (m := m) (E := E) c ⟨x, u⟩).2
  have h1 : ∑ i, (fibreBasis m E).repr v i •
      (formTriv (m := m) (E := E) c).symmL ℝ x (fibreBasis m E i) =
      (formTriv (m := m) (E := E) c).symmL ℝ x
        (∑ i, (fibreBasis m E).repr v i • fibreBasis m E i) := by
    rw [map_sum]
    simp only [map_smul]
  rw [h1, Module.Basis.sum_repr, Trivialization.symmL_apply _ hx,
    Trivialization.symm_apply_apply_mk _ hx]

theorem mei_smul_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (r : ℝ)
    (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (r • β) = r * metricExteriorInnerAt g x α β := by
  rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]

theorem mei_add_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (α β γ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (β + γ) =
      metricExteriorInnerAt g x α β + metricExteriorInnerAt g x α γ := by
  rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_add_left,
    metricExteriorInnerAt_symm g x β, metricExteriorInnerAt_symm g x γ]

theorem mei_sub_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (α β γ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (α - β) γ =
      metricExteriorInnerAt g x α γ - metricExteriorInnerAt g x β γ := by
  rw [sub_eq_add_neg, metricExteriorInnerAt_add_left, ← neg_one_smul ℝ β,
    metricExteriorInnerAt_smul_left]
  ring

theorem mei_sum_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {ι : Type*}
    (S : Finset ι) (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (β : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (∑ i ∈ S, β i) = ∑ i ∈ S, metricExteriorInnerAt g x α (β i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := mei_smul_right g x 0 α 0
    rw [zero_smul, zero_mul] at h
    exact h
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mei_add_right, ih]

theorem abs_mei_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    |metricExteriorInnerAt g x α β| ≤
      Real.sqrt (metricExteriorInnerAt g x α α) * Real.sqrt (metricExteriorInnerAt g x β β) := by
  rw [← Real.sqrt_mul (metricExteriorInnerAt_self_nonneg g x α), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (metricExteriorInnerAt_sq_le g x α β)

/-- The pairing with a smooth form expands in frame coordinates. -/
theorem mei_eq_sum_crd (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet)
    (α u : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α u = ∑ i, crd c i u * metricExteriorInnerAt g x α (frame c i x) := by
  conv_lhs => rw [← sum_crd_smul_frame c hx u]
  rw [mei_sum_right]
  simp only [mei_smul_right]

omit [FiniteDimensional ℝ E] in
/-- The frame family `(v, x) ↦ e.symmL x v` is jointly smooth over the base set. -/
theorem contMDiffOn_symmL_family (c : M) :
    ContMDiffOn (𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : (E [⋀^Fin m]→L[ℝ] ℝ) × M =>
        (⟨q.2, (formTriv (m := m) (E := E) c).symmL ℝ q.2 q.1⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) := by
  have hmaps : MapsTo (fun q : (E [⋀^Fin m]→L[ℝ] ℝ) × M =>
      (⟨q.2, (formTriv (m := m) (E := E) c).symmL ℝ q.2 q.1⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) (formTriv (m := m) (E := E) c).source :=
    fun q hq => (formTriv (m := m) (E := E) c).mem_source.mpr hq.2
  rw [Trivialization.contMDiffOn_iff hmaps]
  refine ⟨contMDiffOn_snd, contMDiffOn_fst.congr (fun q hq => ?_)⟩
  rw [Trivialization.symmL_apply _ hq.2, Trivialization.apply_mk_symm _ hq.2]

/-- **Comparison of frame coordinates with the metric norm on a compact part of the base set.** -/
theorem exists_frame_comparability (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ K₀, ∀ (u : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) i,
        |crd c i u| ≤ C * Real.sqrt (metricExteriorInnerAt g x u u)) ∧
      (∀ x ∈ K₀, ∀ i, Real.sqrt (metricExteriorInnerAt g x (frame (m := m) c i x)
        (frame (m := m) c i x)) ≤ C) := by
  let e := formTriv (m := m) (E := E) c
  let Φ : (E [⋀^Fin m]→L[ℝ] ℝ) × M → ℝ := fun q =>
    metricExteriorInnerAt g q.2 (e.symmL ℝ q.2 q.1) (e.symmL ℝ q.2 q.1)
  have hΦ : ContinuousOn Φ (univ ×ˢ e.baseSet) :=
    (contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) g
      (α := fun v x => e.symmL ℝ x v) (β := fun v x => e.symmL ℝ x v)
      (contMDiffOn_symmL_family c) (contMDiffOn_symmL_family c)).continuousOn
  have hΦ0 : ∀ q, 0 ≤ Φ q := fun q => metricExteriorInnerAt_self_nonneg g _ _
  -- positivity on the unit sphere
  have hpos : ∀ x ∈ e.baseSet, ∀ v : E [⋀^Fin m]→L[ℝ] ℝ, v ≠ 0 → 0 < Φ (v, x) := by
    intro x hx v hv
    refine lt_of_le_of_ne (hΦ0 _) (fun h => hv ?_)
    have h0 : e.symmL ℝ x v = 0 := (metricExteriorInnerAt_self_eq_zero g x _).mp h.symm
    have hv' : (e ⟨x, e.symmL ℝ x v⟩).2 = v := by
      rw [Trivialization.symmL_apply (R := ℝ) e hx, Trivialization.apply_mk_symm e hx]
    rw [h0, (e.linear ℝ hx).map_zero] at hv'
    exact hv'.symm
  have hhom : ∀ x : M, ∀ (r : ℝ) (v : E [⋀^Fin m]→L[ℝ] ℝ), Φ (r • v, x) = r ^ 2 * Φ (v, x) := by
    intro x r v
    simp only [Φ, map_smul, metricExteriorInnerAt_smul_left, mei_smul_right]
    ring
  -- a uniform lower bound
  obtain ⟨m₀, hm₀, hlow⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ K₀, ∀ v ∈ Metric.sphere
      (0 : E [⋀^Fin m]→L[ℝ] ℝ) 1, m₀ ≤ Φ (v, x) := by
    by_cases hne : (Metric.sphere (0 : E [⋀^Fin m]→L[ℝ] ℝ) 1 ×ˢ K₀).Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := ((isCompact_sphere _ _).prod hK₀).exists_isMinOn hne
        (hΦ.mono (fun q hq => ⟨mem_univ _, hK₀b hq.2⟩))
      refine ⟨Φ q₀, hpos q₀.2 (hK₀b hq₀.2) q₀.1 (fun h => ?_), fun x hx v hv => hmin ⟨hv, hx⟩⟩
      have := hq₀.1
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    · refine ⟨1, one_pos, fun x hx v hv => absurd ⟨(v, x), hv, hx⟩ hne⟩
  have hnorm : ∀ x ∈ K₀, ∀ v : E [⋀^Fin m]→L[ℝ] ℝ, ‖v‖ ≤ Real.sqrt (Φ (v, x)) / Real.sqrt m₀ := by
    intro x hx v
    rcases eq_or_ne v 0 with rfl | hv
    · rw [norm_zero]; positivity
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E [⋀^Fin m]→L[ℝ] ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hlow x hx _ hw
      rw [hhom] at h1
      have h2 : m₀ * ‖v‖ ^ 2 ≤ Φ (v, x) := by
        rw [inv_pow] at h1
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos hn 2).ne', one_mul, mul_comm] at this
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hm₀), ← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
  -- coordinate functionals
  let cf : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i => LinearMap.toContinuousLinearMap ((fibreBasis m E).coord i)
  let Cc : ℝ := ∑ i, ‖cf i‖
  have hCc : 0 ≤ Cc := Finset.sum_nonneg (fun i _ => ContinuousLinearMap.opNorm_nonneg (cf i))
  have hcf : ∀ i v, |(fibreBasis m E).repr v i| ≤ Cc * ‖v‖ := by
    intro i v
    have h1 : |(fibreBasis m E).repr v i| ≤ ‖cf i‖ * ‖v‖ := by
      have := (cf i).le_opNorm v
      rwa [Real.norm_eq_abs] at this
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun i => ‖cf i‖) (fun i _ => ContinuousLinearMap.opNorm_nonneg (cf i)) (Finset.mem_univ i)
  -- frame upper bounds
  have hB : ∀ i, ∃ B : ℝ, ∀ x ∈ K₀, Φ (fibreBasis m E i, x) ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn
      (f := fun x => Φ (fibreBasis m E i, x))
      (hΦ.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨mem_univ _, hK₀b hx⟩))
    exact ⟨B, fun x hx => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x hx)⟩
  choose B hBb using hB
  let Cf : ℝ := ∑ i, Real.sqrt (max (B i) 0)
  have hCf : 0 ≤ Cf := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  refine ⟨max (Cc / Real.sqrt m₀) Cf, le_max_of_le_right hCf, ?_, ?_⟩
  · intro x hx u i
    let v := (e ⟨x, u⟩).2
    have hu : e.symmL ℝ x v = u := by
      rw [Trivialization.symmL_apply (R := ℝ) e (hK₀b hx), Trivialization.symm_apply_apply_mk e (hK₀b hx)]
    have hΦu : Φ (v, x) = metricExteriorInnerAt g x u u := by simp only [Φ, hu]
    calc |crd c i u| = |(fibreBasis m E).repr v i| := rfl
      _ ≤ Cc * ‖v‖ := hcf i v
      _ ≤ Cc * (Real.sqrt (Φ (v, x)) / Real.sqrt m₀) := mul_le_mul_of_nonneg_left (hnorm x hx v) hCc
      _ = Cc / Real.sqrt m₀ * Real.sqrt (metricExteriorInnerAt g x u u) := by rw [hΦu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · intro x hx i
    calc Real.sqrt (metricExteriorInnerAt g x (frame c i x) (frame c i x))
        = Real.sqrt (Φ (fibreBasis m E i, x)) := rfl
      _ ≤ Real.sqrt (max (B i) 0) := Real.sqrt_le_sqrt ((hBb i x hx).trans (le_max_left _ _))
      _ ≤ Cf := Finset.single_le_sum (f := fun i => Real.sqrt (max (B i) 0))
          (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := le_max_right _ _

end Frame

section Limit

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance frameLimFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance frameLimMeas : MeasurableSpace M := borel M
private local instance frameLimBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- The pairing of a smooth section with a trivialization section is continuous on the base
set. -/
theorem continuousOn_mei_symmL (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {α : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hα : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, α x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))))
    (v : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContinuousOn (fun x => metricExteriorInnerAt g x (α x)
      ((formTriv (m := m) (E := E) c).symmL ℝ x v))
      (formTriv (m := m) (E := E) c).baseSet := by
  have hα' : ContMDiffOn (𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : (E [⋀^Fin m]→L[ℝ] ℝ) × M => (⟨q.2, α q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) :=
    (hα.comp contMDiff_snd).contMDiffOn
  have h : ContinuousOn (fun q : (E [⋀^Fin m]→L[ℝ] ℝ) × M => metricExteriorInnerAt g q.2 (α q.2)
      ((formTriv (m := m) (E := E) c).symmL ℝ q.2 q.1))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) :=
    (contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) g
      (α := fun _ x => α x) (β := fun w x => (formTriv (m := m) (E := E) c).symmL ℝ x w)
      hα' (contMDiffOn_symmL_family c)).continuousOn
  have hcomp : ContinuousOn (fun x : M => (v, x)) (formTriv (m := m) (E := E) c).baseSet :=
    (continuous_const.prodMk continuous_id).continuousOn
  have h3 := h.comp hcomp (fun x hx => ⟨mem_univ _, hx⟩)
  exact h3

omit [T2Space M] [CompactSpace M] in
theorem continuousOn_mei_frame (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {α : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hα : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, α x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))))
    (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    ContinuousOn (fun x => metricExteriorInnerAt g x (α x) (frame c i x))
      (formTriv (m := m) (E := E) c).baseSet := by
  have h := continuousOn_mei_symmL g c hα (fibreBasis m E i)
  exact h

/-- **The frame pairings of an `L²`-Cauchy sequence of forms converge in `L¹` on a compact part of
the base set.** -/
theorem exists_frame_limit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    (α : ℕ → DifferentialForm 𝓘(ℝ, E) M m)
    (hα : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ ε) :
    ∃ f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ,
      (∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀)) ∧
      ∀ i, Tendsto (fun n => ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) - f i x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  obtain ⟨C, hC0, -, hfr⟩ := exists_frame_comparability (m := m) g c hK₀ hK₀b
  have hint : ∀ n i, Integrable (fun x => metricExteriorInnerAt g x (α n x) (frame c i x))
      (μ.restrict K₀) := fun n i =>
    ((continuousOn_mei_frame g c (α n).contMDiff i).mono hK₀b).integrableOn_compact hK₀
  have hsq : ∀ n k, Integrable (fun x => metricExteriorInnerAt g x ((α n - α k) x)
      ((α n - α k) x)) μ := by
    intro n k
    exact (contMDiff_metricExteriorInnerAt g (α n - α k) (α n - α k)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hμK : (μ K₀).toReal = μ.real K₀ := rfl
  let A : ℝ := μ.real K₀
  have hA : 0 ≤ A := measureReal_nonneg
  have key : ∀ i, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
        metricExteriorInnerAt g x (α k x) (frame c i x)| ∂μ ≤ ε := by
    intro i ε hε
    set t : ℝ := ε / (2 * (C + 1) * (A + 1)) with ht
    have htpos : 0 < t := by positivity
    obtain ⟨n₀, hn₀⟩ := hα (2 * t * ε / (C + 1)) (by positivity)
    refine ⟨n₀, fun n hn k hk => ?_⟩
    let h : M → ℝ := fun x => metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
    have hpt : ∀ x ∈ K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
        metricExteriorInnerAt g x (α k x) (frame c i x)| ≤ C * (t + h x / (4 * t)) := by
      intro x hx
      have hsub : metricExteriorInnerAt g x (α n x) (frame c i x) -
          metricExteriorInnerAt g x (α k x) (frame c i x) =
          metricExteriorInnerAt g x ((α n - α k) x) (frame c i x) := by
        rw [DifferentialForm.sub_apply, metricExteriorInnerAt_add_left,
          metricExteriorInnerAt_smul_left]
        ring
      rw [hsub]
      refine (abs_mei_le g x _ _).trans ?_
      have h0 : 0 ≤ h x := metricExteriorInnerAt_self_nonneg g x _
      have hamgm : Real.sqrt (h x) ≤ t + h x / (4 * t) := by
        have key : Real.sqrt (h x) * (4 * t) ≤ 4 * t ^ 2 + h x := by
          nlinarith [sq_nonneg (Real.sqrt (h x) - 2 * t), Real.sq_sqrt h0]
        rw [show t + h x / (4 * t) = (4 * t ^ 2 + h x) / (4 * t) by field_simp,
          le_div_iff₀ (by positivity)]
        exact key
      calc Real.sqrt (h x) * Real.sqrt (metricExteriorInnerAt g x (frame c i x) (frame c i x))
          ≤ (t + h x / (4 * t)) * C :=
            mul_le_mul hamgm (hfr x hx i) (Real.sqrt_nonneg _) (by positivity)
        _ = C * (t + h x / (4 * t)) := mul_comm _ _
    have hI : ∫ x in K₀, h x ∂μ ≤ 2 * t * ε / (C + 1) :=
      (setIntegral_le_integral (hsq n k) (Eventually.of_forall
        (fun x => metricExteriorInnerAt_self_nonneg g x _))).trans (hn₀ n hn k hk)
    have hint2 : Integrable (fun x => C * (t + h x / (4 * t))) (μ.restrict K₀) :=
      ((integrable_const t).add ((hsq n k).restrict.div_const _)).const_mul C
    calc ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
          metricExteriorInnerAt g x (α k x) (frame c i x)| ∂μ
        ≤ ∫ x in K₀, C * (t + h x / (4 * t)) ∂μ :=
          setIntegral_mono_on ((hint n i).sub (hint k i)).abs hint2 hK₀.measurableSet hpt
      _ = C * (t * A + (∫ x in K₀, h x ∂μ) / (4 * t)) := by
          rw [integral_const_mul, integral_add (integrable_const t) ((hsq n k).restrict.div_const _),
            setIntegral_const, integral_div, smul_eq_mul]
          ring
      _ ≤ C * (t * A + (2 * t * ε / (C + 1)) / (4 * t)) := by
          gcongr
      _ ≤ ε := by
          have h1 : C * (t * A) ≤ ε / 2 := by
            rw [ht]
            have hA1 : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have : C * (ε / (2 * (C + 1) * (A + 1)) * A) =
                ε / 2 * ((C / (C + 1)) * (A / (A + 1))) := by
              field_simp
            rw [this]
            have hp : (C / (C + 1)) * (A / (A + 1)) ≤ 1 :=
              (mul_le_mul hC1 hA1 (by positivity) zero_le_one).trans (one_mul 1).le
            nlinarith [hε]
          have h2 : C * ((2 * t * ε / (C + 1)) / (4 * t)) ≤ ε / 2 := by
            have : C * ((2 * t * ε / (C + 1)) / (4 * t)) = ε / 2 * (C / (C + 1)) := by
              field_simp
              ring
            rw [this]
            have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            nlinarith
          nlinarith
  choose f hf using fun i => exists_integrable_limit_of_cauchy (hint · i) (key i)
  exact ⟨f, fun i => (hf i).1, fun i => (hf i).2⟩

end Limit

end EllReg

end IndexTheory
