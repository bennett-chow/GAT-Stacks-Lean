import IndexTheory.Hodge.CylindricalEndPairing
import IndexTheory.Geometry.CollarSignatureOperator
import IndexTheory.Geometry.CollarProductStarOdd
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Integration.MetricVolumeForm

/-!
# Growth of functions along a cylindrical end

General analysis on a manifold `U` with a cylindrical end `C : Y × ℝ → U` (no Hodge theory):

* `sq_intervalIntegral_le`: one-dimensional Cauchy–Schwarz `(∫₀ᵗ φ)² ≤ t ∫₀ᵗ φ²`.
* `exists_mul_le_of_summable`: a nonnegative summable sequence has `(n + 1) bₙ ≤ δ` for
  arbitrarily large `n`.
* `CylindricalEnd.lintegral_image_end`: Tonelli on the end,
  `∫⁻_{end} G = ∫⁻_Y ∫⁻_{u > 0} G(y, u) du dy`.
* `CylindricalEnd.hasDerivAt_comp_end`, `CylindricalEnd.sq_apply_timeVec_le`: the `u`-derivative of a
  function along the end is `df(∂_u)`, and `df(∂_u)² ≤ |df|²`.
* `CylindricalEnd.lintegral_strip_sq_le`, `CylindricalEnd.exists_integral_strip_sq_le`: a smooth
  function with square-integrable differential has at most linear growth on the strips,
  `∫_{strip_T} f² ≤ a + b (T + 1)`.
* `CylindricalEnd.summable_integral_strip`: the integrals of an integrable function over the
  disjoint strips `[2n + 1, 2n + 2]` are summable.
-/

noncomputable section

open Set Function Filter Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace IndexTheory

section RealAnalysis

/-- **One-dimensional Cauchy–Schwarz**: `(∫₀ᵗ φ)² ≤ t ∫₀ᵗ φ²` for continuous `φ`, `t ≥ 0`. -/
theorem sq_intervalIntegral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, φ s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, φ s ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  set P := ∫ s in (0 : ℝ)..t, φ s with hP
  set Q := ∫ s in (0 : ℝ)..t, φ s ^ 2 with hQ
  set c := P / t with hc
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, (φ s - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht.le fun s _ => sq_nonneg _
  have hA : IntervalIntegrable (fun s => φ s ^ 2) volume 0 t := (hφ.pow 2).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun s => 2 * c * φ s) volume 0 t :=
    (continuous_const.mul hφ).intervalIntegrable _ _
  have hexp : ∫ s in (0 : ℝ)..t, (φ s - c) ^ 2 = Q - 2 * c * P + c ^ 2 * t := by
    have e : (fun s => (φ s - c) ^ 2) = fun s => (φ s ^ 2 - 2 * c * φ s) + c ^ 2 := by
      funext s
      ring
    rw [e, intervalIntegral.integral_add (hA.sub hB) intervalIntegrable_const,
      intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at h0
  have key : t * (Q - 2 * c * P + c ^ 2 * t) = t * Q - P ^ 2 := by
    rw [hc]
    field_simp
    ring
  have := mul_nonneg ht.le h0
  rw [key] at this
  linarith

/-- A nonnegative summable sequence satisfies `(n + 1) bₙ ≤ δ` for arbitrarily large `n`. -/
theorem exists_mul_le_of_summable {b : ℕ → ℝ} (hb : Summable b) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ n, N ≤ n ∧ ((n : ℝ) + 1) * b n ≤ δ := by
  by_contra hcon
  push Not at hcon
  have hs : Summable (fun n : ℕ => b (n + N)) := (summable_nat_add_iff N).mpr hb
  have hle : ∀ n : ℕ, δ * (1 / (((n + N : ℕ) : ℝ) + 1)) ≤ b (n + N) := by
    intro n
    have h := hcon (n + N) (Nat.le_add_left N n)
    have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_iff₀ hpos]
    linarith
  have hs2 : Summable (fun n : ℕ => δ * (1 / (((n + N : ℕ) : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hs
  have hs3 : Summable (fun n : ℕ => 1 / ((n + (N + 1) : ℕ) : ℝ)) := by
    refine (hs2.mul_left δ⁻¹).congr fun n => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    push_cast
    ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).mp hs3)

end RealAnalysis

section EndGrowth

open DifferentialGeometry.Integral.Measure

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k
local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
local notation "μY" => riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h

namespace CylindricalEnd

private theorem grow_lintegral_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      ∫⁻ x, f x ∂μ := by
  cases hm
  rfl

/-- **Tonelli on the cylindrical end**: `∫⁻_{end} G = ∫⁻_Y ∫⁻_{u > 0} G(e(y, u)) du dy`. -/
theorem lintegral_image_end (C : CylindricalEnd U Y g o h oY) (G : U → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ x in C.toFun '' {p | 0 < p.2}, G x ∂μU =
      ∫⁻ y, (∫⁻ u in Ioi (0 : ℝ), G (C.toFun (y, u))) ∂μY := by
  set A0 : Set (Y × ℝ) := {p | 0 < p.2} with hA0
  have hA0m : MeasurableSet A0 := (isOpen_lt continuous_const continuous_snd).measurableSet
  have hloc := C.isLocalDiffeomorph
  have hinj := C.isOpenEmbedding.injective
  let g' := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g
    C.toFun hloc hinj
  have hmetric : ∀ (x : Y × ℝ) (v₁ v₂ : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) x),
      g'.inner x v₁ v₂ = g.inner (C.toFun x)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₁)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₂) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g
      C.toFun hloc hinj
  have hres : (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h)).restrict A0 =
      (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) g').restrict A0 := by
    let V : TopologicalSpace.Opens (Y × ℝ) := ⟨A0, isOpen_lt continuous_const continuous_snd⟩
    have hV : (Collar.productMetric h).restrictOpen V = g'.restrictOpen V := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v₁ v₂
      rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
      refine (C.isometry x.1 (le_of_lt x.2) v₁ v₂).symm.trans ?_
      exact ((hmetric x.1 v₁ v₂).trans (by rw [C.deriv_apply x.1 v₁, C.deriv_apply x.1 v₂])).symm
    have h1 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
      (Collar.productMetric h) V
    have h2 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen g' V
    simp only at h1 h2
    rw [hV] at h1
    exact h1.symm.trans h2
  have hmap := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    g' g C.toFun hloc hinj hmetric A0
  rw [← hmap, C.isOpenEmbedding.measurableEmbedding.lintegral_map, ← hres]
  have hprod := DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq
    h (Collar.productMetric h)
    (fun y s v' w' a c => Collar.productMetric_inner h (y, s) (v', a) (w', c))
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  have hGC : Measurable (G ∘ C.toFun) := hG.comp C.contMDiff.continuous.measurable
  rw [← lintegral_indicator hA0m, hprod, grow_lintegral_cast hPB]
  have : IsFiniteMeasureOnCompacts μY := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  have hA0p : @MeasurableSet (Y × ℝ) Prod.instMeasurableSpace A0 :=
    measurableSet_lt measurable_const measurable_snd
  have hFp : @Measurable (Y × ℝ) ℝ≥0∞ Prod.instMeasurableSpace _ (fun a => G (C.toFun a)) := by
    convert hGC using 1
    rfl
  rw [lintegral_prod _ (hFp.indicator hA0p).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hu, indicator_of_mem (show (y, u) ∈ A0 from hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (show (y, u) ∉ A0 from hu)]

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- **The derivative along the end**: `∂_u f(e(y, u)) = df(e_* ∂_u)`. -/
theorem hasDerivAt_comp_end (C : CylindricalEnd U Y g o h oY) (f : Ω 0) (y : Y) (t : ℝ) :
    HasDerivAt (fun s => f (C.toFun (y, s)) ![])
      (DifferentialForm.exteriorDerivative f (C.toFun (y, t))
        ![C.deriv (y, t) (Collar.timeVec y t)]) t := by
  set fp := DifferentialForm.pullback C.toFun C.contMDiff f with hfp
  have h1 := Collar.hasDerivAt_slice_zero fp y t
  have e1 : (fun s => Collar.slice s fp y ![]) = fun s => f (C.toFun (y, s)) ![] := by
    funext s
    rw [Collar.slice_apply_empty, hfp, DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact Fin.elim0 i
  have e2 : Collar.slice t (Collar.normal (DifferentialForm.exteriorDerivative fp)) y ![] =
      DifferentialForm.exteriorDerivative f (C.toFun (y, t))
        ![C.deriv (y, t) (Collar.timeVec y t)] := by
    rw [Collar.slice_normal_apply_empty, hfp, ← DifferentialForm.exteriorDerivative_pullback,
      DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    exact (C.deriv_apply (y, t) _).symm
  rw [e1, e2] at h1
  exact h1

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- **The normal component is bounded by the norm**: `β(e_* ∂_u)² ≤ |β|²` on the end. -/
theorem sq_apply_timeVec_le (C : CylindricalEnd U Y g o h oY) (β : Ω 1) (y : Y) {t : ℝ}
    (ht : 0 ≤ t) :
    (β (C.toFun (y, t)) ![C.deriv (y, t) (Collar.timeVec y t)]) ^ 2 ≤
      metricExteriorInnerAt g (C.toFun (y, t)) (β (C.toFun (y, t))) (β (C.toFun (y, t))) := by
  set w := DifferentialForm.pullback C.toFun C.contMDiff β with hw
  have hpb := metricExteriorInnerAt_pullback (n := 4) (by norm_num) (Collar.productMetric h) g
    (timeFirstOrientation h oY) C.toFun C.contMDiff (y, t) (C.deriv (y, t)) (C.deriv_apply (y, t))
    (C.isometry (y, t) ht) β β
  rw [← hpb]
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY y (by norm_num)
  have hf := factorial_mul_metricExteriorInnerAt (Collar.productMetric h) (y, t)
    (Collar.productFrame b t) (Collar.productFrame_orthonormal h b hb t) (w (y, t)) (w (y, t))
  have hterm : w (y, t) (fun _ => Collar.productFrame b t 0) =
      β (C.toFun (y, t)) ![C.deriv (y, t) (Collar.timeVec y t)] := by
    rw [hw, DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    show mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun (y, t)
      (Collar.productFrame b t 0) = C.deriv (y, t) (Collar.timeVec y t)
    rw [C.deriv_apply, Collar.productFrame_zero']
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin 1 → Fin 4 => w (y, t) (fun i => Collar.productFrame b t (j i)) *
      w (y, t) (fun i => Collar.productFrame b t (j i)))
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ (fun _ => 0))
  rw [← hf, hterm, Nat.factorial_one, Nat.cast_one, one_mul] at hle
  rw [sq]
  exact hle

/-- **Linear growth on the strips** (Lebesgue form): for `T > 0`,
`∫_{strip_T} f² ≤ ∫_Y 2 f(e(y, 0))² + 2 (T + 1) ‖df‖²`. -/
theorem lintegral_strip_sq_le (C : CylindricalEnd U Y g o h oY) (f : Ω 0) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in C.toFun '' ((univ : Set Y) ×ˢ Icc T (T + 1)), ENNReal.ofReal (f x ![] ^ 2) ∂μU ≤
      ∫⁻ y, ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) ∂μY +
        ENNReal.ofReal (2 * (T + 1)) * ∫⁻ x, ENNReal.ofReal (metricExteriorInnerAt g x
          (DifferentialForm.exteriorDerivative f x) (DifferentialForm.exteriorDerivative f x)) ∂μU := by
  set S := C.toFun '' ((univ : Set Y) ×ˢ Icc T (T + 1)) with hS
  set df := DifferentialForm.exteriorDerivative f with hdf
  have hfun : (fun x => f x ![]) = DifferentialForm.toFunction f := by
    funext x
    exact congrArg (f x).toFun (funext fun i => Fin.elim0 i)
  have hfc : Continuous fun x => f x ![] := by
    rw [hfun]
    exact (DifferentialForm.contMDiff_toFunction f).continuous
  set φ : U → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ![] ^ 2) with hφ
  set P : U → ℝ≥0∞ := fun x => ENNReal.ofReal (metricExteriorInnerAt g x (df x) (df x)) with hP
  have hPc : Continuous fun x => metricExteriorInnerAt g x (df x) (df x) :=
    (contMDiff_metricExteriorInnerAt g df df).continuous
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (hfc.pow 2).measurable
  have hPm : Measurable P := ENNReal.measurable_ofReal.comp hPc.measurable
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hSsub : S ⊆ C.toFun '' {p | 0 < p.2} :=
    Set.image_mono fun p hp => lt_of_lt_of_le hT hp.2.1
  have hCy : ∀ y : Y, Continuous fun s : ℝ => C.toFun (y, s) :=
    fun y => C.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  -- (1) move to the end and use Tonelli
  rw [← lintegral_indicator hSm, ← setLIntegral_eq_of_support_subset
    ((Set.support_indicator_subset).trans hSsub),
    C.lintegral_image_end _ (hφm.indicator hSm)]
  -- (2) the bound on each line `{y} × (0, ∞)`
  set c := ENNReal.ofReal (2 * (T + 1)) with hc
  set bY : Y → ℝ≥0∞ := fun y => ∫⁻ u in Ioi (0 : ℝ), P (C.toFun (y, u)) with hbY
  have hline : ∀ y : Y, ∫⁻ u in Ioi (0 : ℝ), S.indicator φ (C.toFun (y, u)) ≤
      ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) + c * bY y := by
    intro y
    set F : ℝ → ℝ := fun s => f (C.toFun (y, s)) ![] with hF
    set K := ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) + c * bY y with hK
    have hFd : ∀ s, HasDerivAt F (DifferentialForm.exteriorDerivative f (C.toFun (y, s))
        ![C.deriv (y, s) (Collar.timeVec y s)]) s := fun s => C.hasDerivAt_comp_end f y s
    have hFs : ContDiff ℝ ∞ F := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F := by
        have h2 : F = DifferentialForm.toFunction f ∘ fun s : ℝ => C.toFun (y, s) := by
          funext s
          exact congrFun hfun (C.toFun (y, s))
        rw [h2]
        exact (DifferentialForm.contMDiff_toFunction f).comp
          (C.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      exact contMDiff_iff_contDiff.mp h1
    have hDc : Continuous (_root_.deriv F) := hFs.continuous_deriv (by simp)
    set Pr : ℝ → ℝ := fun s => metricExteriorInnerAt g (C.toFun (y, s)) (df (C.toFun (y, s)))
      (df (C.toFun (y, s))) with hPr
    have hPrc : Continuous Pr := hPc.comp (hCy y)
    have hDle : ∀ s, 0 ≤ s → (_root_.deriv F s) ^ 2 ≤ Pr s := by
      intro s hs
      rw [(hFd s).deriv]
      exact C.sq_apply_timeVec_le df y hs
    have hpt : ∀ u ∈ Icc T (T + 1), ENNReal.ofReal (F u ^ 2) ≤ K := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans hT.le hu.1
      have hftc : ∫ s in (0 : ℝ)..u, _root_.deriv F s = F u - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hFd s).differentiableAt.hasDerivAt) (hDc.intervalIntegrable _ _)
      have hcs := sq_intervalIntegral_le hDc hu0
      have hmono : ∫ s in (0 : ℝ)..u, (_root_.deriv F s) ^ 2 ≤ ∫ s in (0 : ℝ)..u, Pr s :=
        intervalIntegral.integral_mono_on hu0 ((hDc.pow 2).intervalIntegrable _ _)
          (hPrc.intervalIntegrable _ _) fun s hs => hDle s hs.1
      have hI0 : 0 ≤ ∫ s in (0 : ℝ)..u, (_root_.deriv F s) ^ 2 :=
        intervalIntegral.integral_nonneg hu0 fun s _ => sq_nonneg _
      have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..u, Pr s :=
        intervalIntegral.integral_nonneg hu0 fun s _ =>
          metricExteriorInnerAt_self_nonneg g _ _
      have hreal : F u ^ 2 ≤ 2 * F 0 ^ 2 + 2 * (T + 1) * ∫ s in (0 : ℝ)..u, Pr s := by
        have e : F u = F 0 + ∫ s in (0 : ℝ)..u, _root_.deriv F s := by rw [hftc]; ring
        have h2 : F u ^ 2 ≤ 2 * F 0 ^ 2 + 2 * (∫ s in (0 : ℝ)..u, _root_.deriv F s) ^ 2 := by
          rw [e]
          nlinarith [sq_nonneg (F 0 - ∫ s in (0 : ℝ)..u, _root_.deriv F s)]
        have h3 : u * ∫ s in (0 : ℝ)..u, (_root_.deriv F s) ^ 2 ≤
            (T + 1) * ∫ s in (0 : ℝ)..u, Pr s :=
          mul_le_mul hu.2 hmono hI0 (by linarith)
        linarith
      have hlin : ENNReal.ofReal (∫ s in (0 : ℝ)..u, Pr s) ≤ bY y := by
        rw [intervalIntegral.integral_of_le hu0, ofReal_integral_eq_lintegral_ofReal
          (hPrc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun s => metricExteriorInnerAt_self_nonneg g _ _)]
        exact lintegral_mono_set Ioc_subset_Ioi_self
      calc ENNReal.ofReal (F u ^ 2)
          ≤ ENNReal.ofReal (2 * F 0 ^ 2 + 2 * (T + 1) * ∫ s in (0 : ℝ)..u, Pr s) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (2 * F 0 ^ 2) + c * ENNReal.ofReal (∫ s in (0 : ℝ)..u, Pr s) := by
            rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hJ0),
              ENNReal.ofReal_mul (p := 2 * (T + 1)) (by linarith)]
        _ ≤ K := by
            rw [hK]
            gcongr
    calc ∫⁻ u in Ioi (0 : ℝ), S.indicator φ (C.toFun (y, u))
        ≤ ∫⁻ u, (Icc T (T + 1)).indicator (fun _ => K) u := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun u => ?_)
          by_cases hmem : C.toFun (y, u) ∈ S
          · rw [indicator_of_mem hmem]
            obtain ⟨p, hp, hpe⟩ := hmem
            have hpu := C.isOpenEmbedding.injective hpe
            subst hpu
            rw [indicator_of_mem hp.2]
            exact hpt u hp.2
          · rw [indicator_of_notMem hmem]
            exact bot_le
      _ = K := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
            add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  -- (3) integrate over `Y`
  have hAm : Measurable fun y : Y => ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul ((hfc.comp (C.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))).pow 2))).measurable
  have hbint : ∫⁻ y, bY y ∂μY ≤ ∫⁻ x, P x ∂μU := by
    rw [hbY, ← C.lintegral_image_end P hPm]
    exact setLIntegral_le_lintegral _ _
  calc ∫⁻ y, (∫⁻ u in Ioi (0 : ℝ), S.indicator φ (C.toFun (y, u))) ∂μY
      ≤ ∫⁻ y, (ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) + c * bY y) ∂μY :=
        lintegral_mono hline
    _ = ∫⁻ y, ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) ∂μY + c * ∫⁻ y, bY y ∂μY := by
        rw [lintegral_add_left hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

/-- **Linear growth on the strips**: if `df` is square integrable, then
`∫_{strip_T} f² ≤ a + b (T + 1)` for all `T > 0`. -/
theorem exists_integral_strip_sq_le (C : CylindricalEnd U Y g o h oY) (f : Ω 0)
    (hdf : Integrable (fun x => metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative f x)
      (DifferentialForm.exteriorDerivative f x)) μU) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℝ, 0 < T →
      ∫ x in C.toFun '' ((univ : Set Y) ×ˢ Icc T (T + 1)), f x ![] ^ 2 ∂μU ≤ a + b * (T + 1) := by
  set A := ∫⁻ y, ENNReal.ofReal (2 * f (C.toFun (y, 0)) ![] ^ 2) ∂μY with hA
  set B := ∫⁻ x, ENNReal.ofReal (metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative f x)
    (DifferentialForm.exteriorDerivative f x)) ∂μU with hB
  have hfun : (fun x => f x ![]) = DifferentialForm.toFunction f := by
    funext x
    exact congrArg (f x).toFun (funext fun i => Fin.elim0 i)
  have hfc : Continuous fun x => f x ![] := by
    rw [hfun]
    exact (DifferentialForm.contMDiff_toFunction f).continuous
  have : IsFiniteMeasureOnCompacts μY := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  have hAc : Continuous fun y : Y => 2 * f (C.toFun (y, 0)) ![] ^ 2 :=
    continuous_const.mul ((hfc.comp (C.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).pow 2)
  have hAfin : A ≠ ⊤ := by
    have hi : Integrable (fun y : Y => 2 * f (C.toFun (y, 0)) ![] ^ 2) μY :=
      hAc.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    exact hi.lintegral_lt_top.ne
  have hBfin : B ≠ ⊤ := hdf.lintegral_lt_top.ne
  refine ⟨A.toReal, 2 * B.toReal, ENNReal.toReal_nonneg, by positivity, fun T hT => ?_⟩
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact (C.toFun '' ((univ : Set Y) ×ˢ Icc T (T + 1))) :=
    (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    ((hfc.pow 2).aestronglyMeasurable)]
  have hle := C.lintegral_strip_sq_le f hT
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAfin, ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top hBfin⟩) hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add hAfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **The strip integrals are summable**: for integrable `Q ≥ 0`, the integrals of `Q` over the
pairwise disjoint strips `e(Y × [2n + 1, 2n + 2])` form a summable sequence. -/
theorem summable_integral_strip (C : CylindricalEnd U Y g o h oY) {Q : U → ℝ}
    (hQ : Integrable Q μU) (hQ0 : ∀ x, 0 ≤ Q x) :
    Summable (fun n : ℕ => ∫ x in C.toFun '' ((univ : Set Y) ×ˢ
      Icc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1 + 1)), Q x ∂μU) := by
  set S : ℕ → Set U := fun n => C.toFun '' ((univ : Set Y) ×ˢ
    Icc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1 + 1)) with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    ((isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous).isClosed.measurableSet
  refine summable_of_sum_range_le (c := ∫ x, Q x ∂μU)
    (fun n => setIntegral_nonneg (hSm n) fun x _ => hQ0 x) fun K => ?_
  show ∑ i ∈ Finset.range K, ∫ x in S i, Q x ∂μU ≤ _
  rw [← integral_biUnion_finset (Finset.range K) (fun n _ => hSm n) ?_
    (fun n _ => hQ.integrableOn)]
  · exact setIntegral_le_integral hQ (Eventually.of_forall hQ0)
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ ⟨q, ⟨-, hq⟩, hpq⟩
    have hqp := C.isOpenEmbedding.injective hpq
    subst hqp
    rcases lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith [hp.2, hq.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith [hp.1, hq.2]

end CylindricalEnd

end EndGrowth

end IndexTheory
