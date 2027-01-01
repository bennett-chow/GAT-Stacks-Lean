import IndexTheory.Geometry.HalfCylinderTwoForms
import IndexTheory.Geometry.CollarSignatureOperator
import IndexTheory.Integration.VolumeFormNaturality

/-!
# The end of a cylindrical manifold: local collar equations and zero modes (layer E3, part 1)

* `evenSigOp_slice_selfDual_at` / `_antiSelfDual_at`, `isHalfCylinderSolution_of_sd_on` /
  `_asd_on`: the half-cylinder equations for closed two-forms on `Y × ℝ` which are (anti-)self-dual
  only on `u ≥ 0` (as for pullbacks along a cylindrical end).
* `exact_of_orthogonal_harmonic3`: on a closed oriented Riemannian
  three-manifold, a closed two-form `L²`-orthogonal to the harmonic two-forms is exact.
* `exact_of_zeroModes`: a closed two-form `α` such that `(0, α)` has no
  component along the zero modes of `B` is exact.
* `metricExteriorInnerAt_pullback`: pullback preserves pointwise norms where the differential is
  an isometry; `metricExteriorInnerAt_slice_le`: `|w|_u| ≤ |w|` for the product metric.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry Set
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section LocalCollar
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
theorem slice_congr_point {k : ℕ} {w₁ w₂ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {t : ℝ} (h : ∀ y, w₁ (y, t) = w₂ (y, t)) : slice t w₁ = slice t w₂ := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [slice_apply_apply, slice_apply_apply, h y]

omit [T2Space Y] in
theorem slice_normal_congr_point {k : ℕ}
    {w₁ w₂ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)}
    {t : ℝ} (h : ∀ y, w₁ (y, t) = w₂ (y, t)) : slice t (normal w₁) = slice t (normal w₂) :=
  slice_congr_point fun y => by rw [normal_apply, normal_apply, h y]

/-- `B (0, w|_t) = (0, (d ι_{∂t} w)|_t)` for a closed two-form which is self-dual along the slice
`Y × {t}`. -/
theorem evenSigOp_slice_selfDual_at (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0) {t : ℝ}
    (hsd : ∀ y, metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w (y, t) =
      w (y, t)) :
    evenSignatureOperator3 h o (0, slice t w) =
      (0, slice t (DifferentialForm.exteriorDerivative (normal w))) := by
  have hn : slice t (normal w) = metricHodgeStar3Two h o (slice t w) :=
    (slice_normal_congr_point hsd).symm.trans (slice_normal_hodgeStarTwoForm_product h o w t)
  rw [evenSignatureOperator3_apply, exteriorDerivative_slice_of_closed hd, ← hn,
    slice_exteriorDerivative]
  have h0 : DifferentialForm.exteriorDerivative (0 : DifferentialForm (𝓡 3) Y 0) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) 0).map_zero
  rw [h0, map_zero, map_zero, neg_zero, zero_add]

/-- `B (0, w|_t) = (0, -(d ι_{∂t} w)|_t)` for a closed two-form which is anti-self-dual along
the slice `Y × {t}`. -/
theorem evenSigOp_slice_antiSelfDual_at (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0) {t : ℝ}
    (hasd : ∀ y, metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w (y, t) =
      (-w) (y, t)) :
    evenSignatureOperator3 h o (0, slice t w) =
      (0, -slice t (DifferentialForm.exteriorDerivative (normal w))) := by
  have hn : -slice t (normal w) = metricHodgeStar3Two h o (slice t w) := by
    rw [← slice_neg, ← normal_neg]
    exact (slice_normal_congr_point hasd).symm.trans (slice_normal_hodgeStarTwoForm_product h o w t)
  rw [evenSignatureOperator3_apply, exteriorDerivative_slice_of_closed hd, ← hn]
  have h0 : DifferentialForm.exteriorDerivative (0 : DifferentialForm (𝓡 3) Y 0) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) 0).map_zero
  have hneg : DifferentialForm.exteriorDerivative (-slice t (normal w)) =
      -DifferentialForm.exteriorDerivative (slice t (normal w)) :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) 1).map_neg _
  rw [h0, map_zero, map_zero, neg_zero, zero_add, hneg, slice_exteriorDerivative]

variable [CompactSpace Y]

theorem inner_evenSigBasis_evenSigOp (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h o)
    (v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h o i) (evenFormToL2 h (evenSignatureOperator3 h o v)) =
      evenSigEigenvalue h o i * inner ℝ (evenSigBasis h o i) (evenFormToL2 h v) := by
  have hspec := evenSigEigenvalue_spec h o
  have hsym : inner ℝ (evenFormToL2 h (evenSignatureOperator3 h o (evenSigForm h o i)))
      (evenFormToL2 h v) = inner ℝ (evenFormToL2 h (evenSigForm h o i))
        (evenFormToL2 h (evenSignatureOperator3 h o v)) := by
    rw [inner_evenFormToL2, inner_evenFormToL2]
    exact evenSignatureOperator3_symmetric h o _ v
  rw [← hspec.1 i, ← hsym, hspec.2.1 i, map_smul]
  exact real_inner_smul_left (evenFormToL2 h (evenSigForm h o i)) (evenFormToL2 h v) _

/-- **Closed two-forms anti-self-dual on `u ≥ 0` solve `(∂_u + B) f = 0` on the half-cylinder.** -/
theorem isHalfCylinderSolution_of_asd_on (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : ∀ p : Y × ℝ, 0 ≤ p.2 →
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w p = (-w) p) :
    IsHalfCylinderSolution (evenSigBasis h o) (evenSigEigenvalue h o)
      (fun u => evenFormToL2 h (0, slice u w)) := by
  intro i u hu
  have h1 := (hasDerivAt_inner_evenSigBasis_slice h o i hd u).hasDerivWithinAt
    (s := Ici (0 : ℝ))
  have hneg : ((0 : DifferentialForm (𝓡 3) Y 0),
      slice u (DifferentialForm.exteriorDerivative (normal w))) =
      -evenSignatureOperator3 h o (0, slice u w) := by
    rw [evenSigOp_slice_antiSelfDual_at h o hd (fun y => hasd (y, u) hu), Prod.neg_mk, neg_zero,
      neg_neg]
  rw [hneg, map_neg, inner_neg_right, inner_evenSigBasis_evenSigOp] at h1
  convert h1 using 1
  ring

/-- **Closed two-forms self-dual on `u ≥ 0` solve `(∂_u - B) f = 0` on the half-cylinder.** -/
theorem isHalfCylinderSolution_of_sd_on (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : ∀ p : Y × ℝ, 0 ≤ p.2 →
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w p = w p) :
    IsHalfCylinderSolution (evenSigBasis h o) (fun i => -evenSigEigenvalue h o i)
      (fun u => evenFormToL2 h (0, slice u w)) := by
  intro i u hu
  have h1 := (hasDerivAt_inner_evenSigBasis_slice h o i hd u).hasDerivWithinAt
    (s := Ici (0 : ℝ))
  rw [← evenSigOp_slice_selfDual_at h o hd (fun y => hsd (y, u) hu), inner_evenSigBasis_evenSigOp] at h1
  convert h1 using 1
  ring

end LocalCollar

section ZeroModes
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **A closed two-form on a closed three-manifold that is `L²`-orthogonal to all harmonic
two-forms is exact.** -/
theorem exact_of_orthogonal_harmonic3 (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {α : DifferentialForm (𝓡 3) Y 2}
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (horth : ∀ β : DifferentialForm (𝓡 3) Y 2, metricHodgeLaplacian3Two h o β = 0 →
      metricFormL2Inner h α β = 0) :
    ∃ θ : DifferentialForm (𝓡 3) Y 1, α = DifferentialForm.exteriorDerivative θ := by
  set p := smoothTwoFormCurvatureKernelProjection h α with hp
  have hph := metricHodgeLaplacian3Two_smoothProjection h o α
  have hp0 : p = 0 := by
    have h1 := horth p hph
    obtain ⟨hd, hδ⟩ := (metricHodgeLaplacian3Two_eq_zero_iff h o p).mp hph
    have h2 := metricHodgeLaplacian3Two_pairing h o (smoothTwoFormCurvatureGreen h α) p
    rw [metricHodgeLaplacian3Two_smoothGreen, hd, hδ, metricFormL2Inner_zero_right,
      metricFormL2Inner_zero_right, add_zero, ← hp] at h2
    have h3 : metricFormL2Inner h p p = 0 := by
      have h4 : metricFormL2Inner h (α - p) p =
          metricFormL2Inner h α p - metricFormL2Inner h p p := by
        rw [sub_eq_add_neg, metricFormL2Inner_add_left, ← neg_one_smul ℝ p,
          metricFormL2Inner_smul_left]
        ring
      rw [h4, h1] at h2
      linarith
    exact (metricFormL2Inner_self_eq_zero h p).mp h3
  refine ⟨metricCodifferential3Two h o (smoothTwoFormCurvatureGreen h α), ?_⟩
  have := closed_twoForm_sub_projection_eq_exteriorDerivative3 h o α hα
  rw [← hp, hp0, sub_zero] at this
  exact this

/-- Harmonic two-forms only meet the zero modes of `B`. -/
theorem inner_evenSigBasis_harmonic_eq_zero (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {β : DifferentialForm (𝓡 3) Y 2}
    (hβ : metricHodgeLaplacian3Two h o β = 0) (i : evenSigIdx h o)
    (hi : evenSigEigenvalue h o i ≠ 0) :
    inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, β)) = 0 := by
  have hB : evenSignatureOperator3 h o (0, β) = 0 := by
    obtain ⟨hd, hδ⟩ := (metricHodgeLaplacian3Two_eq_zero_iff h o β).mp hβ
    exact (evenSignatureOperator3_eq_zero_iff h o _).mpr
      ⟨(DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) 0).map_zero, hd, hδ⟩
  have h1 := inner_evenSigBasis_evenSigOp h o i (0, β)
  rw [hB, map_zero, inner_zero_right] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hi

/-- **Slices with no zero-mode component are exact.** If the class of `(0, α)` has no component
along the eigenvalue-`0` eigenforms of `B`, then the closed two-form `α` is exact. -/
theorem exact_of_zeroModes (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {α : DifferentialForm (𝓡 3) Y 2}
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hzero : ∀ i, evenSigEigenvalue h o i = 0 →
      inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, α)) = 0) :
    ∃ θ : DifferentialForm (𝓡 3) Y 1, α = DifferentialForm.exteriorDerivative θ := by
  refine exact_of_orthogonal_harmonic3 h o hα fun β hβ => ?_
  have hpar := (evenSigBasis h o).tsum_inner_mul_inner (evenFormToL2 h (0, α))
    (evenFormToL2 h (0, β))
  have hterm : ∀ i, inner ℝ (evenFormToL2 h (0, α)) (evenSigBasis h o i) *
      inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, β)) = 0 := by
    intro i
    by_cases hi : evenSigEigenvalue h o i = 0
    · rw [real_inner_comm, hzero i hi, zero_mul]
    · rw [inner_evenSigBasis_harmonic_eq_zero h o hβ i hi, mul_zero]
  simp only [hterm, tsum_zero] at hpar
  rw [inner_evenFormToL2] at hpar
  simpa using hpar.symm

end ZeroModes

end Collar

end IndexTheory

namespace IndexTheory

section EndPointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **Pullback preserves the pointwise exterior inner product** at points where the differential
is an isometry. -/
theorem metricExteriorInnerAt_pullback {n k : ℕ} (hn : 0 < n) (gM : SmoothRiemannianMetric I M)
    (gN : SmoothRiemannianMetric J N) (oM : ManifoldOrientation I M n) (φ : M → N)
    (hφ : ContMDiff I J ∞ φ) (x : M)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J (φ x)) (hL : ∀ v, L v = mfderiv I J φ x v)
    (hiso : ∀ v w, gN.inner (φ x) (L v) (L w) = gM.inner x v w)
    (β β' : DifferentialForm J N k) :
    metricExteriorInnerAt gM x (DifferentialForm.pullback φ hφ β x)
        (DifferentialForm.pullback φ hφ β' x) =
      metricExteriorInnerAt gN (φ x) (β (φ x)) (β' (φ x)) := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gM oM x hn
  let c := b.map L.toLinearEquiv
  have hc : ∀ i j, gN.inner (φ x) (c i) (c j) = if i = j then 1 else 0 := fun i j =>
    (hiso (b i) (b j)).trans (hb i j)
  have h1 := factorial_mul_metricExteriorInnerAt gM x b hb
    (DifferentialForm.pullback φ hφ β x) (DifferentialForm.pullback φ hφ β' x)
  have h2 := factorial_mul_metricExteriorInnerAt gN (φ x) c hc (β (φ x)) (β' (φ x))
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  apply mul_left_cancel₀ hfac
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomp : ∀ γ : DifferentialForm J N k,
      DifferentialForm.pullback φ hφ γ x (fun i => b (j i)) = γ (φ x) (fun i => c (j i)) := by
    intro γ
    rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [c, hL]
  rw [hcomp, hcomp]

end EndPointwise

section SliceNorm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **The tangential part has smaller norm**: `|w|_u (y)|_h ≤ |w (y, u)|_{h + du²}`. -/
theorem metricExteriorInnerAt_slice_le {k : ℕ} (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (u : ℝ) :
    metricExteriorInnerAt h y (Collar.slice u w y) (Collar.slice u w y) ≤
      metricExteriorInnerAt (Collar.productMetric h) (y, u) (w (y, u)) (w (y, u)) := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY y (by norm_num)
  have h1 := factorial_mul_metricExteriorInnerAt h y b hb (Collar.slice u w y)
    (Collar.slice u w y)
  have h2 := factorial_mul_metricExteriorInnerAt (Collar.productMetric h) (y, u)
    (Collar.productFrame b u) (Collar.productFrame_orthonormal h b hb u) (w (y, u)) (w (y, u))
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  refine le_of_mul_le_mul_left ?_ hfac
  rw [h1, h2]
  have hinj : Function.Injective (fun j : Fin k → Fin 3 => fun i => (j i).succ) := by
    intro j j' hjj
    funext i
    exact Fin.succ_injective _ (congrFun hjj i)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j : Fin k → Fin 4 => w (y, u) (fun i => Collar.productFrame b u (j i)) *
      w (y, u) (fun i => Collar.productFrame b u (j i)))
    (Finset.subset_univ (Finset.univ.map ⟨_, hinj⟩)) (fun j _ _ => mul_self_nonneg _)
  rw [Finset.sum_map] at hsub
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hsub
  have hs : Collar.slice u w y (fun i => b (j i)) =
      w (y, u) (fun i => Collar.productFrame b u (j i).succ) := by
    rw [Collar.slice_apply_apply]
    congr 1
    funext i
    rw [Collar.productFrame_succ]
    rfl
  simp only [Function.Embedding.coeFn_mk]
  rw [hs]

end SliceNorm

end IndexTheory
