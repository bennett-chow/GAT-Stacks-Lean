import IndexTheory.Geometry.SmoothMetricHodgeStar
import IndexTheory.Algebra.ExteriorHodgeIsometry

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory
section LinearAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem odd_innerBilin_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

private theorem sum_smul_exterior_tuple {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ j : Fin k → ι, α (fun i => e (j i)) •
      exteriorPower.ιMulti ℝ k (fun i => e (j i))) =
        (k.factorial : ℝ) • (exteriorPower.musicalEquiv k).symm α := by
  apply ext_inner_right ℝ
  intro w
  have h := exteriorPower.sum_mul_eq_factorial_mul_inner k e α
    (exteriorPower.musicalEquiv k w)
  simpa only [sum_inner, real_inner_smul_left, real_inner_smul_right, exteriorPower.musicalEquiv_apply,
    real_inner_comm, ContinuousLinearEquiv.symm_apply_apply] using h

omit [FiniteDimensional ℝ V] in
private theorem wedge_ιMulti {k l : ℕ} (u : Fin k → V) (v : Fin l → V) :
    exteriorPower.wedge ℝ V k l (exteriorPower.ιMulti ℝ k u)
      (exteriorPower.ιMulti ℝ l v) = exteriorPower.ιMulti ℝ (k+l) (Fin.append u v) := by
  ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti u v

private theorem odd_hodgeStar_contraction {ι : Type*} [Fintype ι] {k l : ℕ}
    (e : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k+l = Module.finrank ℝ V)
    (volForm : V [⋀^Fin (k+l)]→L[ℝ] ℝ)
    (hvolForm : ∀ w, (hkl ▸ vol.toLinearMap) (exteriorPower.ιMulti ℝ (k+l) w) = volForm w)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → V) :
    exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ V) odd_innerBilin_bijective vol hkl
        ((exteriorPower.musicalEquiv k).symm α)) v =
      (k.factorial : ℝ)⁻¹ * ∑ j : Fin k → ι,
        α (fun i => e (j i)) * volForm (Fin.append (fun i => e (j i)) v) := by
  rw [exteriorPower.musicalEquiv_apply, exteriorPower.hodgeStar_inner]
  have h := congrArg
    (fun u => exteriorPower.wedgePairing vol hkl u (exteriorPower.ιMulti ℝ l v))
    (sum_smul_exterior_tuple k e α)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  have hterm (j : Fin k → ι) :
      exteriorPower.wedgePairing vol hkl
        (exteriorPower.ιMulti ℝ k (fun i => e (j i))) (exteriorPower.ιMulti ℝ l v) =
      volForm (Fin.append (fun i => e (j i)) v) := by
    change (hkl ▸ vol.toLinearMap) (exteriorPower.wedge ℝ V k l _ _) = _
    rw [wedge_ιMulti, hvolForm]
  simp_rw [hterm] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]

private theorem odd_hodgeStar_inner_map {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k l : ℕ} (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (hkl : k+l = Module.finrank ℝ V)
    (u v : ⋀[ℝ]^k V) :
    ⟪exteriorPower.hodgeStar (innerₗ V) odd_innerBilin_bijective vol hkl u,
      exteriorPower.hodgeStar (innerₗ V) odd_innerBilin_bijective vol hkl v⟫ = ⟪u, v⟫ := by
  have hn : ‖vol.toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector b vol.toLinearMap]
    change ‖vol b.toBasis.topVector‖ = 1
    rw [hvol, norm_one]
  simpa only [hn, one_pow, one_mul] using
    exteriorPower.hodgeStar_inner_map vol hkl u v

omit [FiniteDimensional ℝ V] in
private theorem wedgePairing_three_one
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (h4 : 4 = Module.finrank ℝ V) (u : ⋀[ℝ]^3 V) (v : ⋀[ℝ]^1 V) :
    exteriorPower.wedgePairing vol (show 3+1 = Module.finrank ℝ V from h4) u v =
      -exteriorPower.wedgePairing vol (show 1+3 = Module.finrank ℝ V from h4) v u := by
  let L := exteriorPower.wedgePairing vol (show 3+1 = Module.finrank ℝ V from h4)
  let R := -(exteriorPower.wedgePairing vol (show 1+3 = Module.finrank ℝ V from h4)).flip
  have he : L = R := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro b
    have hw : exteriorPower.wedge ℝ V 3 1 (exteriorPower.ιMulti ℝ 3 a)
        (exteriorPower.ιMulti ℝ 1 b) =
        -exteriorPower.wedge ℝ V 1 3 (exteriorPower.ιMulti ℝ 1 b)
          (exteriorPower.ιMulti ℝ 3 a) := by
      apply Subtype.ext
      simpa only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
        exteriorPower.ιMulti_apply_coe, Submodule.coe_neg, pow_succ, pow_zero,
        one_mul, neg_mul, mul_neg, neg_neg, Units.neg_smul, one_smul] using
        ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℝ a b
    change (h4 ▸ vol.toLinearMap) (exteriorPower.wedge ℝ V 3 1 _ _) =
      - (h4 ▸ vol.toLinearMap) (exteriorPower.wedge ℝ V 1 3 _ _)
    erw [hw, map_neg]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun he u) v

private theorem odd_hodgeStar_three_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (h4 : 4 = Module.finrank ℝ V)
    (u : ⋀[ℝ]^1 V) :
    exteriorPower.hodgeStar (k := 3) (l := 1) (innerₗ V) odd_innerBilin_bijective vol h4
      (exteriorPower.hodgeStar (k := 1) (l := 3) (innerₗ V) odd_innerBilin_bijective vol h4 u) = -u := by
  apply ext_inner_right ℝ
  intro v
  rw [exteriorPower.hodgeStar_inner, wedgePairing_three_one vol h4, ← exteriorPower.hodgeStar_inner,
    odd_hodgeStar_inner_map b vol hvol, inner_neg_left, real_inner_comm]

private theorem odd_hodgeStar_one_three {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (h4 : 4 = Module.finrank ℝ V)
    (u : ⋀[ℝ]^3 V) :
    exteriorPower.hodgeStar (k := 1) (l := 3) (innerₗ V) odd_innerBilin_bijective vol h4
      (exteriorPower.hodgeStar (k := 3) (l := 1) (innerₗ V) odd_innerBilin_bijective vol h4 u) = -u := by
  obtain ⟨v, rfl⟩ :=
    (exteriorPower.hodgeStar (k := 1) (l := 3) (innerₗ V)
      odd_innerBilin_bijective vol h4).surjective u
  rw [odd_hodgeStar_three_one b vol hvol h4, map_neg]

end LinearAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private def oddStarOneSlots : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def oddStarThreeSlots : Equiv.Perm (Fin 7) where
  toFun := ![0, 2, 4, 6, 1, 3, 5]
  invFun := ![0, 4, 1, 5, 2, 6, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def oddStarInput {k : ℕ} (e : Equiv.Perm (Fin (4+k)))
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M k) :
    Tensor0SField (I := I) (M := M) (n := ∞) (4+k) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ e
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def oddStarOneTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 1) :
    Tensor0SField (I := I) (M := M) (n := ∞) 3 :=
  metricTraceFirstTwoField g (oddStarInput oddStarOneSlots g o α)

private def oddStarThreeTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 3) :
    Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  (1 / 6 : ℝ) • metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g
      (metricTraceFirstTwoField (s := 5) g (oddStarInput (k := 3) oddStarThreeSlots g o α)))

private theorem odd_trace_apply {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  rfl

private theorem oddStarOneTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 3 → TangentSpace I x) :
    oddStarOneTensor g o α x v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x ![b i] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [oddStarOneTensor, odd_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [oddStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  · change α x _ = _
    congr 1
    funext k
    fin_cases k
    rfl

private theorem oddStarThreeTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    oddStarThreeTensor g o α x v =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, b k, v 0] * α x ![b i, b j, b k] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 6 : ℝ) * (metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g
      (metricTraceFirstTwoField (s := 5) g (oddStarInput (k := 3) oddStarThreeSlots g o α)))) x v = _
  congr 1
  rw [odd_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [odd_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [odd_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [oddStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext a
    fin_cases a <;> rfl
  · change α x _ = _
    congr 1
    funext a
    fin_cases a <;> rfl

private theorem odd_metricVolume_cast {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    (o.dimension_eq.symm ▸ (metricExteriorVolume g o x).toLinearMap)
      (exteriorPower.ιMulti ℝ n v) = metricVolumeFormAt g o x v := by
  have hn := o.dimension_eq
  subst n
  exact metricExteriorVolume_ιMulti g o x v

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def canonicalOddStarAt {k l : ℕ} (hkl : k+l = 4)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M k) (x : M) :
    TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact exteriorPower.musicalEquiv l
    (exteriorPower.hodgeStar (k := k) (l := l) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      (hkl.trans o.dimension_eq.symm) ((exteriorPower.musicalEquiv k).symm (α x)))

private theorem odd_sum_tuples {ι : Type*} [Fintype ι] (n : ℕ)
    (f : (Fin (n+1) → ι) → ℝ) :
    (∑ a, f a) = ∑ i, ∑ a : Fin n → ι, f (Fin.cons i a) := by
  classical
  have h := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)) f
  rw [Fintype.sum_prod_type] at h
  convert h.symm using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rfl

private theorem odd_sum_reverse_three {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ k, ∑ j, ∑ i, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun k i => f i _ k)]
  rw [Finset.sum_comm]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem oddStarOneTensor_eq_canonical
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) :
    oddStarOneTensor g o α x =
      (canonicalOddStarAt (k := 1) (l := 3) rfl g o α x).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [oddStarOneTensor_apply g o α x b hb]
  change _ = exteriorPower.musicalEquiv 3
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 1).symm (α x))) v
  erw [odd_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (odd_metricVolume_cast g o x)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, odd_sum_tuples,
    Fintype.sum_unique]
  simp only [ob, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    fin_cases a
    rfl
  · congr 1
    funext a
    fin_cases a <;> rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem oddStarThreeTensor_eq_canonical
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) :
    oddStarThreeTensor g o α x =
      (canonicalOddStarAt (k := 3) (l := 1) rfl g o α x).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [oddStarThreeTensor_apply g o α x b hb]
  change _ = exteriorPower.musicalEquiv 1
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 3).symm (α x))) v
  erw [odd_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (odd_metricVolume_cast g o x)]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, one_div]
  congr 1
  simp only [odd_sum_tuples, Fintype.sum_unique]
  rw [odd_sum_reverse_three]
  simp only [ob, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · congr 1
    funext a
    fin_cases a <;> rfl

private def smoothOddStar {k l : ℕ} (hkl : k+l = 4)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M k)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) l)
    (hA : ∀ x, A x = (canonicalOddStarAt hkl g o α x).toContinuousMultilinearMap) :
    DifferentialForm I M l :=
  ⟨canonicalOddStarAt hkl g o α, by
    have he : canonicalOddStarAt hkl g o α =
        fun x => ContinuousMultilinearMap.alternatizationCLM (A x) := by
      funext x
      rw [hA, ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
    rw [he]
    exact A.contMDiff.multilinear_bundle_alternatization⟩

private def smoothStarOne (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 1) : DifferentialForm I M 3 :=
  smoothOddStar rfl g o α (oddStarOneTensor g o α) (oddStarOneTensor_eq_canonical g o α)

private def smoothStarThree (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 3) : DifferentialForm I M 1 :=
  smoothOddStar rfl g o α (oddStarThreeTensor g o α) (oddStarThreeTensor_eq_canonical g o α)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothStar_three_one
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) : smoothStarThree g o (smoothStarOne g o α) = -α := by
  apply ContMDiffSection.ext
  intro x
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hneg : (-α) x = -(α x) := by
    apply ContinuousAlternatingMap.ext
    intro v
    change (-1 : ℝ) * α x v = -(α x v)
    ring
  rw [hneg]
  change exteriorPower.musicalEquiv 1
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 3).symm (exteriorPower.musicalEquiv 3
        (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
          (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 1).symm (α x)))))) = -(α x)
  erw [ContinuousLinearEquiv.symm_apply_apply,
    odd_hodgeStar_three_one ob (metricExteriorVolume g o x)
      (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
        metricExteriorVolume_topVector g o x b hb hp),
    map_neg, ContinuousLinearEquiv.apply_symm_apply]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothStar_one_three
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) : smoothStarOne g o (smoothStarThree g o α) = -α := by
  apply ContMDiffSection.ext
  intro x
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hneg : (-α) x = -(α x) := by
    apply ContinuousAlternatingMap.ext
    intro v
    change (-1 : ℝ) * α x v = -(α x v)
    ring
  rw [hneg]
  change exteriorPower.musicalEquiv 3
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 1).symm (exteriorPower.musicalEquiv 1
        (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) odd_innerBilin_bijective
          (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 3).symm (α x)))))) = -(α x)
  erw [ContinuousLinearEquiv.symm_apply_apply,
    odd_hodgeStar_one_three ob (metricExteriorVolume g o x)
      (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
        metricExteriorVolume_topVector g o x b hb hp),
    map_neg, ContinuousLinearEquiv.apply_symm_apply]

private def smoothStarOneLinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 3 where
  toFun := smoothStarOne g o
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    change canonicalOddStarAt rfl g o (α+β) x = _
    simp only [canonicalOddStarAt, ContMDiffSection.coe_add, Pi.add_apply, map_add]
    rfl
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    change canonicalOddStarAt rfl g o (c • α) x = _
    simp only [canonicalOddStarAt, DifferentialForm.smul_apply, map_smul]
    rfl

private def smoothStarThreeLinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 3 →ₗ[ℝ] DifferentialForm I M 1 where
  toFun := smoothStarThree g o
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    change canonicalOddStarAt rfl g o (α+β) x = _
    simp only [canonicalOddStarAt, ContMDiffSection.coe_add, Pi.add_apply, map_add]
    rfl
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    change canonicalOddStarAt rfl g o (c • α) x = _
    simp only [canonicalOddStarAt, DifferentialForm.smul_apply, map_smul]
    rfl

/-- The canonical Hodge star from smooth one-forms to smooth three-forms in
four dimensions. Its inverse is minus the star from three-forms to one-forms. -/
def metricHodgeStarOneForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 1 ≃ₗ[ℝ] DifferentialForm I M 3 where
  __ := smoothStarOneLinear g o
  invFun α := -smoothStarThree g o α
  left_inv α := by
    change -(smoothStarThree g o (smoothStarOne g o α)) = α
    rw [smoothStar_three_one, neg_neg]
  right_inv α := by
    change smoothStarOneLinear g o (-smoothStarThree g o α) = α
    rw [map_neg]
    change -(smoothStarOne g o (smoothStarThree g o α)) = α
    rw [smoothStar_one_three, neg_neg]

/-- The canonical Hodge star from smooth three-forms to smooth one-forms in
four dimensions. Its inverse is minus the star from one-forms to three-forms. -/
def metricHodgeStarThreeForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 3 ≃ₗ[ℝ] DifferentialForm I M 1 where
  __ := smoothStarThreeLinear g o
  invFun α := -smoothStarOne g o α
  left_inv α := by
    change -(smoothStarOne g o (smoothStarThree g o α)) = α
    rw [smoothStar_one_three, neg_neg]
  right_inv α := by
    change smoothStarThreeLinear g o (-smoothStarOne g o α) = α
    rw [map_neg]
    change -(smoothStarThree g o (smoothStarOne g o α)) = α
    rw [smoothStar_three_one, neg_neg]

@[simp] theorem metricHodgeStarThreeForm_oneForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    metricHodgeStarThreeForm g o (metricHodgeStarOneForm g o α) = -α :=
  smoothStar_three_one g o α

@[simp] theorem metricHodgeStarOneForm_threeForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricHodgeStarOneForm g o (metricHodgeStarThreeForm g o α) = -α :=
  smoothStar_one_three g o α

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Fiberwise agreement with the canonical exterior Hodge star for the actual
metric and orientation, transported by the musical equivalence. -/
theorem metricHodgeStarOneForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    metricHodgeStarOneForm g o α x = exteriorPower.musicalEquiv 3
      (exteriorPower.hodgeStar (k := 1) (l := 3) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 1).symm (α x))) := rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Fiberwise agreement with the canonical exterior Hodge star for the actual
metric and orientation, transported by the musical equivalence. -/
theorem metricHodgeStarThreeForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    metricHodgeStarThreeForm g o α x = exteriorPower.musicalEquiv 1
      (exteriorPower.hodgeStar (k := 3) (l := 1) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 3).symm (α x))) := rfl

@[simp] theorem metricHodgeStarOneForm_symm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    (metricHodgeStarOneForm g o).symm α = -metricHodgeStarThreeForm g o α := rfl

@[simp] theorem metricHodgeStarThreeForm_symm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    (metricHodgeStarThreeForm g o).symm α = -metricHodgeStarOneForm g o α := rfl

/-- Orthonormal evaluation of the one-form star by contraction with metric
volume. The contracted input vector occupies the first volume slot. -/
theorem metricHodgeStarOneForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 3 → TangentSpace I x) :
    metricHodgeStarOneForm g o α x v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x ![b i] := by
  have h := congrArg (fun A => A v) (oddStarOneTensor_eq_canonical g o α x)
  change oddStarOneTensor g o α x v = metricHodgeStarOneForm g o α x v at h
  exact h.symm.trans (oddStarOneTensor_apply g o α x b hb v)

/-- Orthonormal evaluation of the three-form star uses one sixth of the
ordered triple contraction with metric volume, in input-first slot order. -/
theorem metricHodgeStarThreeForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    metricHodgeStarThreeForm g o α x v =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, b k, v 0] * α x ![b i, b j, b k] := by
  have h := congrArg (fun A => A v) (oddStarThreeTensor_eq_canonical g o α x)
  change oddStarThreeTensor g o α x v = metricHodgeStarThreeForm g o α x v at h
  exact h.symm.trans (oddStarThreeTensor_apply g o α x b hb v)

end IndexTheory
