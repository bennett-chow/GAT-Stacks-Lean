import IndexTheory.Integration.FormalAdjointTwoForm
import IndexTheory.Analysis.TwoFormCurvatureEigenformRegularity
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-!
# The even-form odd signature operator on closed oriented Riemannian three-manifolds

The pointwise metric Hodge star in every degree (with `⋆⋆ = (-1)^{kl}`), the smooth stars on a
three-manifold, the codifferentials `δ₁ = -⋆d⋆`, `δ₂ = ⋆d⋆`, `δ₃ = -⋆d` proved to be the actual
`L²` adjoints of `d`, and the Hodge Laplacians in degrees zero and two. The APS even-form
operator `B(f, w) = (-⋆dw, ⋆df + d⋆w)` on `Ω⁰ × Ω²` is formally self-adjoint, satisfies
`B² = Δ₀ × Δ₂`, and has kernel the harmonic forms. The stars are parallel and each codifferential
equals minus the trace of the Levi-Civita derivative.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

section Ring
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem oso_eqRec_apply {k l : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    (h : k = l) (f : ⋀[R]^l M →ₗ[R] N) (x : ⋀[R]^k M) :
    (h ▸ f) x = f ⟨(x : ExteriorAlgebra R M), h ▸ x.2⟩ := by
  subst h
  rfl

private theorem oso_units_smul (n : ℕ) (z : ExteriorAlgebra R M) :
    ((-1 : ℤˣ) ^ n) • z = ((-1 : R) ^ n) • z := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, Units.neg_smul, one_smul, neg_smul, one_smul]

/-- Graded commutativity of the top-degree wedge pairing:
`vol (u ∧ v) = (-1)^(k l) vol (v ∧ u)`. -/
theorem wedgePairing_comm {k l : ℕ}
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (hlk : l + k = Module.finrank R M)
    (u : ⋀[R]^k M) (v : ⋀[R]^l M) :
    exteriorPower.wedgePairing vol hkl u v =
      (-1 : R) ^ (k * l) * exteriorPower.wedgePairing vol hlk v u := by
  let L := exteriorPower.wedgePairing vol hkl
  let Rm := ((-1 : R) ^ (k * l)) • (exteriorPower.wedgePairing vol hlk).flip
  have he : L = Rm := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro b
    have hw : ((exteriorPower.wedge R M k l (exteriorPower.ιMulti R k a)
        (exteriorPower.ιMulti R l b) : ⋀[R]^(k + l) M) : ExteriorAlgebra R M) =
        ((-1 : R) ^ (k * l)) • ((exteriorPower.wedge R M l k (exteriorPower.ιMulti R l b)
          (exteriorPower.ιMulti R k a) : ⋀[R]^(l + k) M) : ExteriorAlgebra R M) := by
      simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
        exteriorPower.ιMulti_apply_coe]
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, oso_units_smul, mul_comm l k]
    change (hkl ▸ vol.toLinearMap) (exteriorPower.wedge R M k l _ _) =
      ((-1 : R) ^ (k * l)) • (hlk ▸ vol.toLinearMap) (exteriorPower.wedge R M l k _ _)
    rw [oso_eqRec_apply hkl, oso_eqRec_apply hlk, ← map_smul]
    congr 1
    apply Subtype.ext
    exact hw
  have h := LinearMap.congr_fun (LinearMap.congr_fun he u) v
  simpa only [L, Rm, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul] using h

end Ring

section InnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem oso_innerBilin_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

/-- For a unit volume element (value `±1` on the top vector of an orthonormal basis), the
Hodge star of an inner-product space in degrees `k + l = n` satisfies `** = (-1)^(k l)`.
The bijectivity certificate `hB` of the inner product is a proposition, so the statement does
not depend on which proof is supplied. -/
theorem hodgeStar_hodgeStar {ι : Type*} [Fintype ι] [LinearOrder ι] {k l : ℕ}
    (hB : Function.Bijective (innerₗ V)) (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : ‖vol b.toBasis.topVector‖ = 1)
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V)
    (u : ⋀[ℝ]^k V) :
    exteriorPower.hodgeStar (innerₗ V) hB vol hlk
      (exteriorPower.hodgeStar (innerₗ V) hB vol hkl u) =
        ((-1 : ℝ) ^ (k * l)) • u := by
  have hn : ‖vol.toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector b vol.toLinearMap]
    exact hvol
  apply ext_inner_right ℝ
  intro v
  rw [exteriorPower.hodgeStar_inner, wedgePairing_comm vol hlk hkl, ← exteriorPower.hodgeStar_inner,
    exteriorPower.hodgeStar_inner_map, hn, one_pow, one_mul, real_inner_smul_left,
    real_inner_comm, mul_comm l k]

end InnerProduct
section Contraction
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem oso_sum_smul_exterior_tuple {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ j : Fin k → ι, α (fun i => e (j i)) •
      exteriorPower.ιMulti ℝ k (fun i => e (j i))) =
        (k.factorial : ℝ) • (exteriorPower.musicalEquiv k).symm α := by
  apply ext_inner_right ℝ
  intro w
  have h := exteriorPower.sum_mul_eq_factorial_mul_inner k e α
    (exteriorPower.musicalEquiv k w)
  simpa only [sum_inner, real_inner_smul_left, real_inner_smul_right,
    exteriorPower.musicalEquiv_apply, real_inner_comm,
    ContinuousLinearEquiv.symm_apply_apply] using h

omit [FiniteDimensional ℝ V] in
private theorem oso_wedge_ιMulti {k l : ℕ} (u : Fin k → V) (v : Fin l → V) :
    exteriorPower.wedge ℝ V k l (exteriorPower.ιMulti ℝ k u)
      (exteriorPower.ιMulti ℝ l v) = exteriorPower.ιMulti ℝ (k+l) (Fin.append u v) := by
  ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti u v

private theorem oso_hodgeStar_contraction {ι : Type*} [Fintype ι] {k l : ℕ}
    (e : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k+l = Module.finrank ℝ V)
    (volForm : V [⋀^Fin (k+l)]→L[ℝ] ℝ)
    (hvolForm : ∀ w, (hkl ▸ vol.toLinearMap) (exteriorPower.ιMulti ℝ (k+l) w) = volForm w)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → V) :
    exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ V) oso_innerBilin_bijective vol hkl
        ((exteriorPower.musicalEquiv k).symm α)) v =
      (k.factorial : ℝ)⁻¹ * ∑ j : Fin k → ι,
        α (fun i => e (j i)) * volForm (Fin.append (fun i => e (j i)) v) := by
  rw [exteriorPower.musicalEquiv_apply, exteriorPower.hodgeStar_inner]
  have h := congrArg
    (fun u => exteriorPower.wedgePairing vol hkl u (exteriorPower.ιMulti ℝ l v))
    (oso_sum_smul_exterior_tuple k e α)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  have hterm (j : Fin k → ι) :
      exteriorPower.wedgePairing vol hkl
        (exteriorPower.ιMulti ℝ k (fun i => e (j i))) (exteriorPower.ιMulti ℝ l v) =
      volForm (Fin.append (fun i => e (j i)) v) := by
    change (hkl ▸ vol.toLinearMap) (exteriorPower.wedge ℝ V k l _ _) = _
    rw [oso_wedge_ιMulti, hvolForm]
  simp_rw [hterm] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]

end Contraction

section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The pointwise Hodge star `⋀^k T*_x M → ⋀^l T*_x M`, `k + l = n`, of an oriented
Riemannian `n`-manifold: Mathlib's exterior-power Hodge star for the metric inner product and
the metric volume element, transported to covariant alternating tensors by the musical
equivalence. -/
def metricHodgeStarAt {n k l : ℕ} (hkl : k + l = n) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ := by
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact exteriorPower.musicalEquiv l
    (exteriorPower.hodgeStar (k := k) (l := l) (innerₗ (TangentSpace I x))
      oso_innerBilin_bijective (metricExteriorVolume g o x)
      (hkl.trans o.dimension_eq.symm) ((exteriorPower.musicalEquiv k).symm α))

theorem metricHodgeStarAt_add {n k l : ℕ} (hkl : k + l = n) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricHodgeStarAt hkl g o x (α + β) =
      metricHodgeStarAt hkl g o x α + metricHodgeStarAt hkl g o x β := by
  simp only [metricHodgeStarAt, map_add]

theorem metricHodgeStarAt_smul {n k l : ℕ} (hkl : k + l = n) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) (c : ℝ) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricHodgeStarAt hkl g o x (c • α) = c • metricHodgeStarAt hkl g o x α := by
  simp only [metricHodgeStarAt, map_smul]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- On an oriented Riemannian manifold of positive dimension `n`, the pointwise Hodge star
satisfies `** = (-1)^(k l)` on `k`-covectors, `k + l = n`. -/
theorem metricHodgeStarAt_metricHodgeStarAt {n k l : ℕ} (hkl : k + l = n) (hlk : l + k = n)
    (hn : 0 < n) (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricHodgeStarAt hlk g o x (metricHodgeStarAt hkl g o x α) = ((-1 : ℝ) ^ (k * l)) • α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x hn
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hvol : ‖metricExteriorVolume g o x ob.toBasis.topVector‖ = 1 := by
    rw [show ob.toBasis = b by simp only [ob, Module.Basis.toBasis_toOrthonormalBasis],
      metricExteriorVolume_topVector g o x b hb hp, norm_one]
  change exteriorPower.musicalEquiv k
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) (hlk.trans o.dimension_eq.symm)
      ((exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
        (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
          (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
          ((exteriorPower.musicalEquiv k).symm α))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    hodgeStar_hodgeStar oso_innerBilin_bijective ob (metricExteriorVolume g o x) hvol, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The pointwise Hodge star is an isometry for the canonical exterior inner product. -/
theorem metricExteriorInnerAt_metricHodgeStarAt {n k l : ℕ} (hkl : k + l = n) (hn : 0 < n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (metricHodgeStarAt hkl g o x α) (metricHodgeStarAt hkl g o x β) =
      metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x hn
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hn1 : ‖(metricExteriorVolume g o x).toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector ob
      (metricExteriorVolume g o x).toLinearMap]
    change ‖metricExteriorVolume g o x ob.toBasis.topVector‖ = 1
    rw [show ob.toBasis = b by simp only [ob, Module.Basis.toBasis_toOrthonormalBasis],
      metricExteriorVolume_topVector g o x b hb hp, norm_one]
  have h := exteriorPower.hodgeStar_inner_map (k := k) (l := l)
    (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
    ((exteriorPower.musicalEquiv k).symm α) ((exteriorPower.musicalEquiv k).symm β)
  rw [hn1, one_pow, one_mul] at h
  unfold metricExteriorInnerAt
  change ⟪(exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
        (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
        ((exteriorPower.musicalEquiv k).symm α))),
    (exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
        (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
        ((exteriorPower.musicalEquiv k).symm β)))⟫ = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact h

/-! ### Smooth Hodge stars on an oriented Riemannian three-manifold -/

private def osoStarInput {k : ℕ} (e : Equiv.Perm (Fin (3 + k)))
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M k) :
    Tensor0SField (I := I) (M := M) (n := ∞) (3 + k) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ e
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def osoSlotsOne : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def osoSlotsTwo : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def osoSlotsThree : Equiv.Perm (Fin 6) where
  toFun := ![0, 2, 4, 1, 3, 5]
  invFun := ![0, 3, 1, 4, 2, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def osoStarZeroTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 0) :
    Tensor0SField (I := I) (M := M) (n := ∞) 3 :=
  osoStarInput (k := 0) (Equiv.refl _) g o α

private def osoStarOneTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) :
    Tensor0SField (I := I) (M := M) (n := ∞) 2 :=
  metricTraceFirstTwoField g (osoStarInput osoSlotsOne g o α)

private def osoStarTwoTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  (1 / 2 : ℝ) • metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g (osoStarInput (k := 2) osoSlotsTwo g o α))

private def osoStarThreeTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) :
    Tensor0SField (I := I) (M := M) (n := ∞) 0 :=
  (1 / 6 : ℝ) • metricTraceFirstTwoField (s := 0) g
    (metricTraceFirstTwoField (s := 2) g
      (metricTraceFirstTwoField (s := 4) g (osoStarInput (k := 3) osoSlotsThree g o α)))

private theorem oso_trace_apply {s : ℕ}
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

private theorem osoStarZeroTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 0) (x : M) (v : Fin 3 → TangentSpace I x) :
    osoStarZeroTensor g o α x v = metricVolumeFormAt g o x v * α x ![] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [osoStarZeroTensor, osoStarInput, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    rfl
  · change α x _ = _
    congr 1
    funext a
    exact Fin.elim0 a

private theorem osoStarOneTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    osoStarOneTensor g o α x v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x ![b i] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [osoStarOneTensor, oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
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
    fin_cases a
    rfl

private theorem osoStarTwoTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    osoStarTwoTensor g o α x v =
      (1 / 2 : ℝ) * ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, v 0] * α x ![b i, b j] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 2 : ℝ) * (metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g (osoStarInput (k := 2) osoSlotsTwo g o α))) x v = _
  congr 1
  rw [oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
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

private theorem osoStarThreeTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 0 → TangentSpace I x) :
    osoStarThreeTensor g o α x v =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, b k] * α x ![b i, b j, b k] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 6 : ℝ) * (metricTraceFirstTwoField (s := 0) g
    (metricTraceFirstTwoField (s := 2) g
      (metricTraceFirstTwoField (s := 4) g (osoStarInput (k := 3) osoSlotsThree g o α)))) x v = _
  congr 1
  rw [oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [oso_trace_apply g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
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

private theorem oso_metricVolume_cast {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    (o.dimension_eq.symm ▸ (metricExteriorVolume g o x).toLinearMap)
      (exteriorPower.ιMulti ℝ n v) = metricVolumeFormAt g o x v := by
  have hn := o.dimension_eq
  subst n
  exact metricExteriorVolume_ιMulti g o x v

private theorem oso_sum_tuples {ι : Type*} [Fintype ι] (n : ℕ)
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

private theorem oso_sum_reverse_three {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ k, ∑ j, ∑ i, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun k i => f i _ k)]
  rw [Finset.sum_comm]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem osoStarZeroTensor_eq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 0) (x : M) :
    osoStarZeroTensor g o α x =
      (metricHodgeStarAt (k := 0) (l := 3) rfl g o x (α x)).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [osoStarZeroTensor_apply g o α x]
  change _ = exteriorPower.musicalEquiv 3
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 0).symm (α x))) v
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    exact Fin.elim0 a
  · congr 1
    funext a
    fin_cases a <;> rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem osoStarOneTensor_eq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 1) (x : M) :
    osoStarOneTensor g o α x =
      (metricHodgeStarAt (k := 1) (l := 2) rfl g o x (α x)).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [osoStarOneTensor_apply g o α x b hb]
  change _ = exteriorPower.musicalEquiv 2
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 1).symm (α x))) v
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, oso_sum_tuples,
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
private theorem osoStarTwoTensor_eq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M) :
    osoStarTwoTensor g o α x =
      (metricHodgeStarAt (k := 2) (l := 1) rfl g o x (α x)).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [osoStarTwoTensor_apply g o α x b hb]
  change _ = exteriorPower.musicalEquiv 1
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 2).symm (α x))) v
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, one_div]
  congr 1
  simp only [oso_sum_tuples, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp only [ob, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · congr 1
    funext a
    fin_cases a <;> rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem osoStarThreeTensor_eq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 3) (x : M) :
    osoStarThreeTensor g o α x =
      (metricHodgeStarAt (k := 3) (l := 0) rfl g o x (α x)).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  apply ContinuousMultilinearMap.ext
  intro v
  erw [osoStarThreeTensor_apply g o α x b hb]
  change _ = exteriorPower.musicalEquiv 0
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 3).symm (α x))) v
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, one_div]
  congr 1
  simp only [oso_sum_tuples, Fintype.sum_unique]
  rw [oso_sum_reverse_three]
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

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def osoStarFun {k l : ℕ} (hkl : k + l = 3)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M k) (x : M) : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
  metricHodgeStarAt hkl g o x (α x)

private def osoSmoothStar {k l : ℕ} (hkl : k + l = 3)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M k)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) l)
    (hA : ∀ x, A x = (metricHodgeStarAt hkl g o x (α x)).toContinuousMultilinearMap) :
    DifferentialForm I M l :=
  ⟨osoStarFun hkl g o α, by
    have he : osoStarFun hkl g o α =
        fun x => ContinuousMultilinearMap.alternatizationCLM (A x) := by
      funext x
      rw [osoStarFun, hA,
        ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
    rw [he]
    exact A.contMDiff.multilinear_bundle_alternatization⟩

private theorem osoSmoothStar_apply {k l : ℕ} (hkl : k + l = 3)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M k)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) l)
    (hA : ∀ x, A x = (metricHodgeStarAt hkl g o x (α x)).toContinuousMultilinearMap) (x : M) :
    osoSmoothStar hkl g o α A hA x = metricHodgeStarAt hkl g o x (α x) := rfl

private theorem oso_invol {k l : ℕ} (hkl : k + l = 3) (hlk : l + k = 3)
    (he : Even (k * l)) (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α γ : DifferentialForm I M k) (β : DifferentialForm I M l)
    (hβ : ∀ x, β x = metricHodgeStarAt hkl g o x (α x))
    (hγ : ∀ x, γ x = metricHodgeStarAt hlk g o x (β x)) : γ = α := by
  apply ContMDiffSection.ext
  intro x
  rw [hγ, hβ, metricHodgeStarAt_metricHodgeStarAt hkl hlk (by norm_num), he.neg_one_pow,
    one_smul]

private def osoStarZero (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 0) : DifferentialForm I M 3 :=
  osoSmoothStar rfl g o α (osoStarZeroTensor g o α) (osoStarZeroTensor_eq g o α)

private def osoStarOne (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 1) : DifferentialForm I M 2 :=
  osoSmoothStar rfl g o α (osoStarOneTensor g o α) (osoStarOneTensor_eq g o α)

private def osoStarTwo (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) : DifferentialForm I M 1 :=
  osoSmoothStar rfl g o α (osoStarTwoTensor g o α) (osoStarTwoTensor_eq g o α)

private def osoStarThree (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 3) : DifferentialForm I M 0 :=
  osoSmoothStar rfl g o α (osoStarThreeTensor g o α) (osoStarThreeTensor_eq g o α)

private theorem osoSmoothStar_add {k l : ℕ} (hkl : k + l = 3) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (S : DifferentialForm I M k → DifferentialForm I M l)
    (hS : ∀ α x, S α x = metricHodgeStarAt hkl g o x (α x))
    (α β : DifferentialForm I M k) : S (α + β) = S α + S β := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.coe_add, Pi.add_apply, hS, hS, hS, ContMDiffSection.coe_add,
    Pi.add_apply, metricHodgeStarAt_add]

private theorem osoSmoothStar_smul {k l : ℕ} (hkl : k + l = 3) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (S : DifferentialForm I M k → DifferentialForm I M l)
    (hS : ∀ α x, S α x = metricHodgeStarAt hkl g o x (α x))
    (c : ℝ) (α : DifferentialForm I M k) : S (c • α) = c • S α := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.smul_apply, hS, hS, DifferentialForm.smul_apply, metricHodgeStarAt_smul]

/-- The smooth metric Hodge star from functions (zero-forms) to three-forms on an oriented
Riemannian three-manifold. Its inverse is the star on three-forms (`** = 1`). -/
def metricHodgeStar3Zero (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 0 ≃ₗ[ℝ] DifferentialForm I M 3 where
  toFun := osoStarZero g o
  invFun := osoStarThree g o
  left_inv α := oso_invol rfl rfl (by decide) g o α _ _ (fun _ => rfl) (fun _ => rfl)
  right_inv α := oso_invol rfl rfl (by decide) g o α _ _ (fun _ => rfl) (fun _ => rfl)
  map_add' := osoSmoothStar_add rfl g o _ (fun _ _ => rfl)
  map_smul' := osoSmoothStar_smul rfl g o _ (fun _ _ => rfl)

/-- The smooth metric Hodge star from one-forms to two-forms on an oriented Riemannian
three-manifold. Its inverse is the star on two-forms (`** = 1`). -/
def metricHodgeStar3One (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 1 ≃ₗ[ℝ] DifferentialForm I M 2 where
  toFun := osoStarOne g o
  invFun := osoStarTwo g o
  left_inv α := oso_invol rfl rfl (by decide) g o α _ _ (fun _ => rfl) (fun _ => rfl)
  right_inv α := oso_invol rfl rfl (by decide) g o α _ _ (fun _ => rfl) (fun _ => rfl)
  map_add' := osoSmoothStar_add rfl g o _ (fun _ _ => rfl)
  map_smul' := osoSmoothStar_smul rfl g o _ (fun _ _ => rfl)

/-- The smooth metric Hodge star from two-forms to one-forms on an oriented Riemannian
three-manifold. Its inverse is the star on one-forms (`** = 1`). -/
def metricHodgeStar3Two (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 2 ≃ₗ[ℝ] DifferentialForm I M 1 :=
  (metricHodgeStar3One g o).symm

/-- The smooth metric Hodge star from three-forms to functions on an oriented Riemannian
three-manifold. Its inverse is the star on functions (`** = 1`). -/
def metricHodgeStar3Three (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 3 ≃ₗ[ℝ] DifferentialForm I M 0 :=
  (metricHodgeStar3Zero g o).symm

theorem metricHodgeStar3Zero_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 0) (x : M) :
    metricHodgeStar3Zero g o α x = metricHodgeStarAt (k := 0) (l := 3) rfl g o x (α x) := rfl

theorem metricHodgeStar3One_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) (x : M) :
    metricHodgeStar3One g o α x = metricHodgeStarAt (k := 1) (l := 2) rfl g o x (α x) := rfl

theorem metricHodgeStar3Two_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (x : M) :
    metricHodgeStar3Two g o α x = metricHodgeStarAt (k := 2) (l := 1) rfl g o x (α x) := rfl

theorem metricHodgeStar3Three_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) (x : M) :
    metricHodgeStar3Three g o α x = metricHodgeStarAt (k := 3) (l := 0) rfl g o x (α x) := rfl

/-- `** = 1` on one-forms of an oriented Riemannian three-manifold. -/
@[simp] theorem metricHodgeStar3Two_one (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) :
    metricHodgeStar3Two g o (metricHodgeStar3One g o α) = α :=
  (metricHodgeStar3One g o).symm_apply_apply α

/-- `** = 1` on two-forms of an oriented Riemannian three-manifold. -/
@[simp] theorem metricHodgeStar3One_two (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    metricHodgeStar3One g o (metricHodgeStar3Two g o α) = α :=
  (metricHodgeStar3One g o).apply_symm_apply α

/-- `** = 1` on functions of an oriented Riemannian three-manifold. -/
@[simp] theorem metricHodgeStar3Three_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 0) :
    metricHodgeStar3Three g o (metricHodgeStar3Zero g o α) = α :=
  (metricHodgeStar3Zero g o).symm_apply_apply α

/-- `** = 1` on three-forms of an oriented Riemannian three-manifold. -/
@[simp] theorem metricHodgeStar3Zero_three (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) :
    metricHodgeStar3Zero g o (metricHodgeStar3Three g o α) = α :=
  (metricHodgeStar3Zero g o).apply_symm_apply α

end Manifold

section WedgeCoordinates
open ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem oso_sum_perm_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

private theorem oso_pair_swap (β : V [⋀^Fin 2]→L[ℝ] ℝ) (x y : V) :
    β ![y, x] = -β ![x, y] := by
  have h := β.map_swap (v := ![x, y]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have he : (![x, y] ∘ Equiv.swap 0 1) = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

private theorem oso_tensorProduct_one_two
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v =
      α ![v 0] * β ![v 1, v 2] := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    fin_cases i
    rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

private theorem oso_tensorProduct_zero_three
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 3 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![] * β v := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    fin_cases i <;> rfl

private theorem oso_decompose_apply_two {n : ℕ}
    (i : Fin (n + 3)) (τ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (i, τ) 2 = Equiv.swap 0 i (τ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ i 1

/-- The coordinate formula for a one-form wedged with a two-form. -/
theorem wedge_one_two_apply (α : V [⋀^Fin 1]→L[ℝ] ℝ)
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 3 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e =
      α ![e 0] * β ![e 1, e 2] - α ![e 1] * β ![e 0, e 2] + α ![e 2] * β ![e 0, e 1] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    oso_tensorProduct_one_two]
  simp only [oso_sum_perm_succ]
  simp [Fin.sum_univ_succ, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, oso_decompose_apply_two,
    Equiv.swap_apply_def]
  have h01 := oso_pair_swap β (e 0) (e 1)
  have h02 := oso_pair_swap β (e 0) (e 2)
  have h12 := oso_pair_swap β (e 1) (e 2)
  simp only [h01, h02, h12]
  ring

/-- A zero-form (a scalar) wedged with a three-form is scalar multiplication. -/
theorem wedge_zero_three_apply (α : V [⋀^Fin 0]→L[ℝ] ℝ)
    (β : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 3 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α ![] * β e := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    oso_tensorProduct_zero_three]
  have hσ (σ : Equiv.Perm (Fin 3)) :
      Equiv.Perm.sign σ • (α ![] * β (fun i => e (σ i))) = α ![] * β e := by
    have hp : β (fun i => e (σ i)) = Equiv.Perm.sign σ • β e :=
      β.toAlternatingMap.map_perm e σ
    rw [hp, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num
  ring

end WedgeCoordinates

section WedgeStar
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Evaluation of the star of a function: `(*f)(v) = f · vol(v)`. -/
theorem metricHodgeStar3Zero_apply_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 0) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    metricHodgeStar3Zero g o α x v = metricVolumeFormAt g o x v * α x ![] := by
  have h := congrArg (fun A => A v) (osoStarZeroTensor_eq g o α x)
  change osoStarZeroTensor g o α x v = metricHodgeStar3Zero g o α x v at h
  exact h.symm.trans (osoStarZeroTensor_apply g o α x v)

/-- Orthonormal evaluation of the one-form star by contraction with metric volume. -/
theorem metricHodgeStar3One_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    metricHodgeStar3One g o α x v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x ![b i] := by
  have h := congrArg (fun A => A v) (osoStarOneTensor_eq g o α x)
  change osoStarOneTensor g o α x v = metricHodgeStar3One g o α x v at h
  exact h.symm.trans (osoStarOneTensor_apply g o α x b hb v)

theorem metricExteriorInnerAt_metricHodgeStar3Zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 0) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStar3Zero g o α x) (metricHodgeStar3Zero g o β x) =
      metricExteriorInnerAt g x (α x) (β x) :=
  metricExteriorInnerAt_metricHodgeStarAt (k := 0) (l := 3) rfl (by norm_num) g o x _ _

theorem metricExteriorInnerAt_metricHodgeStar3One (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 1) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStar3One g o α x) (metricHodgeStar3One g o β x) =
      metricExteriorInnerAt g x (α x) (β x) :=
  metricExteriorInnerAt_metricHodgeStarAt (k := 1) (l := 2) rfl (by norm_num) g o x _ _

theorem metricExteriorInnerAt_metricHodgeStar3Two (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStar3Two g o α x) (metricHodgeStar3Two g o β x) =
      metricExteriorInnerAt g x (α x) (β x) :=
  metricExteriorInnerAt_metricHodgeStarAt (k := 2) (l := 1) rfl (by norm_num) g o x _ _

theorem metricExteriorInnerAt_metricHodgeStar3Three (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 3) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStar3Three g o α x) (metricHodgeStar3Three g o β x) =
      metricExteriorInnerAt g x (α x) (β x) :=
  metricExteriorInnerAt_metricHodgeStarAt (k := 3) (l := 0) rfl (by norm_num) g o x _ _

private theorem oso_inner_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (α β : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = α ![] * β ![] := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  have h := factorial_mul_metricExteriorInnerAt g x b hb α β
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Fintype.sum_unique] at h
  rw [h]
  congr 1
  · congr 1
    funext a
    exact Fin.elim0 a
  · congr 1
    funext a
    exact Fin.elim0 a

private theorem oso_inner_one (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = ∑ i : Fin 3, α ![b i] * β ![b i] := by
  have h := factorial_mul_metricExteriorInnerAt g x b hb α β
  rw [DifferentialGeometry.Tensor0SBundle.sum_fin_one_fun] at h
  simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun _ : Fin 1 => b i) = ![b i] := by
    funext j
    fin_cases j
    rfl
  rw [he]

private theorem oso_volume_eq_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (vol : V [⋀^Fin 3]→L[ℝ] ℝ)
    (hv : vol b = 1) (v : Fin 3 → V) : vol v = b.det v := by
  have h := congrArg (fun A => A v) (vol.toAlternatingMap.eq_smul_basis_det b)
  change vol v = vol b * b.det v at h
  simpa only [hv, one_mul] using h

/-- On an oriented Riemannian three-manifold, `α ∧ *β = ⟨α, β⟩ vol` for functions. -/
theorem wedge_metricHodgeStar3Zero_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 0) (x : M) :
    wedgeProduct (α x) (metricHodgeStar3Zero g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedge_zero_three_apply, metricHodgeStar3Zero_apply_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    oso_inner_zero g o x]
  ring

/-- On an oriented Riemannian three-manifold, `α ∧ *β = ⟨α, β⟩ vol` for one-forms. -/
theorem wedge_metricHodgeStar3One_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 1) (x : M) :
    wedgeProduct (α x) (metricHodgeStar3One g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply sub_eq_zero.mp
  apply (AlternatingMap.map_basis_eq_zero_iff b _).mp
  change wedgeProduct (α x) (metricHodgeStar3One g o β x) (ContinuousLinearMap.mul ℝ ℝ) b -
    metricExteriorInnerAt g x (α x) (β x) * metricVolumeFormAt g o x b = 0
  rw [metricVolumeFormAt_apply_basis g o x b hb hp, mul_one, sub_eq_zero,
    wedge_one_two_apply, oso_inner_one g x b hb]
  simp_rw [metricHodgeStar3One_apply_orthonormal g o β x b hb,
    oso_volume_eq_det b _ (metricVolumeFormAt_apply_basis g o x b hb hp)]
  simp [Fin.sum_univ_succ, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Module.Basis.repr_self, Matrix.det_succ_row_zero, Fin.succAbove]
  ring

/-- On an oriented Riemannian three-manifold, `α ∧ *β = ⟨α, β⟩ vol` for two-forms. -/
theorem wedge_metricHodgeStar3Two_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) (x : M) :
    wedgeProduct (α x) (metricHodgeStar3Two g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  have hcomm := wedge_antisymm (α x) (metricHodgeStar3Two g o β x)
  have hfin : (Fin.finAddCongr (m := 1) (n := 2)) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  have ha : metricHodgeStar3One g o (metricHodgeStar3Two g o α) x = α x := by
    rw [metricHodgeStar3One_two]
  calc
    _ = wedgeProduct (metricHodgeStar3Two g o β x) (α x) (ContinuousLinearMap.mul ℝ ℝ) := by
      simpa only [hfin, domDomCongr_refl, show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num,
        one_smul] using hcomm
    _ = wedgeProduct (metricHodgeStar3Two g o β x)
        (metricHodgeStar3One g o (metricHodgeStar3Two g o α) x)
        (ContinuousLinearMap.mul ℝ ℝ) := by
      rw [ha]
    _ = metricExteriorInnerAt g x (metricHodgeStar3Two g o β x)
        (metricHodgeStar3Two g o α x) • metricVolumeFormAt g o x :=
      wedge_metricHodgeStar3One_apply g o (metricHodgeStar3Two g o β)
        (metricHodgeStar3Two g o α) x
    _ = _ := by
      rw [metricExteriorInnerAt_metricHodgeStar3Two, metricExteriorInnerAt_symm]

/-- On an oriented Riemannian three-manifold, `α ∧ *β = ⟨α, β⟩ vol` for three-forms. -/
theorem wedge_metricHodgeStar3Three_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 3) (x : M) :
    wedgeProduct (α x) (metricHodgeStar3Three g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  have hcomm := wedge_antisymm (α x) (metricHodgeStar3Three g o β x)
  have hfin : (Fin.finAddCongr (m := 0) (n := 3)) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  have ha : metricHodgeStar3Zero g o (metricHodgeStar3Three g o α) x = α x := by
    rw [metricHodgeStar3Zero_three]
  calc
    _ = wedgeProduct (metricHodgeStar3Three g o β x) (α x) (ContinuousLinearMap.mul ℝ ℝ) := by
      simpa only [hfin, domDomCongr_refl, show (-1 : ℝ) ^ (3 * 0) = 1 by norm_num,
        one_smul] using hcomm
    _ = wedgeProduct (metricHodgeStar3Three g o β x)
        (metricHodgeStar3Zero g o (metricHodgeStar3Three g o α) x)
        (ContinuousLinearMap.mul ℝ ℝ) := by
      rw [ha]
    _ = metricExteriorInnerAt g x (metricHodgeStar3Three g o β x)
        (metricHodgeStar3Three g o α x) • metricVolumeFormAt g o x :=
      wedge_metricHodgeStar3Zero_apply g o (metricHodgeStar3Three g o β)
        (metricHodgeStar3Three g o α) x
    _ = _ := by
      rw [metricExteriorInnerAt_metricHodgeStar3Three, metricExteriorInnerAt_symm]

end WedgeStar

section Operators
open DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The codifferential on one-forms of an oriented Riemannian three-manifold,
`δ₁ = - *₃ d₂ *₁` (the sign `(-1)^(n(p+1)+1)` with `n = 3`, `p = 1`). -/
def metricCodifferential3One (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 0 :=
  -((metricHodgeStar3Three g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 2).comp
      (metricHodgeStar3One g o).toLinearMap))

/-- The codifferential on two-forms of an oriented Riemannian three-manifold,
`δ₂ = *₂ d₁ *₂` (the sign `(-1)^(n(p+1)+1) = +1` with `n = 3`, `p = 2`). -/
def metricCodifferential3Two (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 1 :=
  (metricHodgeStar3Two g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp
      (metricHodgeStar3Two g o).toLinearMap)

/-- The codifferential on three-forms of an oriented Riemannian three-manifold,
`δ₃ = - *₁ d₀ *₃` (the sign `(-1)^(n(p+1)+1)` with `n = 3`, `p = 3`). -/
def metricCodifferential3Three (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) : DifferentialForm I M 3 →ₗ[ℝ] DifferentialForm I M 2 :=
  -((metricHodgeStar3One g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 0).comp
      (metricHodgeStar3Three g o).toLinearMap))

/-- The Hodge Laplacian `δ₁ d₀` on functions of an oriented Riemannian three-manifold. -/
def metricHodgeLaplacian3Zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) : DifferentialForm I M 0 →ₗ[ℝ] DifferentialForm I M 0 :=
  (metricCodifferential3One g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 0)

/-- The Hodge Laplacian `d₁ δ₂ + δ₃ d₂` on two-forms of an oriented Riemannian
three-manifold. -/
def metricHodgeLaplacian3Two (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  (exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp (metricCodifferential3Two g o) +
    (metricCodifferential3Three g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 2)

theorem metricCodifferential3One_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) :
    metricCodifferential3One g o α =
      -metricHodgeStar3Three g o (exteriorDerivative (metricHodgeStar3One g o α)) := rfl

theorem metricCodifferential3Two_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    metricCodifferential3Two g o α =
      metricHodgeStar3Two g o (exteriorDerivative (metricHodgeStar3Two g o α)) := rfl

theorem metricCodifferential3Three_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) :
    metricCodifferential3Three g o α =
      -metricHodgeStar3One g o (exteriorDerivative (metricHodgeStar3Three g o α)) := rfl

theorem metricHodgeLaplacian3Zero_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) :
    metricHodgeLaplacian3Zero g o f = metricCodifferential3One g o (exteriorDerivative f) := rfl

theorem metricHodgeLaplacian3Two_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (w : DifferentialForm I M 2) :
    metricHodgeLaplacian3Two g o w = exteriorDerivative (metricCodifferential3Two g o w) +
      metricCodifferential3Three g o (exteriorDerivative w) := rfl

/-- The even-form odd signature operator of Atiyah–Patodi–Singer on an oriented Riemannian
three-manifold, acting on `Ω⁰ × Ω²`. APS I (4.14) in dimension `4k - 1 = 3` (`k = 1`) sets
`Bφ = (-1)^(k+p+1) (*d - d*) φ` for `φ ∈ Ω^(2p)`: on a function `f` this is `*df` (the term
`d*f` is a four-form, hence zero), and on a two-form `w` it is `d*w - *dw`. Hence
`B (f, w) = (-*dw, *df + d*w)`. -/
def evenSignatureOperator3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (DifferentialForm I M 0 × DifferentialForm I M 2) →ₗ[ℝ]
      (DifferentialForm I M 0 × DifferentialForm I M 2) :=
  LinearMap.prod
    (-((metricHodgeStar3Three g o).toLinearMap.comp
      ((exteriorDerivativeLinearMap (IM := I) (M := M) 2).comp
        (LinearMap.snd ℝ (DifferentialForm I M 0) (DifferentialForm I M 2)))))
    ((metricHodgeStar3One g o).toLinearMap.comp
      ((exteriorDerivativeLinearMap (IM := I) (M := M) 0).comp
        (LinearMap.fst ℝ (DifferentialForm I M 0) (DifferentialForm I M 2))) +
      (exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp
        ((metricHodgeStar3Two g o).toLinearMap.comp
          (LinearMap.snd ℝ (DifferentialForm I M 0) (DifferentialForm I M 2))))

theorem evenSignatureOperator3_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) (w : DifferentialForm I M 2) :
    evenSignatureOperator3 g o (f, w) =
      (-metricHodgeStar3Three g o (exteriorDerivative w),
        metricHodgeStar3One g o (exteriorDerivative f) +
          exteriorDerivative (metricHodgeStar3Two g o w)) := rfl

omit [FiniteDimensional ℝ E] in
private theorem oso_d_neg {k : ℕ} (α : DifferentialForm I M k) :
    exteriorDerivative (-α) = -exteriorDerivative α :=
  (exteriorDerivativeLinearMap (IM := I) (M := M) k).map_neg α

/-- `B² = Δ ⊕ Δ`: the square of the even-form odd signature operator is the Hodge Laplacian
in each degree, on smooth forms of any oriented Riemannian three-manifold without boundary. -/
theorem evenSignatureOperator3_sq (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u : DifferentialForm I M 0 × DifferentialForm I M 2) :
    evenSignatureOperator3 g o (evenSignatureOperator3 g o u) =
      (metricHodgeLaplacian3Zero g o u.1, metricHodgeLaplacian3Two g o u.2) := by
  obtain ⟨f, w⟩ := u
  rw [evenSignatureOperator3_apply, evenSignatureOperator3_apply]
  refine Prod.ext ?_ ?_
  · change -metricHodgeStar3Three g o (exteriorDerivative
        (metricHodgeStar3One g o (exteriorDerivative f) +
          exteriorDerivative (metricHodgeStar3Two g o w))) =
      metricHodgeLaplacian3Zero g o f
    rw [exteriorDerivative_add, exteriorDerivative_sq, add_zero,
      metricHodgeLaplacian3Zero_apply, metricCodifferential3One_apply]
  · change metricHodgeStar3One g o (exteriorDerivative
        (-metricHodgeStar3Three g o (exteriorDerivative w))) +
      exteriorDerivative (metricHodgeStar3Two g o
        (metricHodgeStar3One g o (exteriorDerivative f) +
          exteriorDerivative (metricHodgeStar3Two g o w))) =
      metricHodgeLaplacian3Two g o w
    rw [map_add, metricHodgeStar3Two_one, exteriorDerivative_add, exteriorDerivative_sq,
      zero_add, oso_d_neg, map_neg, metricHodgeLaplacian3Two_apply,
      metricCodifferential3Two_apply, metricCodifferential3Three_apply, add_comm]

end Operators

section Adjoint
open DifferentialGeometry.DifferentialForm
open scoped DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem oso_inner_neg_right {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g α (-β) = -metricFormL2Inner g α β := by
  rw [← neg_one_smul ℝ β, metricFormL2Inner_smul_right, neg_one_mul]

private theorem oso_inner_neg_left {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (-α) β = -metricFormL2Inner g α β := by
  rw [← neg_one_smul ℝ α, metricFormL2Inner_smul_left, neg_one_mul]

theorem metricFormL2Inner_metricHodgeStar3One (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 1) :
    metricFormL2Inner g (metricHodgeStar3One g o α) (metricHodgeStar3One g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3One]

theorem metricFormL2Inner_metricHodgeStar3Two (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeStar3Two g o α) (metricHodgeStar3Two g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Two]

private theorem oso_integral_star0 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 0) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStar3Zero g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStar3Zero_apply g o α β x)

private theorem oso_integral_star1 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 1) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStar3One g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStar3One_apply g o α β x)

private theorem oso_integral_star2 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStar3Two g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStar3Two_apply g o α β x)

private theorem oso_integral_star3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 3) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStar3Three g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStar3Three_apply g o α β x)

variable [I.Boundaryless]

/-- On a closed oriented Riemannian three-manifold, `δ₁` is the formal `L²` adjoint of `d₀`. -/
theorem metricCodifferential3One_formalAdjoint (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) (α : DifferentialForm I M 1) :
    metricFormL2Inner g (exteriorDerivative f) α =
      metricFormL2Inner g f (metricCodifferential3One g o α) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (f ∧ metricHodgeStar3One g o α)
  have hd := exteriorDerivative_wedge f (metricHodgeStar3One g o α)
  have h₁ : finCongr (Nat.add_assoc 0 2 1) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 2) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  simp only [h₁, h₂, reindex_refl, pow_zero, one_smul] at hd
  have hs : (f ∧ exteriorDerivative (metricHodgeStar3One g o α)) =
      (f ∧ metricHodgeStar3Zero g o
        (metricHodgeStar3Three g o (exteriorDerivative (metricHodgeStar3One g o α)))) := by
    rw [metricHodgeStar3Zero_three]
  rw [hd, integralTopForm_add_of_compactSpace, oso_integral_star1, hs, oso_integral_star0] at h
  rw [metricCodifferential3One_apply, oso_inner_neg_right]
  linarith

/-- On a closed oriented Riemannian three-manifold, `δ₂` is the formal `L²` adjoint of `d₁`. -/
theorem metricCodifferential3Two_formalAdjoint (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) :
    metricFormL2Inner g (exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferential3Two g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (α ∧ metricHodgeStar3Two g o β)
  have hd := exteriorDerivative_wedge α (metricHodgeStar3Two g o β)
  have h₁ : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 1) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  simp only [h₁, h₂, reindex_refl, pow_one, neg_one_smul] at hd
  have hs : (α ∧ exteriorDerivative (metricHodgeStar3Two g o β)) =
      (α ∧ metricHodgeStar3One g o (metricCodifferential3Two g o β)) := by
    rw [metricCodifferential3Two_apply, metricHodgeStar3One_two]
  rw [hd, integralTopForm_add_of_compactSpace, integralTopForm_neg, oso_integral_star2, hs,
    oso_integral_star1] at h
  linarith

/-- On a closed oriented Riemannian three-manifold, `δ₃` is the formal `L²` adjoint of `d₂`. -/
theorem metricCodifferential3Three_formalAdjoint (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (β : DifferentialForm I M 3) :
    metricFormL2Inner g (exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferential3Three g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (α ∧ metricHodgeStar3Three g o β)
  have hd := exteriorDerivative_wedge α (metricHodgeStar3Three g o β)
  have h₁ : finCongr (Nat.add_assoc 2 0 1) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 0) = Equiv.refl (Fin 3) := by
    ext i
    rfl
  simp only [h₁, h₂, reindex_refl, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul] at hd
  have hs : (α ∧ exteriorDerivative (metricHodgeStar3Three g o β)) =
      (α ∧ metricHodgeStar3Two g o
        (metricHodgeStar3One g o (exteriorDerivative (metricHodgeStar3Three g o β)))) := by
    rw [metricHodgeStar3Two_one]
  rw [hd, integralTopForm_add_of_compactSpace, oso_integral_star3, hs, oso_integral_star2] at h
  rw [metricCodifferential3Three_apply, oso_inner_neg_right]
  linarith

/-- Integration by parts for the Hodge Laplacian on functions: `⟨Δf, h⟩ = ⟨df, dh⟩`. -/
theorem metricHodgeLaplacian3Zero_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f h : DifferentialForm I M 0) :
    metricFormL2Inner g (metricHodgeLaplacian3Zero g o f) h =
      metricFormL2Inner g (exteriorDerivative f) (exteriorDerivative h) := by
  rw [metricHodgeLaplacian3Zero_apply, metricFormL2Inner_symm,
    ← metricCodifferential3One_formalAdjoint, metricFormL2Inner_symm]

/-- Integration by parts for the Hodge Laplacian on two-forms:
`⟨Δw, η⟩ = ⟨δw, δη⟩ + ⟨dw, dη⟩`. -/
theorem metricHodgeLaplacian3Two_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (w η : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeLaplacian3Two g o w) η =
      metricFormL2Inner g (metricCodifferential3Two g o w) (metricCodifferential3Two g o η) +
        metricFormL2Inner g (exteriorDerivative w) (exteriorDerivative η) := by
  rw [metricHodgeLaplacian3Two_apply, metricFormL2Inner_add_left,
    metricCodifferential3Two_formalAdjoint, metricFormL2Inner_symm g
      (metricCodifferential3Three g o (exteriorDerivative w)) η,
    ← metricCodifferential3Three_formalAdjoint,
    metricFormL2Inner_symm g (exteriorDerivative η) (exteriorDerivative w)]

private theorem oso_pair_a (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (f : DifferentialForm I M 0) (η : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeStar3One g o (exteriorDerivative f)) η =
      -metricFormL2Inner g f (metricHodgeStar3Three g o (exteriorDerivative η)) := by
  have h := metricCodifferential3One_formalAdjoint g o f (metricHodgeStar3Two g o η)
  rw [metricCodifferential3One_apply, metricHodgeStar3One_two, oso_inner_neg_right] at h
  rw [← h, ← metricFormL2Inner_metricHodgeStar3One g o, metricHodgeStar3One_two]

private theorem oso_pair_b (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (w η : DifferentialForm I M 2) :
    metricFormL2Inner g (exteriorDerivative (metricHodgeStar3Two g o w)) η =
      metricFormL2Inner g w (exteriorDerivative (metricHodgeStar3Two g o η)) := by
  rw [metricCodifferential3Two_formalAdjoint g o, metricCodifferential3Two_apply,
    metricFormL2Inner_metricHodgeStar3Two]

/-- The even-form odd signature operator of a closed oriented Riemannian three-manifold is
formally self-adjoint for the `L²` pairing `⟨(f, w), (h, η)⟩ = ⟨f, h⟩ + ⟨w, η⟩` on smooth
forms. -/
theorem evenSignatureOperator3_symmetric (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    metricFormL2Inner g (evenSignatureOperator3 g o u).1 v.1 +
        metricFormL2Inner g (evenSignatureOperator3 g o u).2 v.2 =
      metricFormL2Inner g u.1 (evenSignatureOperator3 g o v).1 +
        metricFormL2Inner g u.2 (evenSignatureOperator3 g o v).2 := by
  obtain ⟨f, w⟩ := u
  obtain ⟨h, η⟩ := v
  rw [evenSignatureOperator3_apply, evenSignatureOperator3_apply]
  change metricFormL2Inner g (-metricHodgeStar3Three g o (exteriorDerivative w)) h +
      metricFormL2Inner g (metricHodgeStar3One g o (exteriorDerivative f) +
        exteriorDerivative (metricHodgeStar3Two g o w)) η =
    metricFormL2Inner g f (-metricHodgeStar3Three g o (exteriorDerivative η)) +
      metricFormL2Inner g w (metricHodgeStar3One g o (exteriorDerivative h) +
        exteriorDerivative (metricHodgeStar3Two g o η))
  rw [oso_inner_neg_left, oso_inner_neg_right, metricFormL2Inner_add_left,
    metricFormL2Inner_add_right, oso_pair_a, oso_pair_b,
    metricFormL2Inner_symm g w (metricHodgeStar3One g o (exteriorDerivative h)), oso_pair_a,
    metricFormL2Inner_symm g h]
  ring

/-- A smooth function on a closed oriented Riemannian three-manifold is harmonic exactly when
it is locally constant (`df = 0`). -/
theorem metricHodgeLaplacian3Zero_eq_zero_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) :
    metricHodgeLaplacian3Zero g o f = 0 ↔ exteriorDerivative f = 0 := by
  constructor
  · intro h
    have he := metricHodgeLaplacian3Zero_pairing g o f f
    rw [h, metricFormL2Inner_zero_left] at he
    exact (metricFormL2Inner_self_eq_zero g _).mp he.symm
  · intro hd
    rw [metricHodgeLaplacian3Zero_apply, hd, map_zero]

/-- A smooth two-form on a closed oriented Riemannian three-manifold is harmonic exactly when
it is closed and coclosed. -/
theorem metricHodgeLaplacian3Two_eq_zero_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (w : DifferentialForm I M 2) :
    metricHodgeLaplacian3Two g o w = 0 ↔
      And (exteriorDerivative w = 0) (metricCodifferential3Two g o w = 0) := by
  constructor
  · intro h
    have he := metricHodgeLaplacian3Two_pairing g o w w
    rw [h, metricFormL2Inner_zero_left] at he
    have hd := metricFormL2Inner_self_nonneg g (exteriorDerivative w)
    have hδ := metricFormL2Inner_self_nonneg g (metricCodifferential3Two g o w)
    exact ⟨(metricFormL2Inner_self_eq_zero g _).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith)⟩
  · rintro ⟨hd, hδ⟩
    rw [metricHodgeLaplacian3Two_apply, hd, hδ, map_zero, add_zero]
    exact (exteriorDerivativeLinearMap (IM := I) (M := M) 1).map_zero

/-- Kernel of the even-form odd signature operator on a closed oriented Riemannian
three-manifold: `B (f, w) = 0` iff `df = 0`, `dw = 0` and `δw = 0`. -/
theorem evenSignatureOperator3_eq_zero_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u : DifferentialForm I M 0 × DifferentialForm I M 2) :
    evenSignatureOperator3 g o u = 0 ↔
      And (exteriorDerivative u.1 = 0)
        (And (exteriorDerivative u.2 = 0) (metricCodifferential3Two g o u.2 = 0)) := by
  obtain ⟨f, w⟩ := u
  constructor
  · intro h
    have hsq := evenSignatureOperator3_sq g o (f, w)
    rw [h, map_zero] at hsq
    have h0 : metricHodgeLaplacian3Zero g o f = 0 := (congrArg Prod.fst hsq).symm
    have h2 : metricHodgeLaplacian3Two g o w = 0 := (congrArg Prod.snd hsq).symm
    exact ⟨(metricHodgeLaplacian3Zero_eq_zero_iff g o f).mp h0,
      (metricHodgeLaplacian3Two_eq_zero_iff g o w).mp h2⟩
  · rintro ⟨hf, hw, hδ⟩
    have hs : exteriorDerivative (metricHodgeStar3Two g o w) = 0 := by
      have h1 := congrArg (metricHodgeStar3One g o) hδ
      rwa [metricCodifferential3Two_apply, metricHodgeStar3One_two, map_zero] at h1
    rw [evenSignatureOperator3_apply]
    change exteriorDerivative f = 0 at hf
    change exteriorDerivative w = 0 at hw
    rw [hf, hw, hs, map_zero, map_zero, neg_zero, add_zero]
    rfl

/-- `ker B = ker Δ₀ × ker Δ₂` on a closed oriented Riemannian three-manifold. -/
theorem ker_evenSignatureOperator3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    LinearMap.ker (evenSignatureOperator3 g o) =
      (LinearMap.ker (metricHodgeLaplacian3Zero g o)).prod
        (LinearMap.ker (metricHodgeLaplacian3Two g o)) := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_ker,
    evenSignatureOperator3_eq_zero_iff, metricHodgeLaplacian3Zero_eq_zero_iff,
    metricHodgeLaplacian3Two_eq_zero_iff]

omit [T2Space M] [CompactSpace M] in
/-- On functions, `B (f, 0) = (0, *df)`: `B` sends `Ω⁰` to coexact two-forms. -/
theorem evenSignatureOperator3_apply_zeroForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) :
    evenSignatureOperator3 g o (f, 0) = (0, metricHodgeStar3One g o (exteriorDerivative f)) := by
  rw [evenSignatureOperator3_apply]
  have h0 : exteriorDerivative (0 : DifferentialForm I M 2) = 0 :=
    (exteriorDerivativeLinearMap (IM := I) (M := M) 2).map_zero
  have h1 : exteriorDerivative (0 : DifferentialForm I M 1) = 0 :=
    (exteriorDerivativeLinearMap (IM := I) (M := M) 1).map_zero
  rw [h0, map_zero, map_zero, h1, neg_zero, add_zero]

end Adjoint

section PointwiseThree
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orthonormal contraction formula for the pointwise star of a one-covector in dimension 3. -/
theorem metricHodgeStarAt_one_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    metricHodgeStarAt (k := 1) (l := 2) rfl g o x A v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * A ![b i] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  change exteriorPower.musicalEquiv 2
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 1).symm A)) v = _
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, oso_sum_tuples,
    Fintype.sum_unique]
  simp only [ob, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · congr 1
    funext a
    fin_cases a
    rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orthonormal contraction formula for the pointwise star of a two-covector in dimension 3. -/
theorem metricHodgeStarAt_two_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    metricHodgeStarAt (k := 2) (l := 1) rfl g o x A v =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, v 0] * A ![b i, b j] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  change exteriorPower.musicalEquiv 1
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 2).symm A)) v = _
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, one_div]
  congr 1
  simp only [oso_sum_tuples, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp only [ob, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · congr 1
    funext a
    fin_cases a <;> rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orthonormal contraction formula for the pointwise star of a three-covector in
dimension 3. -/
theorem metricHodgeStarAt_three_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 0 → TangentSpace I x) :
    metricHodgeStarAt (k := 3) (l := 0) rfl g o x A v =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, b k] * A ![b i, b j, b k] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  change exteriorPower.musicalEquiv 0
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) oso_innerBilin_bijective
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 3).symm A)) v = _
  erw [oso_hodgeStar_contraction ob _ _ (metricVolumeFormAt g o x)
    (oso_metricVolume_cast g o x)]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, one_div]
  congr 1
  simp only [oso_sum_tuples, Fintype.sum_unique]
  rw [oso_sum_reverse_three]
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

private theorem oso_volume3_basis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) (v : Fin 3 → TangentSpace I x) :
    metricVolumeFormAt g o x v = b.det v :=
  oso_volume_eq_det b _ (metricVolumeFormAt_apply_basis g o x b hb hp) v

/-- In a positive orthonormal frame `b`, the star of a one-covector `A` evaluated on
`(b (r+1), b (r+2))` is `A (b r)`. -/
theorem metricHodgeStarAt_one_basis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) (r : Fin 3) :
    metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b (r + 1), b (r + 2)] = A ![b r] := by
  rw [metricHodgeStarAt_one_apply_orthonormal g o x A b hb]
  simp_rw [oso_volume3_basis g o x b hb hp]
  fin_cases r <;>
    simp [Module.Basis.det_apply, Module.Basis.toMatrix_apply,
      Module.Basis.repr_self, Matrix.det_fin_three, Finsupp.single_apply]

/-- In a positive orthonormal frame `b`, the star of a two-covector `A` evaluated on
`b r` is `A (b (r+1), b (r+2))`. -/
theorem metricHodgeStarAt_two_basis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) (r : Fin 3) :
    metricHodgeStarAt (k := 2) (l := 1) rfl g o x A ![b r] = A ![b (r + 1), b (r + 2)] := by
  rw [metricHodgeStarAt_two_apply_orthonormal g o x A b hb]
  simp_rw [oso_volume3_basis g o x b hb hp]
  have h01 := oso_pair_swap A (b 0) (b 1)
  have h02 := oso_pair_swap A (b 0) (b 2)
  have h12 := oso_pair_swap A (b 1) (b 2)
  fin_cases r <;>
    simp [Fin.sum_univ_succ, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
      Module.Basis.repr_self, Matrix.det_fin_three, Finsupp.single_apply, h01, h02, h12] <;>
    ring

/-- In a positive orthonormal frame `b`, the star of a three-covector `A` is
`A (b 0, b 1, b 2)`. -/
theorem metricHodgeStarAt_three_basis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) :
    metricHodgeStarAt (k := 3) (l := 0) rfl g o x A ![] = A ![b 0, b 1, b 2] := by
  rw [metricHodgeStarAt_three_apply_orthonormal g o x A b hb]
  simp_rw [oso_volume3_basis g o x b hb hp]
  have hz (u v : TangentSpace I x) : A ![u, u, v] = 0 :=
    A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hs (u v w : TangentSpace I x) : A ![v, u, w] = -A ![u, v, w] := by
    have h := A.toAlternatingMap.map_swap ![u, v, w] (show (0 : Fin 3) ≠ 1 by decide)
    have hv : ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v, u, w] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h
  have hs' (u v w : TangentSpace I x) : A ![u, w, v] = -A ![u, v, w] := by
    have h := A.toAlternatingMap.map_swap ![u, v, w] (show (1 : Fin 3) ≠ 2 by decide)
    have hv : ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 = ![u, w, v] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h
  have h1 : A ![b 1, b 2, b 0] = A ![b 0, b 1, b 2] := by rw [hs', hs, neg_neg]
  have h2 : A ![b 2, b 0, b 1] = A ![b 0, b 1, b 2] := by rw [hs, hs', neg_neg]
  have h3 : A ![b 1, b 0, b 2] = -A ![b 0, b 1, b 2] := hs _ _ _
  have h4 : A ![b 0, b 2, b 1] = -A ![b 0, b 1, b 2] := hs' _ _ _
  have h5 : A ![b 2, b 1, b 0] = -A ![b 0, b 1, b 2] := by rw [hs, h1]
  simp [Fin.sum_univ_succ, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Module.Basis.repr_self, Matrix.det_fin_three, Finsupp.single_apply, hz,
    h1, h2, h3, h4, h5]
  ring

end PointwiseThree

section Parallel
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem oso_totalNabla_trace {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s (LeviCivita g) (metricTraceFirstTwoField g A) x (Fin.cons X v) =
      ∑ i, totalNabla0SFun (s + 2) (LeviCivita g) A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [nabla_metricTraceFirstTwo0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) A b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric]
  rfl

omit [T2Space M] [I.Boundaryless] in
private theorem oso_star1_toMultilinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStar3One g o α) =
        osoStarOneTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  exact (osoStarOneTensor_eq g o α x).symm

omit [T2Space M] [I.Boundaryless] in
private theorem oso_star2_toMultilinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Two g o α) =
        osoStarTwoTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  exact (osoStarTwoTensor_eq g o α x).symm

omit [T2Space M] [I.Boundaryless] in
private theorem oso_star3_toMultilinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Three g o α) =
        osoStarThreeTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  exact (osoStarThreeTensor_eq g o α x).symm

private theorem oso_star1_totalNabla (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 2 → TangentSpace I x) :
    totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStar3One g o α)) x (Fin.cons X v) =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) *
        totalNabla0SFun 1 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [oso_star1_toMultilinear, osoStarOneTensor, oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, v 0, v 1, b i] =>
      funext k
      fin_cases k <;> rfl
  change totalNabla0SFun 4 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, v 0, v 1, b i]) = _
  erw [totalNabla0SFun_product_apply (s := 3) (q := 1)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![b i, v 0, v 1, b i] ∘ Fin.castAdd 1 = ![b i, v 0, v 1] := by
    funext k
    fin_cases k <;> rfl
  have htail : ![b i, v 0, v 1, b i] ∘ Fin.natAdd 3 = ![b i] := by
    funext k
    fin_cases k
    rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![b i, v 0, v 1] * _ = _
  rw [metricVolumeForm_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

private theorem oso_star2_totalNabla (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 1 → TangentSpace I x) :
    totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Two g o α)) x (Fin.cons X v) =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, v 0] *
        totalNabla0SFun 2 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i, b j]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [oso_star2_toMultilinear, osoStarTwoTensor, totalNabla0SFun_smul, Tensor0SSpace.smul_apply]
  change (1 / 2 : ℝ) * _ = _
  congr 1
  rw [oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, b j, v 0, b i, b j] =>
      funext k
      fin_cases k <;> rfl
  change totalNabla0SFun 5 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, b j, v 0, b i, b j]) = _
  erw [totalNabla0SFun_product_apply (s := 3) (q := 2)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![b i, b j, v 0, b i, b j] ∘ Fin.castAdd 2 = ![b i, b j, v 0] := by
    funext k
    fin_cases k <;> rfl
  have htail : ![b i, b j, v 0, b i, b j] ∘ Fin.natAdd 3 = ![b i, b j] := by
    funext k
    fin_cases k <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![b i, b j, v 0] * _ = _
  rw [metricVolumeForm_apply]

private theorem oso_star3_totalNabla (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 0 → TangentSpace I x) :
    totalNabla0SFun 0 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Three g o α)) x (Fin.cons X v) =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, b k] *
        totalNabla0SFun 3 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i, b j, b k]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [oso_star3_toMultilinear, osoStarThreeTensor, totalNabla0SFun_smul, Tensor0SSpace.smul_apply]
  change (1 / 6 : ℝ) * _ = _
  congr 1
  rw [oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [oso_totalNabla_trace g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [osoStarInput, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, b j, b k, b i, b j, b k] =>
      funext a
      fin_cases a <;> rfl
  change totalNabla0SFun 6 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, b j, b k, b i, b j, b k]) = _
  erw [totalNabla0SFun_product_apply (s := 3) (q := 3)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![b i, b j, b k, b i, b j, b k] ∘ Fin.castAdd 3 = ![b i, b j, b k] := by
    funext a
    fin_cases a <;> rfl
  have htail : ![b i, b j, b k, b i, b j, b k] ∘ Fin.natAdd 3 = ![b i, b j, b k] := by
    funext a
    fin_cases a <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![b i, b j, b k] * _ = _
  rw [metricVolumeForm_apply]

/-- The Hodge star from one-forms to two-forms of an oriented Riemannian three-manifold is
parallel for the Levi-Civita connection: `∇_X (*α) = *(∇_X α)`. -/
theorem metricHodgeStar3One_covariantDerivative (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) (x : M)
    (X : TangentSpace I x) :
    (LeviCivita g).alternating 2 (fun y => metricHodgeStar3One g o α y) x X =
      metricHodgeStarAt (k := 1) (l := 2) rfl g o x
        ((LeviCivita g).alternating 1 (fun y => α y) x X) := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricHodgeStarAt_one_apply_orthonormal g o x _ b hb]
  have hd := oso_star1_totalNabla g o α x b hb X v
  rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  simp_rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  exact hd

/-- The Hodge star from two-forms to one-forms of an oriented Riemannian three-manifold is
parallel for the Levi-Civita connection. -/
theorem metricHodgeStar3Two_covariantDerivative (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (x : M)
    (X : TangentSpace I x) :
    (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o α y) x X =
      metricHodgeStarAt (k := 2) (l := 1) rfl g o x
        ((LeviCivita g).alternating 2 (fun y => α y) x X) := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricHodgeStarAt_two_apply_orthonormal g o x _ b hb]
  have hd := oso_star2_totalNabla g o α x b hb X v
  rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  simp_rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  exact hd

/-- The Hodge star from three-forms to functions of an oriented Riemannian three-manifold is
parallel for the Levi-Civita connection. -/
theorem metricHodgeStar3Three_covariantDerivative (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) (x : M)
    (X : TangentSpace I x) :
    (LeviCivita g).alternating 0 (fun y => metricHodgeStar3Three g o α y) x X =
      metricHodgeStarAt (k := 3) (l := 0) rfl g o x
        ((LeviCivita g).alternating 3 (fun y => α y) x X) := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricHodgeStarAt_three_apply_orthonormal g o x _ b hb]
  have hd := oso_star3_totalNabla g o α x b hb X v
  rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  simp_rw [totalNabla0SFun_toMultilinearSection_apply] at hd
  exact hd

end Parallel

section CodifferentialTrace
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- The exterior derivative of a function is its Levi-Civita covariant derivative. -/
theorem exteriorDerivative_zero_eq_leviCivita (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) (x : M) (u : TangentSpace I x) :
    DifferentialForm.exteriorDerivative f x ![u] =
      (LeviCivita g).alternating 0 (fun y => f y) x u ![] := by
  have h1 := CovariantDerivative.alternating_apply_of_mdifferentiableAt (LeviCivita g) 0
    (a := fun y => f y) (Y := fun i => Fin.elim0 i) f.mdifferentiableAt
    (fun i => Fin.elim0 i) u
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h1
  have h2 := DifferentialForm.exteriorDerivative_ofFunction_apply
    (DifferentialForm.toFunction f) (DifferentialForm.contMDiff_toFunction f) x u
  rw [DifferentialForm.ofFunction_toFunction] at h2
  have e1 : (![u] : Fin 1 → TangentSpace I x) = fun _ => u := by
    funext i
    fin_cases i
    rfl
  calc DifferentialForm.exteriorDerivative f x ![u]
      = (DifferentialForm.exteriorDerivative f x).toFun (fun _ => u) := by rw [e1]; rfl
    _ = _ := h2
    _ = mvfderiv (I := I)
        (fun y => f y (fun i => (Fin.elim0 i : ∀ z : M, TangentSpace I z) y)) x u := by
      have hfun : DifferentialForm.toFunction f =
          fun y => f y (fun i => (Fin.elim0 i : ∀ z : M, TangentSpace I z) y) := by
        funext y
        change (f y).toFun (0 : Fin 0 → TangentSpace I y) = _
        congr 1
        funext i
        exact Fin.elim0 i
      rw [hfun]
    _ = _ := h1.symm
    _ = _ := congrArg _ (funext fun i => Fin.elim0 i)

omit [I.Boundaryless] in
private theorem oso_trace_one (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![] =
      ∑ i, (LeviCivita g).alternating 1 (fun y => α y) x (b i) ![b i] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i]

omit [I.Boundaryless] in
private theorem oso_trace_two (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![v] =
      ∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, v] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i, v]

omit [I.Boundaryless] in
private theorem oso_trace_three (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 3)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (u v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 3 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![u, v] =
      ∑ i, (LeviCivita g).alternating 3 (fun y => α y) x (b i) ![b i, u, v] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i, u, v]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem oso_three_swap01 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : A ![b, a, c] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem oso_three_swap12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : A ![a, c, b] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (1 : Fin 3) ≠ 2 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h

/-- On an oriented Riemannian three-manifold, `δ₁ θ = -tr ∇θ` (minus the divergence). -/
theorem metricCodifferential3One_eq_neg_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (θ : DifferentialForm I M 1) (x : M) :
    metricCodifferential3One g o θ x ![] =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 1 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) θ) x) ![] := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [oso_trace_one g θ x b hON]
  have s0 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 1, b 2] = A ![b 0] := by
    simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 0
  have s1 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 0, b 2] = -A ![b 1] := by
    rw [oso_pair_swap, neg_inj]
    simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 1
  have s2 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 0, b 1] = A ![b 2] := by
    simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 2
  rw [metricCodifferential3One_apply]
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    neg_one_mul]
  rw [metricHodgeStar3Three_apply, metricHodgeStarAt_three_basis g o x _ b hON hpos,
    DifferentialForm.exteriorDerivative_two_eq_leviCivita g]
  rw [metricHodgeStar3One_covariantDerivative, metricHodgeStar3One_covariantDerivative,
    metricHodgeStar3One_covariantDerivative, s0, s1, s2, Fin.sum_univ_three]
  ring

/-- On an oriented Riemannian three-manifold, `δ₂ α = -tr ∇α` on two-forms. -/
theorem metricCodifferential3Two_eq_neg_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (x : M) (v : TangentSpace I x) :
    metricCodifferential3Two g o α x ![v] =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x) ![v] := by
  let T := metricTraceFirstTwo0STensor g (totalNabla0SFun 2 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x)
  have he : (metricCodifferential3Two g o α x).toContinuousMultilinearMap = -T := by
    obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
    have t0 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 2) (l := 1) rfl g o x B ![b 0] = B ![b 1, b 2] := by
      simpa using metricHodgeStarAt_two_basis g o x B b hON hpos 0
    have t1 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 2) (l := 1) rfl g o x B ![b 1] = B ![b 2, b 0] := by
      simpa using metricHodgeStarAt_two_basis g o x B b hON hpos 1
    have t2 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 2) (l := 1) rfl g o x B ![b 2] = B ![b 0, b 1] := by
      simpa using metricHodgeStarAt_two_basis g o x B b hON hpos 2
    have hz (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (u : TangentSpace I x) :
        B ![u, u] = 0 := B.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have hs (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (u w : TangentSpace I x) :
        B ![w, u] = -B ![u, w] := oso_pair_swap B u w
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro slots
    have hv : (fun i => b (slots i)) = ![b (slots 0)] := by
      funext i
      fin_cases i
      rfl
    change metricCodifferential3Two g o α x (fun i => b (slots i)) =
      -(T (fun i => b (slots i)))
    rw [hv]
    dsimp only [T]
    rw [metricTraceFirstTwo0STensor_apply, oso_trace_two g α x b hON, Fin.sum_univ_three,
      metricCodifferential3Two_apply, metricHodgeStar3Two_apply]
    generalize slots 0 = r
    have s10 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : B ![b 1, b 0] = -B ![b 0, b 1] :=
      hs B (b 0) (b 1)
    have s21 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : B ![b 2, b 1] = -B ![b 1, b 2] :=
      hs B (b 1) (b 2)
    have s20 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : B ![b 2, b 0] = -B ![b 0, b 2] :=
      hs B (b 0) (b 2)
    fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, t0, t1, t2,
        DifferentialForm.exteriorDerivative_one_eq_leviCivita g,
        metricHodgeStar3Two_covariantDerivative, hz, s10, s21, s20] <;> ring
  have h := congrArg (fun f => f ![v]) he
  change metricCodifferential3Two g o α x ![v] = -(T ![v]) at h
  dsimp only [T] at h
  rw [metricTraceFirstTwo0STensor_apply] at h
  exact h

/-- On an oriented Riemannian three-manifold, `δ₃ c = -tr ∇c` on three-forms. -/
theorem metricCodifferential3Three_eq_neg_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (c : DifferentialForm I M 3) (x : M)
    (u v : TangentSpace I x) :
    metricCodifferential3Three g o c x ![u, v] =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 3 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) c) x) ![u, v] := by
  let T := metricTraceFirstTwo0STensor g (totalNabla0SFun 3 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) c) x)
  have he : (metricCodifferential3Three g o c x).toContinuousMultilinearMap = -T := by
    obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
    have s12 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 1, b 2] = A ![b 0] := by
      simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 0
    have s20 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 2, b 0] = A ![b 1] := by
      simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 1
    have s01 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 0, b 1] = A ![b 2] := by
      simpa using metricHodgeStarAt_one_basis g o x A b hON hpos 2
    have s21 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 2, b 1] = -A ![b 0] := by
      rw [oso_pair_swap, s12]
    have s02 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 0, b 2] = -A ![b 1] := by
      rw [oso_pair_swap, s20]
    have s10 (A : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 1) (l := 2) rfl g o x A ![b 1, b 0] = -A ![b 2] := by
      rw [oso_pair_swap, s01]
    have hz2 (B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (w : TangentSpace I x) :
        B ![w, w] = 0 := B.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have st (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
        metricHodgeStarAt (k := 3) (l := 0) rfl g o x A ![] = A ![b 0, b 1, b 2] :=
      metricHodgeStarAt_three_basis g o x A b hON hpos
    have za (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) (p q : TangentSpace I x) :
        C ![p, p, q] = 0 := C.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have zb (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) (p q : TangentSpace I x) :
        C ![p, q, p] = 0 := C.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    have zc (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) (p q : TangentSpace I x) :
        C ![q, p, p] = 0 := C.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have p1 (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : C ![b 1, b 2, b 0] = C ![b 0, b 1, b 2] := by
      rw [oso_three_swap12, oso_three_swap01, neg_neg]
    have p2 (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : C ![b 2, b 0, b 1] = C ![b 0, b 1, b 2] := by
      rw [oso_three_swap01, oso_three_swap12, neg_neg]
    have p3 (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : C ![b 1, b 0, b 2] = -C ![b 0, b 1, b 2] :=
      oso_three_swap01 C _ _ _
    have p4 (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : C ![b 0, b 2, b 1] = -C ![b 0, b 1, b 2] :=
      oso_three_swap12 C _ _ _
    have p5 (C : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : C ![b 2, b 1, b 0] = -C ![b 0, b 1, b 2] := by
      rw [oso_three_swap01, p1]
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro slots
    have hv : (fun i => b (slots i)) = ![b (slots 0), b (slots 1)] := by
      funext i
      fin_cases i <;> rfl
    change metricCodifferential3Three g o c x (fun i => b (slots i)) =
      -(T (fun i => b (slots i)))
    rw [hv]
    dsimp only [T]
    rw [metricTraceFirstTwo0STensor_apply, oso_trace_three g c x b hON, Fin.sum_univ_three,
      metricCodifferential3Three_apply]
    simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      neg_one_mul]
    rw [metricHodgeStar3One_apply]
    generalize slots 0 = s
    generalize slots 1 = t
    fin_cases s <;> fin_cases t <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, s12, s20, s01, s21,
        s02, s10, hz2, exteriorDerivative_zero_eq_leviCivita g,
        metricHodgeStar3Three_covariantDerivative, st, za, zb, zc, p1, p2, p3, p4, p5] <;> ring
  have h := congrArg (fun f => f ![u, v]) he
  change metricCodifferential3Three g o c x ![u, v] = -(T ![u, v]) at h
  dsimp only [T] at h
  rw [metricTraceFirstTwo0STensor_apply] at h
  exact h

/-- In any orthonormal basis, `δ₂ α (v) = -∑ᵢ (∇_{bᵢ} α)(bᵢ, v)` in dimension three. -/
theorem metricCodifferential3Two_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    metricCodifferential3Two g o α x ![v] =
      -∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, v] := by
  rw [metricCodifferential3Two_eq_neg_trace, oso_trace_two g α x b hON]

/-- In any orthonormal basis, `δ₃ c (u, v) = -∑ᵢ (∇_{bᵢ} c)(bᵢ, u, v)` in dimension three. -/
theorem metricCodifferential3Three_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (c : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricCodifferential3Three g o c x ![u, v] =
      -∑ i, (LeviCivita g).alternating 3 (fun y => c y) x (b i) ![b i, u, v] := by
  rw [metricCodifferential3Three_eq_neg_trace, oso_trace_three g c x b hON]

/-- In any orthonormal basis, `δ₁ θ = -∑ᵢ (∇_{bᵢ} θ)(bᵢ)` in dimension three. -/
theorem metricCodifferential3One_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (θ : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricCodifferential3One g o θ x ![] =
      -∑ i, (LeviCivita g).alternating 1 (fun y => θ y) x (b i) ![b i] := by
  rw [metricCodifferential3One_eq_neg_trace, oso_trace_one g θ x b hON]

end CodifferentialTrace

end IndexTheory
