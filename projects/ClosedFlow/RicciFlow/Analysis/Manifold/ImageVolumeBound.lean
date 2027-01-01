/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Image volume bound for smooth maps of a closed manifold into `ℝ × ℝᵏ`

For smooth `u₀, u₁, …, u_k` on a compact Riemannian manifold of dimension `k + 1`,
the Lebesgue measure of the image of a measurable set `S` under `(u₀, u)` is at most
`∫_S |∇u₀| ∏ⱼ |∇uⱼ| dvol_g`.

The proof is the area inequality in charts (`addHaar_image_le_lintegral_abs_det_fderiv`),
the Gram identity for the chart Jacobian, and Hadamard's inequality.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Module
open scoped Manifold ContDiff ENNReal Topology InnerProductSpace

namespace RicciFlow.Analysis.Manifold

/-- **Gram–Hadamard inequality.** For a positive definite symmetric bilinear form `B`
on an `m`-dimensional real space and families `v, w` of `m` vectors,
`det [B(vᵢ, w_c)]² ≤ det [B(w_c, w_d)] · ∏ᵢ B(vᵢ, vᵢ)`. -/
theorem det_bilin_sq_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (hm : finrank ℝ V = m) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (v w : Fin m → V) :
    (Matrix.of fun i c => B (v i) (w c)).det ^ 2 ≤
      (Matrix.of fun c d => B (w c) (w d)).det * ∏ i, B (v i) (v i) := by
  classical
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simp [hsymm]
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · exact (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hne
        exact (hpos x hne).ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y : V, ⟪x, y⟫_ℝ = B x y := fun _ _ => rfl
  have hfr : finrank ℝ V = Fintype.card (Fin m) := by simpa using hm
  let e : OrthonormalBasis (Fin m) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hm)
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i a => ⟪e a, v i⟫_ℝ
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun c a => ⟪e a, w c⟫_ℝ
  have hprod : ∀ x y : V, B x y = ∑ a, ⟪e a, x⟫_ℝ * ⟪e a, y⟫_ℝ := by
    intro x y
    rw [← hinner, ← e.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm x (e a)]
  have hA : (Matrix.of fun i c => B (v i) (w c)) = P * Q.transpose := by
    ext i c
    simp [P, Q, Matrix.mul_apply, hprod]
  have hG : (Matrix.of fun c d => B (w c) (w d)) = Q * Q.transpose := by
    ext c d
    simp [Q, Matrix.mul_apply, hprod]
  have hPdet : P.det = e.toBasis.det v := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext a i
    simp [P, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have : Fact (finrank ℝ V = m) := ⟨hm⟩
  have hHad : |P.det| ≤ ∏ i, ‖v i‖ := by
    rw [hPdet, ← (e.toBasis.orientation).volumeForm_robust' e v]
    exact (e.toBasis.orientation).abs_volumeForm_apply_le v
  have hnorm : ∀ i, ‖v i‖ ^ 2 = B (v i) (v i) := fun i => by
    rw [← hinner, real_inner_self_eq_norm_sq]
  rw [hA, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hsq : P.det ^ 2 ≤ (∏ i, ‖v i‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hHad 2
  calc (P.det * Q.det) ^ 2 = Q.det * Q.det * P.det ^ 2 := by ring
    _ ≤ Q.det * Q.det * (∏ i, ‖v i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_self_nonneg _)
    _ = Q.det * Q.det * ∏ i, B (v i) (v i) := by
        rw [← Finset.prod_pow]
        simp_rw [hnorm]

open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem chartModelBasis_repr_apply (z : E) (i : Fin (finrank ℝ E)) :
    (chartModelBasis E).repr z i = toEuclidean z i := by
  rw [chartModelBasis]
  simp

theorem chartBasisVecFiber_eq_mfderiv_extChartAt_symm (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (c : Fin (finrank ℝ E)) :
    chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ c ((extChartAt 𝓘(ℝ, E) x₀).symm y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (chartModelBasis E c) := by
  have hx : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt hx,
    (extChartAt 𝓘(ℝ, E) x₀).right_inv hy]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] in
theorem fderiv_comp_extChartAt_symm_apply (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {v : M → ℝ}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v) (w : E) :
    fderiv ℝ (v ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y w =
      mvfderiv 𝓘(ℝ, E) v ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y w) := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) v ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
    hv.mdifferentiable (by simp) _
  rw [← mvfderiv_comp_apply y hvd hsymm w, mvfderiv_eq_fderiv]
  rfl

/-- The chart expression `y ↦ Σᵢ vᵢ(ψ y) bᵢ` of a family of `dim E` functions,
`ψ = (extChartAt x₀)⁻¹`, in the coordinates of `chartModelBasis`. -/
def chartFamilyMap (x₀ : M) (vf : Fin (finrank ℝ E) → M → ℝ) (y : E) : E :=
  (toEuclidean (E := E)).symm (WithLp.toLp 2 fun i => vf i ((extChartAt 𝓘(ℝ, E) x₀).symm y))

theorem hasFDerivAt_chartFamilyMap (x₀ : M) {vf : Fin (finrank ℝ E) → M → ℝ}
    (hvf : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (vf i)) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    HasFDerivAt (chartFamilyMap x₀ vf)
      (((toEuclidean (E := E)).symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) ∘L
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ E) => ℝ)).symm :
          (Fin (finrank ℝ E) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) ∘L
        ContinuousLinearMap.pi fun i =>
          fderiv ℝ (vf i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y) y := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt (by simp)
  have hd : ∀ i, DifferentiableAt ℝ (vf i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y := fun i =>
    mdifferentiableAt_iff_differentiableAt.mp
      (((hvf i).mdifferentiable (by simp) _).comp y hsymm)
  have hpi : HasFDerivAt (fun y i => (vf i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (vf i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y) y :=
    hasFDerivAt_pi.2 fun i => by simpa using (hd i).hasFDerivAt
  exact ((toEuclidean (E := E)).symm.toContinuousLinearMap.hasFDerivAt.comp y
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ E) => ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp y hpi))

/-- **Pointwise Jacobian bound.** In a chart, the Jacobian of the chart expression of
`(v₁, …, v_n)` is at most `√det g_{ab} · ∏ᵢ |∇vᵢ|_g`. -/
theorem abs_det_fderiv_chartFamilyMap_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M)
    {vf : Fin (finrank ℝ E) → M → ℝ} (hvf : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (vf i)) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    |(fderiv ℝ (chartFamilyMap x₀ vf) y).det| ≤
      chartDensity g x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
        ∏ i, Real.sqrt (g.inner ((extChartAt 𝓘(ℝ, E) x₀).symm y)
          (gradientFun g (vf i) ((extChartAt 𝓘(ℝ, E) x₀).symm y))
          (gradientFun g (vf i) ((extChartAt 𝓘(ℝ, E) x₀).symm y))) := by
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm y with hx_def
  rw [(hasFDerivAt_chartFamilyMap x₀ hvf hy).fderiv]
  set D := (((toEuclidean (E := E)).symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) ∘L
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ E) => ℝ)).symm :
          (Fin (finrank ℝ E) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) ∘L
        ContinuousLinearMap.pi fun i =>
          fderiv ℝ (vf i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y) with hD
  have hentry : LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E) (D : E →ₗ[ℝ] E) =
      Matrix.of fun i c => g.inner x (gradientFun g (vf i) x)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ c x) := by
    ext i c
    rw [LinearMap.toMatrix_apply, chartModelBasis_repr_apply]
    simp only [hD, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      Matrix.of_apply]
    rw [inner_gradientFun, chartBasisVecFiber_eq_mfderiv_extChartAt_symm x₀ hy,
      ← fderiv_comp_extChartAt_symm_apply x₀ hy (hvf i)]
    simp
  have hdet : D.det = (Matrix.of fun i c => g.inner x (gradientFun g (vf i) x)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ c x)).det := by
    rw [← hentry, LinearMap.det_toMatrix]
  have hB := @det_bilin_sq_le (TangentSpace 𝓘(ℝ, E) x) _ _
    (inferInstanceAs (FiniteDimensional ℝ E)) (finrank ℝ E) rfl
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner x)) (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv) (fun i => gradientFun g (vf i) x)
    (fun c => chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ c x)
  have hbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have hGpos := chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) g x₀ hbase
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ g.inner x (gradientFun g (vf i) x) (gradientFun g (vf i) x) :=
    fun i _ => metric_inner_self_nonneg g x _
  rw [hdet, chartDensity, ← Real.sqrt_prod _ hnn, ← Real.sqrt_mul hGpos.le]
  exact Real.abs_le_sqrt hB

end Chart

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Coordinates `ℝ × ℝᵏ ≃ E` (`dim E = k + 1`) sending the components to the coefficients
in `chartModelBasis E`. -/
def prodModelEquiv {k : ℕ} (hk : finrank ℝ E = k + 1) :
    @MeasurableEquiv (ℝ × (Fin k → ℝ)) E _ (borel E) :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (finrank ℝ E) => ℝ) (finCongr hk.symm)).trans
      ((MeasurableEquiv.toLp 2 (Fin (finrank ℝ E) → ℝ)).trans
        (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.symm))

theorem toEuclidean_prodModelEquiv {k : ℕ} (hk : finrank ℝ E = k + 1)
    (p : ℝ × (Fin k → ℝ)) (i : Fin (finrank ℝ E)) :
    toEuclidean (prodModelEquiv hk p) i =
      (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ) (finCongr hk i) := by
  obtain ⟨j, rfl⟩ := (finCongr hk.symm).surjective i
  have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (finCongr hk.symm)
    ((Fin.consEquiv fun _ => ℝ) p) j
  simpa [prodModelEquiv, MeasurableEquiv.coe_piCongrLeft] using h

theorem measurePreserving_prodModelEquiv {k : ℕ} (hk : finrank ℝ E = k + 1) :
    @MeasurePreserving (ℝ × (Fin k → ℝ)) E _ (borel E) (prodModelEquiv hk) volume
      (modelHaar (E := E)) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (finrank ℝ E) => ℝ)
    (finCongr hk.symm)
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (finrank ℝ E))).symm
  have h4 : MeasurePreserving (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv
      (modelHaar (E := E)) volume :=
    ⟨(toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurable,
      map_toEuclidean_modelHaar_eq_volume⟩
  exact h4.symm.comp (h3.comp (h2.comp h1))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem measurableSet_extChartAt_image (x₀ : M) :
    letI : MeasurableSpace M := borel M
    letI : MeasurableSpace E := borel E
    ∀ A : Set M, MeasurableSet A → A ⊆ (extChartAt 𝓘(ℝ, E) x₀).source →
      MeasurableSet (extChartAt 𝓘(ℝ, E) x₀ '' A) := by
  intro A hA hAs
  let _ : MeasurableSpace M := borel M
  let _ : MeasurableSpace E := borel E
  have : BorelSpace M := ⟨rfl⟩
  have : BorelSpace E := ⟨rfl⟩
  classical
  have hT : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hpw : Measurable ((extChartAt 𝓘(ℝ, E) x₀).target.piecewise
      (extChartAt 𝓘(ℝ, E) x₀).symm fun _ => x₀) :=
    ContinuousOn.measurable_piecewise (continuousOn_extChartAt_symm x₀) continuousOn_const
      hT.measurableSet
  rw [(extChartAt 𝓘(ℝ, E) x₀).image_eq_target_inter_inv_preimage hAs]
  convert hT.measurableSet.inter (hpw hA) using 1
  ext y
  constructor <;> rintro ⟨hy, h⟩ <;> refine ⟨hy, ?_⟩
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hy]
    exact h
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hy] at h
    exact h

/-- **Chart transfer.** A chart-side integrand dominated by `chartDensity · F` integrates over
the chart image of `A` to at most `∫_A F dvol_g`. -/
theorem lintegral_extChartAt_image_le [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt E x₀).source) {h : E → ℝ}
    (hh : ContinuousOn h (extChartAt 𝓘(ℝ, E) x₀).target) :
    letI : MeasurableSpace M := borel M
    letI : MeasurableSpace E := borel E
    ∀ A : Set M, MeasurableSet A → A ⊆ K → ∀ F : M → ℝ≥0∞,
      (∀ x ∈ A, ENNReal.ofReal (h (extChartAt 𝓘(ℝ, E) x₀ x)) ≤
        ENNReal.ofReal (chartDensity g x₀ x) * F x) →
      ∫⁻ y in extChartAt 𝓘(ℝ, E) x₀ '' A, ENNReal.ofReal (h y) ∂(modelHaar (E := E)) ≤
        ∫⁻ x in A, F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  intro A hA hAK F hF
  let _ : MeasurableSpace M := borel M
  let _ : MeasurableSpace E := borel E
  have : BorelSpace M := ⟨rfl⟩
  have : BorelSpace E := ⟨rfl⟩
  classical
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hsrc : φ.source = (chartAt E x₀).source := extChartAt_source _ _
  have hAs : A ⊆ φ.source := hsrc ▸ hAK.trans hKs
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hbase : φ.source ⊆ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source, hsrc]
  have hρpos : ∀ x ∈ φ.source, 0 < chartDensity g x₀ x := fun x hx =>
    chartDensity_pos g x₀ (hbase hx)
  let G₀ : M → ℝ≥0∞ := φ.source.piecewise
    (fun x => ENNReal.ofReal (h (φ x) / chartDensity g x₀ x)) 0
  have hG₀def : ∀ x ∈ φ.source, G₀ x = ENNReal.ofReal (h (φ x) / chartDensity g x₀ x) :=
    fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hG₀ : Measurable G₀ := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
      (isOpen_extChartAt_source x₀).measurableSet
    refine ENNReal.continuous_ofReal.comp_continuousOn
      ((hh.comp (continuousOn_extChartAt x₀) fun x hx => φ.map_source hx).div
        ((chartDensity_continuousOn g x₀).mono hbase) fun x hx => (hρpos x hx).ne')
  have hφA := measurableSet_extChartAt_image x₀ A hA hAs
  have hφAT : φ '' A ⊆ φ.target := image_subset_iff.2 fun x hx => φ.map_source (hAs hx)
  calc ∫⁻ y in φ '' A, ENNReal.ofReal (h y) ∂(modelHaar (E := E))
      = ∫⁻ y in φ.target, (φ '' A).indicator (fun y => ENNReal.ofReal (h y)) y
          ∂(modelHaar (E := E)) := by
        rw [lintegral_indicator hφA, Measure.restrict_restrict hφA, inter_eq_left.2 hφAT]
    _ = ∫⁻ y in φ.target, ENNReal.ofReal (chartDensity g x₀ (φ.symm y)) *
          A.indicator G₀ (φ.symm y) ∂(modelHaar (E := E)) := by
        refine setLIntegral_congr_fun hT.measurableSet fun y hy => ?_
        have hys : φ.symm y ∈ φ.source := φ.map_target hy
        by_cases hyA : φ.symm y ∈ A
        · have hyimg : y ∈ φ '' A := ⟨φ.symm y, hyA, φ.right_inv hy⟩
          rw [indicator_of_mem hyimg, indicator_of_mem hyA, hG₀def _ hys,
            φ.right_inv hy, ← ENNReal.ofReal_mul (hρpos _ hys).le,
            mul_div_cancel₀ _ (hρpos _ hys).ne']
        · have hyimg : y ∉ φ '' A := by
            rintro ⟨a, ha, rfl⟩
            exact hyA (by rwa [φ.left_inv (hAs ha)])
          rw [indicator_of_notMem hyimg, indicator_of_notMem hyA, mul_zero]
    _ = ∫⁻ x, A.indicator G₀ x ∂chartLocalMeasure g x₀ :=
        (chartLocalMeasure_lintegral g x₀ (hG₀.indicator hA)).symm
    _ = ∫⁻ x in A, G₀ x ∂chartLocalMeasure g x₀ := lintegral_indicator hA _
    _ = ∫⁻ x in A, G₀ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
        rw [← Measure.restrict_restrict_of_subset hAK,
          ← Measure.restrict_restrict_of_subset (μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g) hAK,
          riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g x₀ hK hKs]
    _ ≤ ∫⁻ x in A, F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
        refine lintegral_mono_ae ((ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx => ?_))
        have hxs := hAs hx
        rw [hG₀def x hxs, ENNReal.ofReal_div_of_pos (hρpos x hxs)]
        exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hF x hx)

/-- **Image bound on one chart piece.** -/
theorem volume_image_chart_le [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ} (hk : finrank ℝ E = k + 1)
    {u₀ : M → ℝ} {u : Fin k → M → ℝ} (hu₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u₀)
    (hu : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u j)) (x₀ : M) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt E x₀).source) :
    letI : MeasurableSpace M := borel M
    ∀ A : Set M, MeasurableSet A → A ⊆ K →
      volume ((fun x => (u₀ x, fun j => u j x)) '' A) ≤
        ∫⁻ x in A, ENNReal.ofReal
          (Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
            ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x)))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  intro A hA hAK
  let _ : MeasurableSpace M := borel M
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hsrc : φ.source = (chartAt E x₀).source := extChartAt_source _ _
  have hAs : A ⊆ φ.source := hsrc ▸ hAK.trans hKs
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  let vf' : Fin (k + 1) → M → ℝ := Fin.cons u₀ u
  have hvf' : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (vf' j) := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [vf'] using hu₀
    | succ j => simpa [vf'] using hu j
  let vf : Fin (finrank ℝ E) → M → ℝ := fun i => vf' (finCongr hk i)
  have hvf : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (vf i) := fun i => hvf' _
  have hcons : ∀ (x : M) (j : Fin (k + 1)),
      (Fin.cons (u₀ x) (fun j => u j x) : Fin (k + 1) → ℝ) j = vf' j x := by
    intro x j
    cases j using Fin.cases with
    | zero => simp [vf']
    | succ j => simp [vf']
  have hτ : ∀ x, prodModelEquiv hk (u₀ x, fun j => u j x) =
      (toEuclidean (E := E)).symm (WithLp.toLp 2 fun i => vf i x) := by
    intro x
    apply (toEuclidean (E := E)).injective
    ext i
    rw [toEuclidean_prodModelEquiv, ContinuousLinearEquiv.apply_symm_apply]
    exact hcons x _
  set f := chartFamilyMap x₀ vf with hf
  have himg : prodModelEquiv hk '' ((fun x => (u₀ x, fun j => u j x)) '' A) =
      f '' (φ '' A) := by
    rw [image_image, image_image]
    refine image_congr fun x hx => ?_
    rw [hτ, hf, chartFamilyMap, φ.left_inv (hAs hx)]
  have hφA := measurableSet_extChartAt_image x₀ A hA hAs
  have hφAT : φ '' A ⊆ φ.target := image_subset_iff.2 fun x hx => φ.map_source (hAs hx)
  have hfC : ContDiffOn ℝ ∞ f φ.target := by
    have hpi : ContDiffOn ℝ ∞ (fun y i => vf i (φ.symm y)) φ.target :=
      contDiffOn_pi.2 fun i =>
        contMDiffOn_iff_contDiffOn.mp ((hvf i).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    exact (((toEuclidean (E := E)).symm.toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ E) => ℝ)).symm.toContinuousLinearMap)
        |>.contDiff.comp_contDiffOn hpi)
  have hcont : ContinuousOn (fun y => |(fderiv ℝ f y).det|) φ.target :=
    continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hfC.continuousOn_fderiv_of_isOpen hT (by simp)))
  have hprod : ∀ x, ∏ i, Real.sqrt (g.inner x (gradientFun g (vf i) x) (gradientFun g (vf i) x)) =
      Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
        ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x)) := by
    intro x
    rw [Fintype.prod_equiv (finCongr hk) _
      (fun j => Real.sqrt (g.inner x (gradientFun g (vf' j) x) (gradientFun g (vf' j) x)))
      (fun i => rfl), Fin.prod_univ_succ]
    simp [vf']
  have hpt : ∀ x ∈ A, ENNReal.ofReal |(fderiv ℝ f (φ x)).det| ≤
      ENNReal.ofReal (chartDensity g x₀ x) * ENNReal.ofReal
        (Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
          ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x))) := by
    intro x hx
    have hρ0 : 0 ≤ chartDensity g x₀ x := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hρ0]
    apply ENNReal.ofReal_le_ofReal
    have hb := abs_det_fderiv_chartFamilyMap_le g x₀ hvf (φ.map_source (hAs hx))
    rw [φ.left_inv (hAs hx), hprod] at hb
    exact hb
  have hmp := measurePreserving_prodModelEquiv (E := E) hk
  calc volume ((fun x => (u₀ x, fun j => u j x)) '' A)
      = modelHaar (E := E) (prodModelEquiv hk '' ((fun x => (u₀ x, fun j => u j x)) '' A)) := by
        rw [← hmp.measure_preimage_equiv, MeasurableEquiv.preimage_image]
    _ = modelHaar (E := E) (f '' (φ '' A)) := by rw [himg]
    _ ≤ ∫⁻ y in φ '' A, ENNReal.ofReal |(fderiv ℝ f y).det| ∂(modelHaar (E := E)) :=
        addHaar_image_le_lintegral_abs_det_fderiv _ hφA fun y hy =>
          (hasFDerivAt_chartFamilyMap x₀ hvf (hφAT hy)).differentiableAt.hasFDerivAt
            |>.hasFDerivWithinAt
    _ ≤ _ := lintegral_extChartAt_image_le g x₀ hK hKs hcont A hA hAK _ hpt

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A compact manifold is a countable union of compact sets, each inside one chart. -/
theorem exists_chart_compact_cover [T2Space M] [CompactSpace M] [Nonempty M] :
    ∃ (xc : ℕ → M) (Kc : ℕ → Set M), (∀ i, IsCompact (Kc i)) ∧
      (∀ i, Kc i ⊆ (chartAt E (xc i)).source) ∧ ⋃ i, Kc i = univ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose K hKc hxK hKs using fun x : M =>
    exists_compact_subset (chartAt E x).open_source (mem_chart_source E x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  refine ⟨fun i => (t.toList[i]?).elim (Classical.arbitrary M) id,
    fun i => (t.toList[i]?).elim ∅ K, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only
    cases t.toList[i]? with
    | none => exact isCompact_empty
    | some x => exact hKc x
  · dsimp only
    cases t.toList[i]? with
    | none => exact empty_subset _
    | some x => exact hKs x
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 hxt)
    exact mem_iUnion.2 ⟨i, by simpa [hi] using interior_subset hpx⟩

end Measure

universe u uE

/-- **Image volume bound (area inequality with Hadamard).** For smooth `u₀, u₁, …, u_k` on
a closed Riemannian manifold modelled on `E`, `dim E = n = k + 1`, the Lebesgue measure of
the image of a measurable set `S` under `(u₀, u)` is at most `∫_S |∇u₀| ∏ⱼ |∇uⱼ| dvol_g`. -/
theorem smoothMapImageVolume :
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (n k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
      letI : MeasurableSpace M := borel M
      ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M),
      Module.finrank ℝ E = n → k + 1 = n → ∀ (u₀ : M → ℝ) (u : Fin k → M → ℝ),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u₀ → (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u j)) →
      ∀ S : Set M, MeasurableSet S →
      volume ((fun x => (u₀ x, fun j => u j x)) '' S) ≤
        ∫⁻ x in S, ENNReal.ofReal
          (Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
            ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x)))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  intro E _ _ _ n k M _ _ _ _ _ g hn hk u₀ u hu₀ hu S hS
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hk' : finrank ℝ E = k + 1 := hn.trans hk.symm
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [Set.eq_empty_of_isEmpty S]
  obtain ⟨xc, Kc, hKc, hKs, hcov⟩ := exists_chart_compact_cover (E := E) (M := M)
  have hPm : ∀ i, MeasurableSet (S ∩ disjointed Kc i) := fun i =>
    hS.inter (MeasurableSet.disjointed (fun i => (hKc i).measurableSet) i)
  have hSU : S = ⋃ i, S ∩ disjointed Kc i := by
    rw [← inter_iUnion, iUnion_disjointed, hcov, inter_univ]
  have hdisj : Pairwise (Function.onFun Disjoint fun i => S ∩ disjointed Kc i) := fun i j hij =>
    ((disjoint_disjointed Kc) hij).mono inter_subset_right inter_subset_right
  calc volume ((fun x => (u₀ x, fun j => u j x)) '' S)
      = volume (⋃ i, (fun x => (u₀ x, fun j => u j x)) '' (S ∩ disjointed Kc i)) := by
        rw [← image_iUnion, ← hSU]
    _ ≤ ∑' i, volume ((fun x => (u₀ x, fun j => u j x)) '' (S ∩ disjointed Kc i)) :=
        measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ x in S ∩ disjointed Kc i, ENNReal.ofReal
          (Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
            ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x)))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g :=
        ENNReal.tsum_le_tsum fun i =>
          volume_image_chart_le g hk' hu₀ hu (xc i) (hKc i) (hKs i) _ (hPm i)
            (inter_subset_right.trans (disjointed_subset Kc i))
    _ = _ := by rw [← lintegral_iUnion hPm hdisj, ← hSU]

end RicciFlow.Analysis.Manifold
