/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceJacobianMapProof
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof

/-! # (w3a): the Riemannian chart Jacobian of a smooth map is continuous

Generic child (w3a) `RiemannianChartJacobianContinuousOnStatement` of Theorem 15.69, (Sc-i-w),
(w3) (`Thm1569ChartSliceJacobianMapProof.lean`). The file sits in `Bamler/Structure` only
because the coordinate metrics `rowSliceMetricCoord`, `sliceMetricCoord` and the statement live
there; the content is Bamler-free.

`riemannianChartJacobian g h ψ p = √(R_{chartAt p}(chartAt p p))` with
`R_c(x) = det[(ψ^* h)_c(x)] / det[g_c(x)]` (`chartGramRatio`), the Gram matrices in the
standard basis.

* `gram_comp_eq`: Gram matrices transform as `Pᵀ G P` under a linear map `T` (`P` its matrix).
* `sliceMetricCoord_gram_det_pos`: `det[g_c(x)] > 0` in an atlas chart.
* `chartGramRatio_chart_eq` (j1): `R_c(c p) = R_{c'}(c' p)` for atlas charts `c, c'` at `p` and
  `ψ` differentiable at `p` (chain rule `rowSliceMetricCoord_eq_comp_chart`; both determinants
  pick up `det P²`).
* `chartGramRatio_continuousOn` (j2): `R_c` is continuous on `c.target ∩ c⁻¹ U`.
* `riemannianChartJacobianContinuousOn` (j3): near `a`, `J = √(R_{chartAt a} ∘ chartAt a)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology Matrix
universe uE uN uM

namespace RicciFlow.Bamler.Structure

/-! ## Linear algebra of Gram matrices -/

section Gram

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A vector of `ℝ^d` is the sum of its coordinates times the standard basis. -/
theorem euclidean_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

/-- **Gram matrices under a linear change of basis**: the Gram matrix of `B ∘ A` on the vectors
`T eᵢ` is `Pᵀ G P`, `G` the Gram matrix on `eᵢ` and `P` the matrix of `T`. -/
theorem gram_comp_eq (B : F →L[ℝ] F →L[ℝ] ℝ) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j : Fin d => B (A (T (EuclideanSpace.single i 1)))
        (A (T (EuclideanSpace.single j 1)))) =
      (Matrix.of fun k i : Fin d => T (EuclideanSpace.single i 1) k)ᵀ *
        (Matrix.of fun k l : Fin d => B (A (EuclideanSpace.single k 1))
          (A (EuclideanSpace.single l 1))) *
        (Matrix.of fun k i : Fin d => T (EuclideanSpace.single i 1) k) := by
  ext i j
  rw [Matrix.of_apply]
  conv_lhs => rw [← euclidean_sum_single (T (EuclideanSpace.single i 1)),
    ← euclidean_sum_single (T (EuclideanSpace.single j 1))]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The quadratic form of a Gram matrix. -/
theorem dotProduct_gram_mulVec (B : F →L[ℝ] F →L[ℝ] ℝ) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ ((Matrix.of fun i j : Fin d => B (A (EuclideanSpace.single i 1))
        (A (EuclideanSpace.single j 1))) *ᵥ x) =
      B (A (∑ i, x i • EuclideanSpace.single i 1)) (A (∑ j, x j • EuclideanSpace.single j 1)) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Gram

/-! ## The Gram ratio in a chart -/

section Chart

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {N : Type uN} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The ratio `det[(ψ^* h)_c(x)] / det[g_c(x)]` of the Gram determinants in a chart `c`. -/
def chartGramRatio (g : SmoothRiemannianMetric (𝓡 d) N) (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : N → M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Matrix.of fun i j : Fin d => rowSliceMetricCoord h ψ c
      (x, EuclideanSpace.single i 1, EuclideanSpace.single j 1)).det /
    (Matrix.of fun i j : Fin d => sliceMetricCoord g c
      (x, EuclideanSpace.single i 1, EuclideanSpace.single j 1)).det

omit [FiniteDimensional ℝ E] in
theorem riemannianChartJacobian_eq_chartGramRatio (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M) (p : N) :
    riemannianChartJacobian g h ψ p = ENNReal.ofReal (Real.sqrt (chartGramRatio g h ψ
      (chartAt (EuclideanSpace ℝ (Fin d)) p) (chartAt (EuclideanSpace ℝ (Fin d)) p p))) :=
  rfl

/-- The Gram determinant of a metric in an atlas chart is positive. -/
theorem sliceMetricCoord_gram_det_pos (g : SmoothRiemannianMetric (𝓡 d) N)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c.target) :
    0 < (Matrix.of fun i j : Fin d => sliceMetricCoord g c
      (z, EuclideanSpace.single i 1, EuclideanSpace.single j 1)).det := by
  apply Matrix.PosDef.det_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
    fun x hx => ?_
  · simp only [Matrix.of_apply, star_trivial]
    exact g.symm _ _ _
  · have hv : (∑ i, x i • EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      exact Fintype.linearIndependent_iff.1
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent x (by simpa using h0) i
    exact lt_of_lt_of_eq (sliceMetricCoord_pos g hc hz hv)
      (dotProduct_gram_mulVec (F := EuclideanSpace ℝ (Fin d)) (g.inner (c.symm z))
        (mfderiv (𝓡 d) (𝓡 d) c.symm z) x).symm

omit [FiniteDimensional ℝ E] in
/-- **(j1) Chart independence of the Gram ratio.** -/
theorem chartGramRatio_chart_eq (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M)
    {c c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N)
    {p : N} (hp : p ∈ c.source) (hp' : p ∈ c'.source)
    (hψ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p) :
    chartGramRatio g h ψ c (c p) = chartGramRatio g h ψ c' (c' p) := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc
  have hm' := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc'
  have hz : c p ∈ c.target := c.map_source hp
  have hcz : c.symm (c p) = p := c.left_inv hp
  let θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y => c' (c.symm y)
  have hθz : θ (c p) = c' p := by simp only [θ, hcz]
  have hcs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (c p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hc'p : MDifferentiableAt (𝓡 d) (𝓡 d) c' (c.symm (c p)) := by
    rw [hcz]
    exact (contMDiffAt_of_mem_maximalAtlas hm' hp').mdifferentiableAt (by simp)
  have hc's : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm (θ (c p)) := by
    rw [hθz]
    exact (contMDiffAt_symm_of_mem_maximalAtlas hm' (c'.map_source hp')).mdifferentiableAt
      (by simp)
  have hθ : DifferentiableAt ℝ θ (c p) :=
    mdifferentiableAt_iff_differentiableAt.mp (hc'p.comp (c p) hcs)
  have hev : ∀ᶠ z' in 𝓝 (c p), c.symm z' = c'.symm (θ z') := by
    have hO := c.isOpen_inter_preimage_symm c'.open_source
    filter_upwards [hO.mem_nhds ⟨hz, by simpa [hcz] using hp'⟩] with z' hz'
    exact (c'.left_inv hz'.2).symm
  have hψ' : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c'.symm) (θ (c p)) := by
    have h1 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm (θ (c p))) := by
      rwa [hθz, c'.left_inv hp']
    exact h1.comp _ hc's
  have hid : MDifferentiableAt (𝓡 d) (𝓡 d) (id ∘ c'.symm) (θ (c p)) :=
    mdifferentiableAt_id.comp _ hc's
  have hrow : ∀ v w, rowSliceMetricCoord h ψ c (c p, v, w) =
      rowSliceMetricCoord h ψ c' (c' p, fderiv ℝ θ (c p) v, fderiv ℝ θ (c p) w) := by
    intro v w
    rw [rowSliceMetricCoord_eq_comp_chart h ψ ψ c c' θ v w
      (hev.mono fun z' hz' => by rw [hz']) hψ' hθ, hθz]
  have hsl : ∀ v w, sliceMetricCoord g c (c p, v, w) =
      sliceMetricCoord g c' (c' p, fderiv ℝ θ (c p) v, fderiv ℝ θ (c p) w) := by
    intro v w
    have h1 := rowSliceMetricCoord_eq_comp_chart (E := EuclideanSpace ℝ (Fin d)) g id id c c' θ
      v w (hev.mono fun z' hz' => by simp only [id, hz']) hid hθ
    rw [hθz] at h1
    exact h1
  set T := fderiv ℝ θ (c p)
  set P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k i => T (EuclideanSpace.single i 1) k
  have hnum : (Matrix.of fun i j : Fin d => rowSliceMetricCoord h ψ c
      (c p, EuclideanSpace.single i 1, EuclideanSpace.single j 1)) =
      Pᵀ * (Matrix.of fun k l : Fin d => rowSliceMetricCoord h ψ c'
        (c' p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)) * P := by
    simp only [hrow]
    exact gram_comp_eq (F := E) (h.inner (ψ (c'.symm (c' p))))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c'.symm) (c' p)) T
  have hden : (Matrix.of fun i j : Fin d => sliceMetricCoord g c
      (c p, EuclideanSpace.single i 1, EuclideanSpace.single j 1)) =
      Pᵀ * (Matrix.of fun k l : Fin d => sliceMetricCoord g c'
        (c' p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)) * P := by
    simp only [hsl]
    exact gram_comp_eq (F := EuclideanSpace ℝ (Fin d)) (g.inner (c'.symm (c' p)))
      (mfderiv (𝓡 d) (𝓡 d) c'.symm (c' p)) T
  have hpos := sliceMetricCoord_gram_det_pos g hc hz
  have hG' := (sliceMetricCoord_gram_det_pos g hc' (c'.map_source hp')).ne'
  rw [hden] at hpos
  simp only [Matrix.det_mul, Matrix.det_transpose] at hpos
  have hP : P.det ≠ 0 := by
    rintro h0
    simp [h0] at hpos
  unfold chartGramRatio
  rw [hnum, hden]
  simp only [Matrix.det_mul, Matrix.det_transpose]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hP hG') hP) hG']
  ring

omit [FiniteDimensional ℝ E] in
/-- **(j2) The Gram ratio is continuous in a fixed atlas chart** where `ψ` is smooth. -/
theorem chartGramRatio_continuousOn (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : Set N} {ψ : N → M}
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) (hU : IsOpen U)
    (hψ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U) :
    ContinuousOn (chartGramRatio g h ψ c) (c.target ∩ c.symm ⁻¹' U) := by
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' U) := c.isOpen_inter_preimage_symm hU
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hψc : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ ∘ c.symm) (c.target ∩ c.symm ⁻¹' U) :=
    hψ.comp (hcs.mono inter_subset_left) fun x hx => hx.2
  have hrow := (rowSliceMetricCoord_contDiffOn h ψ c hO hψc).continuousOn
  have hsl := (sliceMetricCoord_contDiffOn g hc).continuousOn
  have hnum : ContinuousOn (fun x => (Matrix.of fun i j : Fin d => rowSliceMetricCoord h ψ c
      (x, EuclideanSpace.single i 1, EuclideanSpace.single j 1)).det)
      (c.target ∩ c.symm ⁻¹' U) := by
    refine continuous_id.matrix_det.comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact hrow.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, mem_univ _⟩
  have hden : ContinuousOn (fun x => (Matrix.of fun i j : Fin d => sliceMetricCoord g c
      (x, EuclideanSpace.single i 1, EuclideanSpace.single j 1)).det) c.target := by
    refine continuous_id.matrix_det.comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact hsl.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, mem_univ _⟩
  exact hnum.div (hden.mono inter_subset_left) fun x hx =>
    (sliceMetricCoord_gram_det_pos g hc hx.1).ne'

end Chart

/-! ## (w3a) -/

/-- **(w3a) The Riemannian Jacobian of a smooth map is continuous** (j3, glue): near `a ∈ U`
the Jacobian is `√(R_c ∘ c)` for the fixed chart `c = chartAt a` (j1), which is continuous (j2). -/
theorem riemannianChartJacobianContinuousOn (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    RiemannianChartJacobianContinuousOnStatement.{uE, uN, uM} E := by
  intro d N _ _ _ M _ _ _ g h U ψ hU hψ a ha
  set c := chartAt (EuclideanSpace ℝ (Fin d)) a
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ a
  have hO : IsOpen (c.source ∩ U) := c.open_source.inter hU
  have haO : a ∈ c.source ∩ U := ⟨mem_chart_source _ a, ha⟩
  have hcont : ContinuousOn (fun p => ENNReal.ofReal (Real.sqrt (chartGramRatio g h ψ c (c p))))
      (c.source ∩ U) := by
    have hmaps : MapsTo c (c.source ∩ U) (c.target ∩ c.symm ⁻¹' U) := fun p hp =>
      ⟨c.map_source hp.1, by simpa [c.left_inv hp.1] using hp.2⟩
    have h2 := (chartGramRatio_continuousOn g h hcA hU hψ).comp
      (c.continuousOn.mono inter_subset_left) hmaps
    exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn h2)
  have heq : riemannianChartJacobian g h ψ =ᶠ[𝓝 a]
      fun p => ENNReal.ofReal (Real.sqrt (chartGramRatio g h ψ c (c p))) := by
    filter_upwards [hO.mem_nhds haO] with p hp
    rw [riemannianChartJacobian_eq_chartGramRatio, chartGramRatio_chart_eq g h ψ
      (chart_mem_atlas _ p) hcA (mem_chart_source _ p) hp.1
      ((hψ.mdifferentiableOn (by simp) p hp.2).mdifferentiableAt (hU.mem_nhds hp.2))]
  exact ((hcont.continuousAt (hO.mem_nhds haO)).congr heq.symm).continuousWithinAt

end RicciFlow.Bamler.Structure
