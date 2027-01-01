/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ImageVolumeBound
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Volume under a homothety between two Riemannian manifolds

Generic input (L-2) of Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
Theorem 15.69 (TeX l.5722–5724, Fubini step of Claim 15.65, l.5530–5541).

`riemannianVolumeHomothetyImage` has, verbatim, the body of
`RicciFlow.Bamler.Structure.RiemannianVolumeHomothetyImageStatement`
(`Thm1569SurvivorVolumeLocalProof.lean`): if `Φ : M₁ → M₂` is injective on an open `V`,
differentiable there with `Φ^* g₂ = λ g₁` (`λ > 0`, `dim M₁ = dim M₂ = m`), then for Borel
`D ⊆ V`, `Φ D` is Borel and `∫_{Φ D} f dvol₂ = λ^{m/2} ∫_D f ∘ Φ dvol₁` for Borel `f ≥ 0`.

The proof is the two-manifold, universe-polymorphic version of the one-manifold conformal case
(`RiemannianVolumeConformalImageLocalSplit.lean`, `ConformalChartGramProof.lean`):

* `chartVolume_image_eq`: on a chart source, `vol B = ∫_{x(B)} √det G ∘ x⁻¹ d(modelHaar)`.
* `homothetyChartGram`: `Φ̃ = y ∘ Φ ∘ x⁻¹` is differentiable at `x p` and its Jacobian matrix
  `A` satisfies `Aᵀ G₂(Φ p) A = λ G₁(p)`; hence `|det A| √det G₂ = λ^{m/2} √det G₁`.
* `riemannianVolume_homothety_image_local`: the identity `vol₂ (Φ B) = λ^{m/2} vol₁ B` for Borel
  `B` in a chart neighbourhood (Mathlib's Euclidean change of variables).
* `riemannianVolume_homothety_image_measurableSet`: the same for Borel `D ⊆ V` (countable cover,
  disjointed pieces, injectivity).
* `riemannianVolumeHomothetyImage`: the density form, from
  `vol₂|_{Φ D} = λ^{m/2} • map Ψ (vol₁|_D)` for a Borel extension `Ψ` of `Φ|_V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff NNReal ENNReal

universe u

namespace RicciFlow.Analysis.Manifold

section LinearAlgebra

/-- `Aᵀ G' A = s² G` with `s ≥ 0` gives `|det A| √det G' = s^{card ι} √det G`. -/
theorem abs_det_mul_sqrt_det_of_transpose_mul_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} (hs : 0 ≤ s) (A G G' : Matrix ι ι ℝ)
    (h : A.transpose * G' * A = s ^ 2 • G) :
    |A.det| * Real.sqrt G'.det = s ^ Fintype.card ι * Real.sqrt G.det := by
  have hdet : A.det ^ 2 * G'.det = (s ^ Fintype.card ι) ^ 2 * G.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at this
    calc A.det ^ 2 * G'.det = A.det * G'.det * A.det := by ring
      _ = (s ^ 2) ^ Fintype.card ι * G.det := this
      _ = (s ^ Fintype.card ι) ^ 2 * G.det := by ring
  rw [← Real.sqrt_sq (abs_nonneg A.det), ← Real.sqrt_sq (pow_nonneg hs (Fintype.card ι)),
    ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _), sq_abs, hdet]

/-- `Aᵀ G' A = λ G` with `λ ≥ 0` gives `|det A| √det G' = λ^{card ι / 2} √det G`. -/
theorem abs_det_mul_sqrt_det_of_transpose_mul_mul_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 ≤ lam) (A G G' : Matrix ι ι ℝ)
    (h : A.transpose * G' * A = lam • G) :
    |A.det| * Real.sqrt G'.det = lam ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt G.det := by
  have h' : A.transpose * G' * A = Real.sqrt lam ^ 2 • G := by
    rw [Real.sq_sqrt hlam]
    exact h
  rw [abs_det_mul_sqrt_det_of_transpose_mul_mul_sq (Real.sqrt_nonneg lam) A G G' h',
    Real.sqrt_eq_rpow lam, ← Real.rpow_natCast, ← Real.rpow_mul hlam,
    show (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / 2 by ring]

end LinearAlgebra

section ChartVolume

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

/-- The inverse chart maps Borel subsets of the chart target to Borel sets. -/
theorem measurableSet_extChartAt_symm_image_of_subset (b : M)
    {T : Set (EuclideanSpace ℝ (Fin m))}
    (hT : MeasurableSet[borel _] T) (hTt : T ⊆ (extChartAt (𝓡 m) b).target) :
    MeasurableSet[borel M] ((extChartAt (𝓡 m) b).symm '' T) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  classical
  have hS : IsOpen (extChartAt (𝓡 m) b).source := isOpen_extChartAt_source b
  have hpw : Measurable ((extChartAt (𝓡 m) b).source.piecewise (extChartAt (𝓡 m) b)
      fun _ => extChartAt (𝓡 m) b b) :=
    ContinuousOn.measurable_piecewise (continuousOn_extChartAt b) continuousOn_const
      hS.measurableSet
  rw [(extChartAt (𝓡 m) b).symm_image_eq_source_inter_preimage hTt]
  convert hS.measurableSet.inter (hpw hT) using 1
  ext p
  constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, ?_⟩
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp]
    exact h
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp] at h
    exact h

variable [IsManifold (𝓡 m) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The chart formula for the Riemannian volume of a Borel set.** For a Borel `B` inside the
source of `x = extChartAt α`, `vol B = ∫_{x(B)} √det G(x⁻¹ z) d(modelHaar) z`. -/
theorem chartVolume_image_eq (g : SmoothRiemannianMetric (𝓡 m) M) (α : M) (B : Set M)
    (hBs : B ⊆ (extChartAt (𝓡 m) α).source) (hB : MeasurableSet[borel M] B) :
    riemannianVolumeMeasure (𝓡 m) M g B =
      ∫⁻ z in extChartAt (𝓡 m) α '' B,
        ENNReal.ofReal (chartDensity g α ((extChartAt (𝓡 m) α).symm z))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  classical
  set φ := extChartAt (𝓡 m) α with hφ
  have hW : IsOpen φ.source := isOpen_extChartAt_source α
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M
  have : LocallyCompactSpace φ.source := hW.locallyCompactSpace
  let K : ℕ → Set M := fun j => (↑) '' compactCovering φ.source j
  have hKc : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_compactCovering φ.source j).image continuous_subtype_val
  have hKs : ∀ j, K j ⊆ φ.source := fun j => by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  have hKm : Monotone K := fun i j hij => image_mono (compactCovering_subset φ.source hij)
  have hKu : ⋃ j, K j = φ.source := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hmono : Monotone fun j => B ∩ K j := fun i j hij => inter_subset_inter_right _ (hKm hij)
  have hBK : B = ⋃ j, B ∩ K j := by rw [← inter_iUnion, hKu, inter_eq_left.2 hBs]
  have h1 : riemannianVolumeMeasure (𝓡 m) M g B = chartLocalMeasure g α B := by
    rw [hBK, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun j => ?_
    rw [← Measure.restrict_apply hB, ← Measure.restrict_apply hB,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α (hKc j)
        (by rw [← extChartAt_source (𝓡 m)]; exact hKs j)]
  have hφB : MeasurableSet (φ '' B) :=
    measurableSet_extChartAt_image (E := EuclideanSpace ℝ (Fin m)) (M := M) α B hB hBs
  have hφBt : φ '' B ⊆ φ.target := image_subset_iff.2 fun p hp => φ.map_source (hBs hp)
  have hT : IsOpen φ.target := isOpen_extChartAt_target α
  rw [h1]
  calc chartLocalMeasure g α B
      = ∫⁻ y in φ.target, ENNReal.ofReal (chartDensity g α (φ.symm y)) *
          B.indicator (1 : M → ℝ≥0∞) (φ.symm y) ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
        rw [← lintegral_indicator_one hB, chartLocalMeasure_lintegral g α
          (Measurable.indicator (f := (1 : M → ℝ≥0∞)) measurable_one hB)]
    _ = ∫⁻ y in φ.target, (φ '' B).indicator
          (fun y => ENNReal.ofReal (chartDensity g α (φ.symm y))) y
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
        refine setLIntegral_congr_fun hT.measurableSet fun y hy => ?_
        by_cases hyB : φ.symm y ∈ B
        · have hyimg : y ∈ φ '' B := ⟨φ.symm y, hyB, φ.right_inv hy⟩
          rw [indicator_of_mem hyB, indicator_of_mem hyimg,
            Pi.one_apply, mul_one]
        · have hyimg : y ∉ φ '' B := by
            rintro ⟨p, hp, rfl⟩
            exact hyB (by rwa [φ.left_inv (hBs hp)])
          rw [indicator_of_notMem hyB, indicator_of_notMem hyimg, mul_zero]
    _ = ∫⁻ z in φ '' B, ENNReal.ofReal (chartDensity g α (φ.symm z))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
        rw [lintegral_indicator hφB, Measure.restrict_restrict hφB, inter_eq_left.2 hφBt]

end ChartVolume

section Gram

variable {m : ℕ} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₁]
  [IsManifold (𝓡 m) ∞ M₁] {M₂ : Type*} [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂] [IsManifold (𝓡 m) ∞ M₂]

/-- The chart frame of `b` at a point `q` of its chart source is `D(y⁻¹)(bₖ)` at `y q`. -/
theorem chartBasisVecFiber_eq_mfderiv_extChartAt_symm_of_mem_source (b : M₂) {q : M₂}
    (hq : q ∈ (extChartAt (𝓡 m) b).source)
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    @Eq (EuclideanSpace ℝ (Fin m)) (chartBasisVecFiber (I := 𝓡 m) b k q)
      (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm (extChartAt (𝓡 m) b q)
        (chartModelBasis (EuclideanSpace ℝ (Fin m)) k)) := by
  have h1 : @Eq (EuclideanSpace ℝ (Fin m)) (chartBasisVecFiber (I := 𝓡 m) b k q)
      (chartBasisVecFiber (I := 𝓡 m) b k
        ((extChartAt (𝓡 m) b).symm (extChartAt (𝓡 m) b q))) := by
    rw [(extChartAt (𝓡 m) b).left_inv hq]
  exact h1.trans (chartBasisVecFiber_eq_mfderiv_extChartAt_symm b
    ((extChartAt (𝓡 m) b).map_source hq) k)

/-- `D(y⁻¹)(y q) ∘ Dy(q) = id` on the chart source, as an equation in the model space. -/
theorem mfderiv_extChartAt_symm_apply_mfderiv_extChartAt_of_mem_source (b : M₂) {q : M₂}
    (hq : q ∈ (extChartAt (𝓡 m) b).source) (v : TangentSpace (𝓡 m) q) :
    @Eq (EuclideanSpace ℝ (Fin m))
      (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm (extChartAt (𝓡 m) b q)
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b) q v)) v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 m) (x := b) hq
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

/-- The matrix of `D(y ∘ Φ ∘ x⁻¹)(x p)` (`x = extChartAt a`, `y = extChartAt b`) in the chart
model basis. -/
def homothetyChartJacobianMatrix (Φ : M₁ → M₂) (a : M₁) (b : M₂) (p : M₁) :
    Matrix (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ :=
  LinearMap.toMatrix (chartModelBasis (EuclideanSpace ℝ (Fin m)))
    (chartModelBasis (EuclideanSpace ℝ (Fin m)))
    (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) (extChartAt (𝓡 m) a p) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))

/-- **The Gram-matrix form of `Φ^* g₂ = λ g₁` in charts.** `Φ̃ = y ∘ Φ ∘ x⁻¹` is
differentiable at `x p` and its Jacobian matrix `A` satisfies `Aᵀ G₂(Φ p) A = λ G₁(p)`. -/
theorem homothetyChartGram (g₁ : SmoothRiemannianMetric (𝓡 m) M₁)
    (g₂ : SmoothRiemannianMetric (𝓡 m) M₂) (lam : ℝ) (Φ : M₁ → M₂) (a : M₁) (b : M₂) (p : M₁)
    (hp : p ∈ (extChartAt (𝓡 m) a).source) (hΦp : Φ p ∈ (extChartAt (𝓡 m) b).source)
    (hd : MDifferentiableAt (𝓡 m) (𝓡 m) Φ p)
    (hconf : ∀ v w : TangentSpace (𝓡 m) p,
      g₂.inner (Φ p) (mfderiv (𝓡 m) (𝓡 m) Φ p v) (mfderiv (𝓡 m) (𝓡 m) Φ p w) =
        lam * g₁.inner p v w) :
    DifferentiableAt ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm)
        (extChartAt (𝓡 m) a p) ∧
      (homothetyChartJacobianMatrix Φ a b p).transpose * chartGramMatrix g₂ b (Φ p) *
          homothetyChartJacobianMatrix Φ a b p =
        lam • chartGramMatrix g₁ a p := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt (𝓡 m) a).target, (extChartAt (𝓡 m) a).symm z = p :=
    ⟨_, (extChartAt (𝓡 m) a).map_source hp, (extChartAt (𝓡 m) a).left_inv hp⟩
  have hxz : extChartAt (𝓡 m) a ((extChartAt (𝓡 m) a).symm z) = z :=
    (extChartAt (𝓡 m) a).right_inv hz
  have hXd : MDifferentiableAt (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) a).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b)
      (Φ ((extChartAt (𝓡 m) a).symm z)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (𝓡 m)])
  have hΦX : MDifferentiableAt (𝓡 m) (𝓡 m) (Φ ∘ (extChartAt (𝓡 m) a).symm) z := hd.comp z hXd
  have hFd : MDifferentiableAt (𝓡 m) (𝓡 m)
      (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z := hYd.comp z hΦX
  have hdiff : DifferentiableAt ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 hFd
  rw [hxz]
  refine ⟨hdiff, ?_⟩
  set A := homothetyChartJacobianMatrix (m := m) Φ a b ((extChartAt (𝓡 m) a).symm z) with hAdef
  have hchain : ∀ v : EuclideanSpace ℝ (Fin m), @Eq (EuclideanSpace ℝ (Fin m))
      (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z v)
      (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b) (Φ ((extChartAt (𝓡 m) a).symm z))
        (mfderiv (𝓡 m) (𝓡 m) Φ ((extChartAt (𝓡 m) a).symm z)
          (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) a).symm z v))) := by
    intro v
    have h1 : @Eq (EuclideanSpace ℝ (Fin m))
        (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z v)
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z v) := by
      rw [mfderiv_eq_fderiv]
      rfl
    refine h1.trans ?_
    rw [mfderiv_comp (x := z) hYd hΦX, mfderiv_comp (x := z) hd hXd]
    rfl
  have hrepr : ∀ j, @Eq (EuclideanSpace ℝ (Fin m))
      (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z
        (chartModelBasis (EuclideanSpace ℝ (Fin m)) j))
      (∑ k, A k j • chartModelBasis (EuclideanSpace ℝ (Fin m)) k) := by
    intro j
    have hA : ∀ k, A k j = (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr
        (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z
          (chartModelBasis (EuclideanSpace ℝ (Fin m)) j)) k := by
      intro k
      rw [hAdef, homothetyChartJacobianMatrix, LinearMap.toMatrix_apply, hxz]
      rfl
    simp_rw [hA]
    exact ((chartModelBasis (EuclideanSpace ℝ (Fin m))).sum_repr _).symm
  have hΦe : ∀ j, mfderiv (𝓡 m) (𝓡 m) Φ ((extChartAt (𝓡 m) a).symm z)
      (chartBasisVecFiber (I := 𝓡 m) a j ((extChartAt (𝓡 m) a).symm z)) =
      (∑ k, A k j • chartBasisVecFiber (I := 𝓡 m) b k (Φ ((extChartAt (𝓡 m) a).symm z)) :
        TangentSpace (𝓡 m) (Φ ((extChartAt (𝓡 m) a).symm z))) := by
    intro j
    have he : @Eq (EuclideanSpace ℝ (Fin m))
        (chartBasisVecFiber (I := 𝓡 m) a j ((extChartAt (𝓡 m) a).symm z))
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin m)) j)) :=
      chartBasisVecFiber_eq_mfderiv_extChartAt_symm a hz j
    have hq : Φ ((extChartAt (𝓡 m) a).symm z) ∈ (extChartAt (𝓡 m) b).source := hΦp
    have hk : ∀ k, @Eq (EuclideanSpace ℝ (Fin m))
        (chartBasisVecFiber (I := 𝓡 m) b k (Φ ((extChartAt (𝓡 m) a).symm z)))
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm
          (extChartAt (𝓡 m) b (Φ ((extChartAt (𝓡 m) a).symm z)))
          (chartModelBasis (EuclideanSpace ℝ (Fin m)) k)) := fun k =>
      chartBasisVecFiber_eq_mfderiv_extChartAt_symm_of_mem_source b hq k
    have hYs := mfderiv_extChartAt_symm_apply_mfderiv_extChartAt_of_mem_source b hq
      (mfderiv (𝓡 m) (𝓡 m) Φ ((extChartAt (𝓡 m) a).symm z)
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin m)) j)))
    have hlin : ∀ (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
        (c : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) → ℝ),
        T (∑ k, c k • chartModelBasis (EuclideanSpace ℝ (Fin m)) k) =
          ∑ k, c k • T (chartModelBasis (EuclideanSpace ℝ (Fin m)) k) := fun T c => by
      simp only [map_sum, map_smul]
    have s1 : @Eq (EuclideanSpace ℝ (Fin m))
        (mfderiv (𝓡 m) (𝓡 m) Φ ((extChartAt (𝓡 m) a).symm z)
          (chartBasisVecFiber (I := 𝓡 m) a j ((extChartAt (𝓡 m) a).symm z)))
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm
          (extChartAt (𝓡 m) b (Φ ((extChartAt (𝓡 m) a).symm z)))
          (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin m)) j))) := by
      rw [he, hchain]
      exact hYs.symm
    have s2 : @Eq (EuclideanSpace ℝ (Fin m))
        (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm
          (extChartAt (𝓡 m) b (Φ ((extChartAt (𝓡 m) a).symm z)))
          (fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin m)) j)))
        (∑ k, A k j • (chartBasisVecFiber (I := 𝓡 m) b k (Φ ((extChartAt (𝓡 m) a).symm z)) :
          EuclideanSpace ℝ (Fin m))) := by
      rw [hrepr j]
      refine (hlin (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) b).symm
          (extChartAt (𝓡 m) b (Φ ((extChartAt (𝓡 m) a).symm z)))) fun k => A k j).trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [hk k]; rfl
    exact s1.trans s2
  ext i j
  rw [Matrix.smul_apply, chartGramMatrix_apply, smul_eq_mul, ← hconf, hΦe i, hΦe j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, chartGramMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The pointwise Jacobian identity of a homothety in charts.**
`|det DΦ̃(x p)| · √det G₂(Φ p) = λ^{m/2} · √det G₁(p)`. -/
theorem homothetyChartJacobian (g₁ : SmoothRiemannianMetric (𝓡 m) M₁)
    (g₂ : SmoothRiemannianMetric (𝓡 m) M₂) {lam : ℝ} (hlam : 0 ≤ lam) (Φ : M₁ → M₂) (a : M₁)
    (b : M₂) (p : M₁)
    (hp : p ∈ (extChartAt (𝓡 m) a).source) (hΦp : Φ p ∈ (extChartAt (𝓡 m) b).source)
    (hd : MDifferentiableAt (𝓡 m) (𝓡 m) Φ p)
    (hconf : ∀ v w : TangentSpace (𝓡 m) p,
      g₂.inner (Φ p) (mfderiv (𝓡 m) (𝓡 m) Φ p v) (mfderiv (𝓡 m) (𝓡 m) Φ p w) =
        lam * g₁.inner p v w) :
    DifferentiableAt ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm)
        (extChartAt (𝓡 m) a p) ∧
      |(fderiv ℝ (extChartAt (𝓡 m) b ∘ Φ ∘ (extChartAt (𝓡 m) a).symm)
          (extChartAt (𝓡 m) a p)).det| * chartDensity g₂ b (Φ p) =
        lam ^ ((m : ℝ) / 2) * chartDensity g₁ a p := by
  obtain ⟨hdiff, hG⟩ := homothetyChartGram g₁ g₂ lam Φ a b p hp hΦp hd hconf
  refine ⟨hdiff, ?_⟩
  have h := abs_det_mul_sqrt_det_of_transpose_mul_mul_smul hlam _ _ _ hG
  have hk : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) = m := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  rw [hk, homothetyChartJacobianMatrix, LinearMap.det_toMatrix] at h
  exact h

end Gram

section Glue

variable {m : ℕ} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₁]
  [IsManifold (𝓡 m) ∞ M₁] [T2Space M₁] [SigmaCompactSpace M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂]
  [IsManifold (𝓡 m) ∞ M₂] [T2Space M₂] [SigmaCompactSpace M₂]

/-- **Local homothety change of variables.** Every `a ∈ V` has an open neighbourhood `W ⊆ V`
such that for Borel `B ⊆ W`, `Φ B` is Borel and `vol₂ (Φ B) = λ^{m/2} vol₁ B`. -/
theorem riemannianVolume_homothety_image_local (g₁ : SmoothRiemannianMetric (𝓡 m) M₁)
    (g₂ : SmoothRiemannianMetric (𝓡 m) M₂) {lam : ℝ} (hlam : 0 < lam) {V : Set M₁}
    {Φ : M₁ → M₂} (hV : IsOpen V) (hinj : InjOn Φ V)
    (hΦ : ∀ p ∈ V, MDifferentiableAt (𝓡 m) (𝓡 m) Φ p ∧
      ∀ v w : TangentSpace (𝓡 m) p,
        g₂.inner (Φ p) (mfderiv (𝓡 m) (𝓡 m) Φ p v) (mfderiv (𝓡 m) (𝓡 m) Φ p w) =
          lam * g₁.inner p v w)
    (a : M₁) (ha : a ∈ V) :
    ∃ W : Set M₁, IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧
      ∀ B ⊆ W, MeasurableSet[borel M₁] B →
        MeasurableSet[borel M₂] (Φ '' B) ∧
          riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' B) =
            ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * riemannianVolumeMeasure (𝓡 m) M₁ g₁ B := by
  let _ : MeasurableSpace M₁ := borel M₁
  have : BorelSpace M₁ := ⟨rfl⟩
  let _ : MeasurableSpace M₂ := borel M₂
  have : BorelSpace M₂ := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  set x := extChartAt (𝓡 m) a with hx
  set y := extChartAt (𝓡 m) (Φ a) with hy
  set F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := y ∘ Φ ∘ x.symm with hF
  have hcont : ContinuousOn Φ V := fun p hp => (hΦ p hp).1.continuousAt.continuousWithinAt
  refine ⟨(V ∩ x.source) ∩ Φ ⁻¹' y.source,
    (hcont.mono inter_subset_left).isOpen_inter_preimage
      (hV.inter (isOpen_extChartAt_source a)) (isOpen_extChartAt_source (Φ a)),
    ⟨⟨ha, mem_extChartAt_source a⟩, mem_extChartAt_source (Φ a)⟩, fun p hp => hp.1.1, ?_⟩
  intro B hBV hB
  have hBx : B ⊆ x.source := fun p hp => (hBV hp).1.2
  have hΦB : Φ '' B ⊆ y.source := image_subset_iff.2 fun p hp => (hBV hp).2
  have hjacB : ∀ p ∈ B, DifferentiableAt ℝ F (x p) ∧
      |(fderiv ℝ F (x p)).det| * chartDensity g₂ (Φ a) (Φ p) =
        lam ^ ((m : ℝ) / 2) * chartDensity g₁ a p :=
    fun p hp => homothetyChartJacobian g₁ g₂ hlam.le Φ a (Φ a) p (hBx hp) (hBV hp).2
      (hΦ p (hBV hp).1.1).1 (hΦ p (hBV hp).1.1).2
  have hSm : MeasurableSet (x '' B) :=
    measurableSet_extChartAt_image (E := EuclideanSpace ℝ (Fin m)) (M := M₁) a B hB hBx
  have hF' : ∀ z ∈ x '' B, HasFDerivWithinAt F (fderiv ℝ F z) (x '' B) z := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hjacB p hp).1.hasFDerivAt.hasFDerivWithinAt
  have hFx : ∀ p ∈ B, F (x p) = y (Φ p) := fun p hp => by
    change y (Φ (x.symm (x p))) = y (Φ p)
    rw [x.left_inv (hBx hp)]
  have hFinj : InjOn F (x '' B) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hFx p hp, hFx q hq] at hpq
    rw [hinj (hBV hp).1.1 (hBV hq).1.1 (y.injOn (hBV hp).2 (hBV hq).2 hpq)]
  have hFS : F '' (x '' B) = y '' (Φ '' B) := by
    rw [image_image, image_image]
    exact image_congr hFx
  have hFSm : MeasurableSet (F '' (x '' B)) := measurable_image_of_fderivWithin hSm hF' hFinj
  have hΦBm : MeasurableSet (Φ '' B) := by
    have h := measurableSet_extChartAt_symm_image_of_subset (Φ a) hFSm (by
      rw [hFS]
      exact image_subset_iff.2 fun q hq => y.map_source (hΦB hq))
    rwa [hFS, y.symm_image_image_of_subset_source hΦB] at h
  refine ⟨hΦBm, Eq.symm ?_⟩
  have hρ : ∀ p ∈ B, ENNReal.ofReal |(fderiv ℝ F (x p)).det| *
      ENNReal.ofReal (chartDensity g₂ (Φ a) (y.symm (F (x p)))) =
      ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) *
        ENNReal.ofReal (chartDensity g₁ a (x.symm (x p))) := by
    intro p hp
    rw [hFx p hp, y.left_inv (hΦB ⟨p, hp, rfl⟩), x.left_inv (hBx hp),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      (hjacB p hp).2]
  calc ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * riemannianVolumeMeasure (𝓡 m) M₁ g₁ B
      = ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) *
          ∫⁻ z in x '' B, ENNReal.ofReal (chartDensity g₁ a (x.symm z))
            ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
        rw [chartVolume_image_eq g₁ a B hBx hB]
    _ = ∫⁻ z in x '' B, ENNReal.ofReal |(fderiv ℝ F z).det| *
          ENNReal.ofReal (chartDensity g₂ (Φ a) (y.symm (F z)))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hSm ?_
        rintro _ ⟨p, hp, rfl⟩
        exact (hρ p hp).symm
    _ = ∫⁻ w in F '' (x '' B), ENNReal.ofReal (chartDensity g₂ (Φ a) (y.symm w))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul
          (modelHaar (E := EuclideanSpace ℝ (Fin m)))
          hSm hF' hFinj fun w => ENNReal.ofReal (chartDensity g₂ (Φ a) (y.symm w))).symm
    _ = riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' B) := by
        rw [hFS, chartVolume_image_eq g₂ (Φ a) (Φ '' B) hΦB hΦBm]

/-- **Homothety change of variables for Borel sets.** For Borel `D ⊆ V`, `Φ D` is Borel and
`vol₂ (Φ D) = λ^{m/2} vol₁ D`: a countable subcover of `V` by the neighbourhoods of
`riemannianVolume_homothety_image_local`, disjointed pieces, and injectivity on `V`. -/
theorem riemannianVolume_homothety_image_measurableSet (g₁ : SmoothRiemannianMetric (𝓡 m) M₁)
    (g₂ : SmoothRiemannianMetric (𝓡 m) M₂) {lam : ℝ} (hlam : 0 < lam) {V : Set M₁}
    {Φ : M₁ → M₂} (hV : IsOpen V) (hinj : InjOn Φ V)
    (hΦ : ∀ p ∈ V, MDifferentiableAt (𝓡 m) (𝓡 m) Φ p ∧
      ∀ v w : TangentSpace (𝓡 m) p,
        g₂.inner (Φ p) (mfderiv (𝓡 m) (𝓡 m) Φ p v) (mfderiv (𝓡 m) (𝓡 m) Φ p w) =
          lam * g₁.inner p v w)
    {D : Set M₁} (hDV : D ⊆ V) (hD : MeasurableSet[borel M₁] D) :
    MeasurableSet[borel M₂] (Φ '' D) ∧
      riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' D) =
        ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * riemannianVolumeMeasure (𝓡 m) M₁ g₁ D := by
  let _ : MeasurableSpace M₁ := borel M₁
  have : BorelSpace M₁ := ⟨rfl⟩
  let _ : MeasurableSpace M₂ := borel M₂
  have : BorelSpace M₂ := ⟨rfl⟩
  choose W hWo hmem hWV hWB using
    fun a (ha : a ∈ V) => riemannianVolume_homothety_image_local g₁ g₂ hlam hV hinj hΦ a ha
  let W' : V → Set M₁ := fun a => W a a.2
  have : SecondCountableTopology M₁ :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M₁
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W' (fun a => hWo a a.2)
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hUW : V ⊆ ⋃ a ∈ T, W' a := by
    intro x hx
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hmem x hx⟩
  have hTne : T.Nonempty := by
    obtain ⟨a, haT, -⟩ := mem_iUnion₂.1 (hUW (hDV hx₀))
    exact ⟨a, haT⟩
  obtain ⟨e, rfl⟩ := hTc.exists_eq_range hTne
  let Wn : ℕ → Set M₁ := fun k => W' (e k)
  have hcov : D ⊆ ⋃ k, Wn k := by
    intro x hx
    obtain ⟨a, ⟨k, rfl⟩, hxa⟩ := mem_iUnion₂.1 (hUW (hDV hx))
    exact mem_iUnion.2 ⟨k, hxa⟩
  let Dk : ℕ → Set M₁ := fun k => D ∩ disjointed Wn k
  have hDm : ∀ k, MeasurableSet (Dk k) := fun k =>
    hD.inter (MeasurableSet.disjointed (fun j => (hWo _ (e j).2).measurableSet) k)
  have hDd : Pairwise (Function.onFun Disjoint Dk) := fun i j hij =>
    (disjoint_disjointed Wn hij).mono inter_subset_right inter_subset_right
  have hDD : D = ⋃ k, Dk k := by
    simp only [Dk]
    rw [← inter_iUnion, iUnion_disjointed]
    exact (inter_eq_left.2 hcov).symm
  have hloc' : ∀ k, MeasurableSet (Φ '' Dk k) ∧
      riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' Dk k) =
        ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * riemannianVolumeMeasure (𝓡 m) M₁ g₁ (Dk k) :=
    fun k => hWB (e k) (e k).2 (Dk k) (inter_subset_right.trans (disjointed_subset _ _)) (hDm k)
  have himgd : Pairwise (Function.onFun Disjoint fun k => Φ '' Dk k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyx := hinj (hDV hy.1) (hDV hx.1) hxy
    subst hyx
    exact Set.disjoint_left.1 (hDd hij) hx hy
  have himg : Φ '' D = ⋃ k, Φ '' Dk k := by
    conv_lhs => rw [hDD]
    exact image_iUnion
  refine ⟨himg ▸ MeasurableSet.iUnion fun k => (hloc' k).1, ?_⟩
  calc riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' D)
      = ∑' k, riemannianVolumeMeasure (𝓡 m) M₂ g₂ (Φ '' Dk k) := by
        rw [himg, measure_iUnion himgd fun k => (hloc' k).1]
    _ = ∑' k, ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) *
          riemannianVolumeMeasure (𝓡 m) M₁ g₁ (Dk k) := tsum_congr fun k => (hloc' k).2
    _ = ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * riemannianVolumeMeasure (𝓡 m) M₁ g₁ D := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hDd hDm, ← hDD]

end Glue

/-- **(L-2) Homothety change of variables between two Riemannian manifolds.** This is,
verbatim, the body of `RicciFlow.Bamler.Structure.RiemannianVolumeHomothetyImageStatement`. -/
theorem riemannianVolumeHomothetyImage :
    ∀ {m₁ m₂ : ℕ} (M₁ M₂ : Type u) [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin m₁)) M₁] [IsManifold (𝓡 m₁) ∞ M₁] [T2Space M₁]
    [SigmaCompactSpace M₁] [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin m₂)) M₂]
    [IsManifold (𝓡 m₂) ∞ M₂] [T2Space M₂] [SigmaCompactSpace M₂], m₁ = m₂ →
    ∀ (g₁ : SmoothRiemannianMetric (𝓡 m₁) M₁) (g₂ : SmoothRiemannianMetric (𝓡 m₂) M₂) (lam : ℝ),
    0 < lam → ∀ (V : Set M₁) (Φ : M₁ → M₂), IsOpen V → InjOn Φ V →
    (∀ p ∈ V, MDifferentiableAt (𝓡 m₁) (𝓡 m₂) Φ p ∧
      ∀ v w : TangentSpace (𝓡 m₁) p,
        g₂.inner (Φ p) (mfderiv (𝓡 m₁) (𝓡 m₂) Φ p v) (mfderiv (𝓡 m₁) (𝓡 m₂) Φ p w) =
          lam * g₁.inner p v w) →
    ∀ D : Set M₁, D ⊆ V → MeasurableSet[borel M₁] D →
      MeasurableSet[borel M₂] (Φ '' D) ∧
      ∀ f : M₂ → ℝ≥0∞, Measurable[borel M₂] f →
        ∫⁻ q in Φ '' D, f q ∂riemannianVolumeMeasure (𝓡 m₂) M₂ g₂ =
          ENNReal.ofReal (lam ^ ((m₁ : ℝ) / 2)) *
            ∫⁻ p in D, f (Φ p) ∂riemannianVolumeMeasure (𝓡 m₁) M₁ g₁ := by
  intro m₁ m₂ M₁ M₂ _ _ _ _ _ _ _ _ _ _ hm g₁ g₂ lam hlam V Φ hV hinj hΦ D hDV hD
  subst hm
  have hset := fun {D' : Set M₁} =>
    riemannianVolume_homothety_image_measurableSet (D := D') g₁ g₂ hlam hV hinj hΦ
  refine ⟨(hset hDV hD).1, fun f hf => ?_⟩
  let _ : MeasurableSpace M₁ := borel M₁
  have : BorelSpace M₁ := ⟨rfl⟩
  let _ : MeasurableSpace M₂ := borel M₂
  have : BorelSpace M₂ := ⟨rfl⟩
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set c := ENNReal.ofReal (lam ^ ((m₁ : ℝ) / 2)) with hc
  have hcont : ContinuousOn Φ V := fun p hp => (hΦ p hp).1.continuousAt.continuousWithinAt
  set Ψ : M₁ → M₂ := V.piecewise Φ fun _ => Φ x₀ with hΨdef
  have hΨ : Measurable Ψ := hcont.measurable_piecewise continuousOn_const hV.measurableSet
  have hΨΦ : ∀ p ∈ V, Ψ p = Φ p := fun p hp => piecewise_eq_of_mem _ _ _ hp
  have hμ : (riemannianVolumeMeasure (𝓡 m₁) M₂ g₂).restrict (Φ '' D) =
      c • Measure.map Ψ ((riemannianVolumeMeasure (𝓡 m₁) M₁ g₁).restrict D) := by
    refine Measure.ext fun S hS => ?_
    have hDS : MeasurableSet (D ∩ Ψ ⁻¹' S) := hD.inter (hΨ hS)
    have himg : Φ '' (D ∩ Ψ ⁻¹' S) = S ∩ Φ '' D := by
      ext q
      constructor
      · rintro ⟨p, ⟨hpD, hpS⟩, rfl⟩
        exact ⟨by rwa [mem_preimage, hΨΦ p (hDV hpD)] at hpS, p, hpD, rfl⟩
      · rintro ⟨hqS, p, hpD, rfl⟩
        exact ⟨p, ⟨hpD, by rwa [mem_preimage, hΨΦ p (hDV hpD)]⟩, rfl⟩
    rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.map_apply hΨ hS,
      Measure.restrict_apply (hΨ hS), smul_eq_mul, ← himg, inter_comm (Ψ ⁻¹' S) D,
      (hset (inter_subset_left.trans hDV) hDS).2]
  calc ∫⁻ q in Φ '' D, f q ∂riemannianVolumeMeasure (𝓡 m₁) M₂ g₂
      = ∫⁻ q, f q ∂(c • Measure.map Ψ ((riemannianVolumeMeasure (𝓡 m₁) M₁ g₁).restrict D)) := by
        rw [hμ]
    _ = c * ∫⁻ p in D, f (Ψ p) ∂riemannianVolumeMeasure (𝓡 m₁) M₁ g₁ := by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf hΨ]
    _ = c * ∫⁻ p in D, f (Φ p) ∂riemannianVolumeMeasure (𝓡 m₁) M₁ g₁ := by
        congr 1
        exact setLIntegral_congr_fun hD fun p hp => by rw [hΨΦ p (hDV hp)]

end RicciFlow.Analysis.Manifold
