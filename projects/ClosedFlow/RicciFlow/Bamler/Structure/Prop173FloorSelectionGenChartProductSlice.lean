/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartProductSliceChart
import RicciFlow.Analysis.Manifold.Coarea.ProductSliceGenGram
import RicciFlow.Analysis.Integration.Measure.EuclideanParamDensity
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import DifferentialGeometry.Bundle.PartialMfderiv.Parameter
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # The product slice bound, over the product chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6942–6975 (steps 2–3).

This file proves the frozen `SplitFiberChartProductSliceStatementGen E n`
(`Prop173FloorSelectionGenChartCoareaLocal`) from the product chart
`SplitFiberProductChartStatementGen` (`Prop173FloorSelectionGenChartProductSliceChart`).
With the chart `Ψ(b, v)` (`y(Ψ(b, v)) = b`, `Ψ(a, ·) = Φ`), the density is
`J(v, b) = √det(⟨∂_{v_i}Ψ, ∂_{v_j}Ψ⟩)`. The steps:

* the Gram inequality `J ≤ |ω_k|(Ψ) · Jac Ψ` (`sqrt_gram_det_le_mul_of_dual`, as
  `⟨∇y_i, ∂_{b_j}Ψ⟩ = δ_ij` and `⟨∇y_i, ∂_{v_l}Ψ⟩ = 0`);
* the change of variables for the Riemannian volume through `Ψ ∘ T`, `T : E ≃ ℝ^k × ℝ²` an
  isometry onto the product (`map_volume_withDensity_orthonormalGram`);
* Tonelli (`setLIntegral_prod`), and `Ψ(B_∞(a, ρ) × B(v₀, ε)) ⊆ U ∩ {|y - a|_∞ < ρ}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea.ProductSliceGen
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section Generic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The standard basis of `ℝ^k × ℝ²`. -/
private def stdP (k : ℕ) : Fin k ⊕ Fin 2 → (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (fun j => (Pi.single j 1, 0)) (fun l => (0, EuclideanSpace.single l 1))

/-- The volume density `√det(⟨∂_mΨ, ∂_m'Ψ⟩)` of `Ψ : ℝ^k × ℝ² → M`. -/
private def fullJac (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M)
    (p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Matrix.of fun m m' : Fin k ⊕ Fin 2 => g.inner (Ψ p)
    (mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p (stdP k m))
    (mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p (stdP k m'))).det

/-- The area density `√det(⟨∂_{v_i}Ψ, ∂_{v_j}Ψ⟩)` of the slice `Ψ(b, ·)`. -/
private def sliceJac (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M)
    (p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin 2 => g.inner (Ψ p)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (fun v => Ψ (p.1, v)) p.2
      (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (fun v => Ψ (p.1, v)) p.2
      (EuclideanSpace.single j 1))).det

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The slice derivative is the derivative of `Ψ` in the direction `(0, e)`. -/
private theorem mfderiv_slice_apply {k : ℕ} {Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M}
    {p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p)
    (e : EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (fun v => Ψ (p.1, v)) p.2 e =
      mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p (0, e) := by
  have hι : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => (p.1, v))
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin k → ℝ)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hιm := hι.hasMFDerivAt
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (I' := 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))) (I'' := 𝓘(ℝ, E))
    (f := fun v : EuclideanSpace ℝ (Fin 2) => (p.1, v)) (g := Ψ) (x := p.2) hΨ
    hιm.mdifferentiableAt e
  rw [hιm.mfderiv] at hcomp
  exact hcomp

/-- **The pointwise Gram inequality.** If `Y_j(Ψ(b, v)) = b_j` near `p`, then
`J_{Ψ(·, b)}(v) ≤ √det(⟨∇Y_i, ∇Y_j⟩)(Ψ p) · Jac Ψ(p)`. -/
private theorem sliceJac_le_mul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (hdim : Module.finrank ℝ E = k + 2) {Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M}
    {O : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    (hΨ : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Ψ O)
    {Y : Fin k → M → ℝ} (hY : ∀ j, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y j))
    (hYΨ : ∀ p ∈ O, ∀ j, Y j (Ψ p) = p.1 j) {p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ O) :
    sliceJac g Ψ p ≤ Real.sqrt (Matrix.of fun i j : Fin k =>
      g.inner (Ψ p) (gradientFun g (Y i) (Ψ p)) (gradientFun g (Y j) (Ψ p))).det *
      fullJac g Ψ p := by
  have hΨp : MDifferentiableAt 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p :=
    (hΨ.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds hp)
  let D := mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ p
  have hYd : ∀ i (e : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)),
      g.inner (Ψ p) (gradientFun g (Y i) (Ψ p)) (D e) = e.1 i := by
    intro i e
    rw [inner_gradientFun]
    let Li : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (EuclideanSpace ℝ (Fin 2)))
    have hev : (Y i ∘ Ψ) =ᶠ[𝓝 p] Li := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact hYΨ q hq i
    have h1 := mfderiv_comp_apply p ((hY i) (Ψ p)) hΨp e
    have h2 := Filter.EventuallyEq.mfderiv_eq
      (I := 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))) (I' := 𝓘(ℝ, ℝ)) hev
    rw [Li.mfderiv_eq] at h2
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y i) (Ψ p) (D e) = e.1 i
    rw [← h1, h2]
    rfl
  let c : Fin k → TangentSpace 𝓘(ℝ, E) (Ψ p) := fun j => D (stdP k (Sum.inl j))
  let d : Fin 2 → TangentSpace 𝓘(ℝ, E) (Ψ p) := fun l => D (stdP k (Sum.inr l))
  have huc : ∀ i j, g.inner (Ψ p) (gradientFun g (Y i) (Ψ p)) (c j) =
      if i = j then 1 else 0 := by
    intro i j
    rw [hYd]
    simp [stdP, Pi.single_apply]
  have hud : ∀ i l, g.inner (Ψ p) (gradientFun g (Y i) (Ψ p)) (d l) = 0 := by
    intro i l
    rw [hYd]
    simp [stdP]
  have hnn : ∀ v : TangentSpace 𝓘(ℝ, E) (Ψ p), 0 ≤ g.inner (Ψ p) v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos (Ψ p) v hv).le
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (Ψ p)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hdim' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Ψ p)) =
      Fintype.card (Fin k) + Fintype.card (Fin 2) := by
    simp only [Fintype.card_fin]
    exact hdim
  have key := sqrt_gram_det_le_mul_of_dual (g.inner (Ψ p)) (g.symm (Ψ p)) hnn hdim' c
    (fun i => gradientFun g (Y i) (Ψ p)) d huc hud
  have hL : sliceJac g Ψ p = Real.sqrt (Matrix.of fun l l' : Fin 2 =>
      g.inner (Ψ p) (d l) (d l')).det := by
    unfold sliceJac
    simp only [mfderiv_slice_apply hΨp]
    rfl
  have hM : (Matrix.of fun m m' : Fin k ⊕ Fin 2 =>
      g.inner (Ψ p) (D (stdP k m)) (D (stdP k m'))) =
      Matrix.of fun m m' => g.inner (Ψ p) (Sum.elim c d m) (Sum.elim c d m') := by
    ext m m'
    rcases m with j | l <;> rcases m' with j' | l' <;> rfl
  have hR : fullJac g Ψ p = Real.sqrt (Matrix.of fun m m' : Fin k ⊕ Fin 2 =>
      g.inner (Ψ p) (Sum.elim c d m) (Sum.elim c d m')).det := by
    rw [← hM]
    rfl
  rw [hL, hR]
  exact key

omit [FiniteDimensional ℝ E] in
/-- **Continuity of the slice density.** -/
private theorem continuousOn_sliceJac (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    {Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M}
    {O : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    (hΨ : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Ψ O) :
    ContinuousOn (sliceJac g Ψ) O := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  let Φ' : (Fin k → ℝ) → EuclideanSpace ℝ (Fin 2) → M := fun b v => Ψ (b, v)
  have hid : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) => (q.1, q.2)) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  have hΦ' : ContMDiffAt (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, E) ∞
      (Function.uncurry Φ') p :=
    (hΨ.contMDiffAt (hO.mem_nhds hp)).comp p hid.contMDiffAt
  have hg : ContMDiffAt (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) =>
        (⟨Φ' q.1 q.2, g.inner (Φ' q.1 q.2)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) p :=
    (g.contMDiff.contMDiffAt.of_le (by simp)).comp p (hΦ'.of_le (by simp))
  have hv (i : Fin 2) : ContMDiffAt (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, E).tangent 0
      (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) => (⟨Φ' q.1 q.2,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
          (EuclideanSpace.single i 1)⟩ : TangentBundle 𝓘(ℝ, E) M)) p :=
    hΦ'.partial_mfderiv_apply (w := fun _ => (EuclideanSpace.single i 1 :
      EuclideanSpace ℝ (Fin 2))) (by
        rw [contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩) (by simp)
  have hent (i j : Fin 2) : ContinuousAt (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) =>
      g.inner (Φ' q.1 q.2)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
          (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
          (EuclideanSpace.single j 1))) p := by
    have hinner : ContMDiffAt (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 0
        (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) =>
          TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (Φ' q.1 q.2)
          (g.inner (Φ' q.1 q.2)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
              (EuclideanSpace.single i 1))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
              (EuclideanSpace.single j 1)))) p :=
      hg.clm_bundle_apply₂ (hv i) (hv j)
    have hvalue := (contMDiffAt_totalSpace.mp hinner).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hvalue.continuousAt
  have hmat : ContinuousAt (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) =>
      (Matrix.of fun i j : Fin 2 => g.inner (Φ' q.1 q.2)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
          (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (Φ' q.1) q.2
          (EuclideanSpace.single j 1)) : Matrix (Fin 2) (Fin 2) ℝ)) p :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hent i j
  exact Real.continuous_sqrt.continuousAt.comp
    ((continuous_id.matrix_det.continuousAt).comp hmat)

omit [FiniteDimensional ℝ E] in
/-- Two points that are equal give the same Gram matrix. -/
private theorem gram_point_congr (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x x' : M}
    (h : x = x') (w : Fin 2 → E) :
    (Matrix.of fun i j : Fin 2 => g.inner x (w i) (w j)) =
      Matrix.of fun i j : Fin 2 => g.inner x' (w i) (w j) := by
  subst h
  rfl

section Measure

private local instance instMeasEProductSlice : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance instMeasMProductSlice : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The change of variables, as an inequality.** For `Ψ` smooth and injective on an open
`O ⊇ S` and `h ≤ Jac Ψ · F ∘ Ψ` on `S`, `∫_S h ≤ ∫_{Ψ(S)} F dvol_g`. -/
private theorem setLIntegral_le_image [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (hdim : Module.finrank ℝ E = k + 2) {Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M}
    {O : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    (hΨ : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Ψ O)
    (hinj : InjOn Ψ O) {S : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    (hSO : S ⊆ O) (F : M → ℝ≥0∞) (hF : Measurable F)
    (h : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (hpt : ∀ p ∈ S, h p ≤ ENNReal.ofReal (fullJac g Ψ p) * F (Ψ p)) :
    ∫⁻ p in S, h p ≤ ∫⁻ x in Ψ '' S, F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  let e : Fin (Module.finrank ℝ E) ≃ Fin k ⊕ Fin 2 := (finCongr hdim).trans finSumFinEquiv.symm
  let b0 := stdOrthonormalBasis ℝ E
  let ob : OrthonormalBasis (Fin k ⊕ Fin 2) ℝ E := b0.reindex e
  let T : E ≃L[ℝ] (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) :=
    ob.repr.toContinuousLinearEquiv.trans
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ⊕ Fin 2 => ℝ)).trans
        ((ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin k) (Fin 2) (fun _ => ℝ)).trans
          ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm)))
  have hTmp : MeasurePreserving T volume volume := by
    have h1 := ob.measurePreserving_repr
    have h2 := PiLp.volume_preserving_ofLp (Fin k ⊕ Fin 2)
    have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin 2 => ℝ)
    have h4 := (MeasurePreserving.id (volume : Measure (Fin k → ℝ))).prod
      (PiLp.volume_preserving_toLp (Fin 2))
    exact h4.comp (h3.comp (h2.comp h1))
  have hTapp : ∀ z, T z = (fun i => ob.repr z (Sum.inl i),
      WithLp.toLp 2 (fun j => ob.repr z (Sum.inr j))) := fun z => rfl
  have hTstd : ∀ m, T (ob m) = stdP k m := by
    intro m
    rw [hTapp, ob.repr_self]
    rcases m with j | l
    · refine Prod.ext ?_ ?_
      · funext i
        simp [stdP, Pi.single_apply]
      · ext i
        simp [stdP]
    · refine Prod.ext ?_ ?_
      · funext i
        simp [stdP]
      · ext i
        simp [stdP]
  set f : E → M := fun z => Ψ (T z) with hf_def
  have hUE : IsOpen (T ⁻¹' O) := hO.preimage T.continuous
  have hK : IsOpen (T ⁻¹' S) := hS.preimage T.continuous
  have hKU : T ⁻¹' S ⊆ T ⁻¹' O := preimage_mono hSO
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f (T ⁻¹' O) :=
    (hΨ.of_le (by simp)).comp
      ((T : E →L[ℝ] (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)).contMDiff.contMDiffOn)
      (fun z hz => hz)
  have hfi : InjOn f (T ⁻¹' S) := fun z hz z' hz' hzz =>
    T.injective (hinj (hSO hz) (hSO hz') hzz)
  have hmap := map_volume_withDensity_orthonormalGram g f b0 hUE hK.measurableSet hKU hf hfi
  have hfd : ∀ z ∈ T ⁻¹' O, ∀ v : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z v =
        mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ (T z) (T v) := by
    intro z hz v
    have hΨz : MDifferentiableAt 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ
        (T z) := (hΨ.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds hz)
    have h1 := mfderiv_comp_apply z hΨz T.mdifferentiableAt v
    rw [T.mfderiv_eq] at h1
    exact h1
  have hDeq : ∀ z ∈ T ⁻¹' O, Real.sqrt (Matrix.of fun i j => g.inner (f z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 i)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 j))).det =
      fullJac g Ψ (T z) := by
    intro z hz
    have hb : ∀ i, T (b0 i) = stdP k (e i) := by
      intro i
      rw [← hTstd]
      congr 1
      simp [ob]
    have hm : (Matrix.of fun i j => g.inner (f z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 i)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 j))) =
        (Matrix.of fun m m' : Fin k ⊕ Fin 2 => g.inner (Ψ (T z))
          (mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ (T z) (stdP k m))
          (mfderiv 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Ψ (T z)
            (stdP k m'))).submatrix e e := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, hfd z hz, hb]
      rfl
    rw [hm, Matrix.det_submatrix_equiv_self]
    rfl
  have hDc : ContinuousOn (fun v => Real.sqrt (Matrix.of fun i j => g.inner (f v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 i)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 j))).det)
      (T ⁻¹' O) :=
    (continuousOn_const.mul (continuousOn_paramDensity g hUE hf)).congr fun v _ =>
      (modelHaarScalarFactor_mul_paramDensity g f v b0).symm
  have hDm : AEMeasurable (fun v => ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
      g.inner (f v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 i))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 j))).det)) (volume.restrict (T ⁻¹' S)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hDc.mono hKU)).aemeasurable
      hK.measurableSet
  have hfm : AEMeasurable f (volume.restrict (T ⁻¹' S)) :=
    (hf.continuousOn.mono hKU).aemeasurable hK.measurableSet
  have himage : f '' (T ⁻¹' S) = Ψ '' S := by
    rw [hf_def, ← Set.image_image (g := Ψ) (f := T), Set.image_preimage_eq S T.surjective]
  calc ∫⁻ p in S, h p
      = ∫⁻ z in T ⁻¹' S, h (T z) :=
        (hTmp.setLIntegral_comp_preimage_emb T.toHomeomorph.measurableEmbedding h S).symm
    _ ≤ ∫⁻ z in T ⁻¹' S, ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
          g.inner (f z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 i))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (b0 j))).det) * F (f z) := by
        refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
        rw [hDeq z (hKU hz)]
        exact hpt _ hz
    _ = ∫⁻ z, F (f z) ∂((volume.restrict (T ⁻¹' S)).withDensity fun v => ENNReal.ofReal
          (Real.sqrt (Matrix.of fun i j => g.inner (f v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 i))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 j))).det)) :=
        (lintegral_withDensity_eq_lintegral_mul₀ hDm (hF.comp_aemeasurable hfm)).symm
    _ = ∫⁻ x, F x ∂(Measure.map f ((volume.restrict (T ⁻¹' S)).withDensity fun v =>
          ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => g.inner (f v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 i))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v (b0 j))).det))) :=
        (lintegral_map' hF.aemeasurable
          (hfm.mono_ac (withDensity_absolutelyContinuous _ _))).symm
    _ = ∫⁻ x in f '' (T ⁻¹' S), F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g :=
        congrArg (fun μ => ∫⁻ x, F x ∂μ) hmap
    _ = ∫⁻ x in Ψ '' S, F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by rw [himage]

end Measure

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The product slice bound, over the product chart.** -/
theorem splitFiberChartProductSliceGen_of_productChart {n : ℕ}
    (hpc : SplitFiberProductChartStatementGen.{u} E n) :
    SplitFiberChartProductSliceStatementGen.{u} E n := by
  intro hn h2 X y t a hy hreg U hU Φ R hΦ hinj hmaps himm v₀ hv₀
  obtain ⟨ε, hε, ρ₀, hρ₀, hεR, Ψ, O, hO, hsub, hΨs, hΨi, hΨU, hΨa⟩ :=
    hpc hn h2 X y t a hy hreg U hU Φ R hΦ hmaps himm v₀ hv₀
  have hdim : Module.finrank ℝ E = (n - 2) + 2 := by omega
  set g := X.data.S.base.metric t with hg
  have hJc := continuousOn_sliceJac g hO hΨs
  have hYd : ∀ j, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y j t) := fun j =>
    (hy j).mdifferentiable (by simp)
  refine ⟨ε, hε, ρ₀, hρ₀, hεR, fun v b => Ψ (b, v), fun v b => sliceJac g Ψ (b, v), ?_, ?_,
    fun _ _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · refine hΨs.continuousOn.comp continuous_swap.continuousOn ?_
    rintro ⟨v, b⟩ ⟨hv, hb⟩
    exact hsub ⟨hb, hv⟩
  · refine hJc.comp continuous_swap.continuousOn ?_
    rintro ⟨v, b⟩ ⟨hv, hb⟩
    exact hsub ⟨hb, hv⟩
  · intro v hv
    have hv2 : v ∈ Metric.ball v₀ (2 * ε) := by
      rw [Metric.mem_closedBall] at hv
      rw [Metric.mem_ball]
      linarith
    have hΨv : Ψ (a, v) = Φ v := (hΨa v hv2).2
    refine ⟨hΨv, ?_⟩
    have hev : (fun v' => Ψ (a, v')) =ᶠ[𝓝 v] Φ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv2] with v' hv'
      exact (hΨa v' hv').2
    have hd := Filter.EventuallyEq.mfderiv_eq
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓘(ℝ, E)) hev
    have hA : ∀ i : Fin 2, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
        (fun v' => Ψ (a, v')) v (EuclideanSpace.single i 1) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1) : E) :=
      fun i => by rw [hd]; rfl
    change Real.sqrt (Matrix.of fun i j : Fin 2 => g.inner (Ψ (a, v))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (fun v' => Ψ (a, v')) v
        (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (fun v' => Ψ (a, v')) v
        (EuclideanSpace.single j 1))).det = _
    simp only [hA]
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt A.det)
      (gram_point_congr g hΨv fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
  · intro w hw hw0 ρ hρ hρρ₀
    have hS : Metric.ball a ρ ×ˢ Metric.ball v₀ ε ⊆ O := fun p hp =>
      hsub ⟨(Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρρ₀))
        hp.1, Metric.ball_subset_closedBall hp.2⟩
    let F : X.data.M → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (w x * splitPrefixJacobianGen X y (Fin.last (n - 2)) t x)
    have hωeq : ∀ x, splitPrefixJacobianGen X y (Fin.last (n - 2)) t x =
        Real.sqrt (Matrix.of fun i j : Fin (n - 2) =>
          g.inner x (gradientFun g (y i t) x) (gradientFun g (y j t) x)).det := fun x => rfl
    have hFm : Measurable F := by
      have hmat : Measurable fun x => (fun i j : Fin (n - 2) =>
          g.inner x (gradientFun g (y i t) x) (gradientFun g (y j t) x)) :=
        measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
          measurable_inner_gradientFun g (y i t) (y j t)
      have hdet : Continuous fun A : Fin (n - 2) → Fin (n - 2) → ℝ => (Matrix.of A).det :=
        Continuous.matrix_det continuous_id
      exact ENNReal.measurable_ofReal.comp (hw.measurable.mul
        (Real.continuous_sqrt.measurable.comp (hdet.measurable.comp hmat)))
    have hpt : ∀ p ∈ Metric.ball a ρ ×ˢ Metric.ball v₀ ε,
        ENNReal.ofReal (w (Ψ p) * sliceJac g Ψ p) ≤
          ENNReal.ofReal (fullJac g Ψ p) * F (Ψ p) := by
      intro p hp
      have hle := sliceJac_le_mul g hdim hO hΨs hYd (fun q hq j => (hΨU q hq).2 j) (hS hp)
      have hfj : 0 ≤ fullJac g Ψ p := Real.sqrt_nonneg _
      calc ENNReal.ofReal (w (Ψ p) * sliceJac g Ψ p)
          ≤ ENNReal.ofReal (fullJac g Ψ p *
              (w (Ψ p) * splitPrefixJacobianGen X y (Fin.last (n - 2)) t (Ψ p))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hωeq]
            have := mul_le_mul_of_nonneg_left hle (hw0 (Ψ p))
            linarith
        _ = ENNReal.ofReal (fullJac g Ψ p) * F (Ψ p) := ENNReal.ofReal_mul hfj
    have key := setLIntegral_le_image g hdim hO hΨs hΨi (Metric.isOpen_ball.prod Metric.isOpen_ball)
      hS F hFm _ hpt
    have himg : Ψ '' (Metric.ball a ρ ×ˢ Metric.ball v₀ ε) ⊆
        U ∩ {x | ∀ j, |y j t x - a j| < ρ} := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(hΨU p (hS hp)).1, fun j => ?_⟩
      rw [(hΨU p (hS hp)).2 j, ← Real.dist_eq]
      exact (dist_le_pi_dist p.1 a j).trans_lt hp.1
    have hhm : AEMeasurable (fun p => ENNReal.ofReal (w (Ψ p) * sliceJac g Ψ p))
        ((volume.prod volume).restrict (Metric.ball a ρ ×ˢ Metric.ball v₀ ε)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hw.comp_continuousOn (hΨs.continuousOn.mono hS)).mul (hJc.mono hS))).aemeasurable
        (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
    calc ∫⁻ b in Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε,
          ENNReal.ofReal (w (Ψ (b, v)) * sliceJac g Ψ (b, v))
        = ∫⁻ p in Metric.ball a ρ ×ˢ Metric.ball v₀ ε,
            ENNReal.ofReal (w (Ψ p) * sliceJac g Ψ p) ∂(volume.prod volume) :=
          (setLIntegral_prod _ hhm).symm
      _ ≤ ∫⁻ x in Ψ '' (Metric.ball a ρ ×ˢ Metric.ball v₀ ε), F x
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M g := key
      _ ≤ _ := lintegral_mono_set himg

/-- **The product slice bound** (`SplitFiberChartProductSliceStatementGen`), proved. -/
theorem splitFiberChartProductSliceGen {n : ℕ} :
    SplitFiberChartProductSliceStatementGen.{u} E n :=
  splitFiberChartProductSliceGen_of_productChart splitFiberProductChartGen

end RicciFlow.Bamler.Structure
