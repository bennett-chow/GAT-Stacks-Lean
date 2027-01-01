/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.InjectiveAreaInequality

/-! # Children of the parabolic interior chart bound: the chart volume lower bound

We prove `ChartVolumeLowerStatement E` (from
`RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof`): the area formula through a map
`Φ : ℝ^d → M` smooth on an open `U ⊇ K` and injective on the compact `K`, with pulled back
metric `≥ λ` on `K`, gives `λ^{d/2} ∫_K f ∘ Φ ≤ ∫_{Φ K} f dvol_g`.

Proof. Identify `E` with `ℝ^d` by the linear isomorphism `e` sending the model basis `β` of
`E` to the standard (orthonormal) basis, so that `e` carries the model Haar measure of `E`
to Lebesgue measure. The weighted area inequality
`lintegral_paramDensity_mul_le_lintegral_image` for `F = Φ ∘ e` on `e⁻¹ K` bounds the
integral of `J · f ∘ F` by the integral over the image, where `J = √det` of the Gram matrix
`h(dΦ eβₐ, dΦ eβ_b)`. That matrix satisfies `xᵀ P x ≥ λ |x|²`, so its eigenvalues are at
least `λ` and `det P ≥ λ^d`.

We also record why `ChartScalarUniformlySmoothStatement E` is false as frozen, and state the
localized sibling `ChartScalarUniformlySmoothLocalStatement E` (not proved here).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-! ## A determinant lower bound -/

/-- A symmetric real matrix with `xᵀ P x ≥ λ |x|²` (`λ ≥ 0`) has `det P ≥ λ^n`. -/
theorem pow_le_det_of_quadratic_lower {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ a b, P a b = P b a) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), lam * ‖x‖ ^ 2 ≤ ∑ a, ∑ b, x a * P a b * x b) :
    lam ^ n ≤ P.det := by
  have hP : P.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hs i j]
  rw [hP.det_eq_prod_eigenvalues]
  have hev : ∀ i, lam ≤ hP.eigenvalues i := by
    intro i
    rw [hP.eigenvalues_eq i]
    have hv : ‖hP.eigenvectorBasis i‖ = 1 := hP.eigenvectorBasis.orthonormal.1 i
    have h1 := h (hP.eigenvectorBasis i)
    rw [hv] at h1
    simp only [one_pow, mul_one] at h1
    refine h1.trans_eq ?_
    simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [RCLike.ofReal_real_eq_id, id]
  calc lam ^ n = ∏ _i : Fin n, lam := by simp
    _ ≤ ∏ i, hP.eigenvalues i :=
      Finset.prod_le_prod₀ (fun _ _ => hlam) fun i _ => hev i

/-- Expansion of a bilinear form on linear combinations. -/
theorem bilin_sum_sum {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (D : V →L[ℝ] W) (u : ι → V) (x : ι → ℝ) :
    B (D (∑ a, x a • u a)) (D (∑ c, x c • u c)) =
      ∑ a, ∑ c, x a * B (D (u a)) (D (u c)) * x c := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ## The chart volume lower bound -/

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- **Chart volume lower bound** (the area formula with `√det G ≥ λ^{d/2}`). -/
theorem chartVolumeLower : ChartVolumeLowerStatement.{u} E := by
  intro M _ _ _ _ _ _ _ h d Φ U K lam f hd hU hΦ hKU hK hinj hlam hell _
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).reindex (finCongr hd)
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (β.equiv b.toBasis (Equiv.refl _)).toContinuousLinearEquiv
  have heβ (a : Fin (Module.finrank ℝ E)) : e (β a) = b a := by
    simp [e, Module.Basis.equiv_apply]
  -- `e` carries the model Haar measure to Lebesgue measure
  have hmap : Measure.map e (modelHaar (E := E)) = volume := by
    change Measure.map e β.addHaar = volume
    rw [β.map_addHaar e]
    have hb : β.map e.toLinearEquiv = b.toBasis :=
      Module.Basis.eq_of_apply_eq fun a => by simp [heβ]
    rw [hb, b.addHaar_eq_volume]
  have hmp : MeasurePreserving e (modelHaar (E := E)) volume := ⟨e.continuous.measurable, hmap⟩
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- the parametrization `F = Φ ∘ e` on `B = e⁻¹ K`
  set F : E → M := fun w => Φ (e w) with hF
  set B : Set E := e ⁻¹' K with hB
  have hFs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F (e ⁻¹' U) :=
    hΦ.comp e.contDiff.contMDiff.contMDiffOn fun _ hw => hw
  have hUo : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hBU : B ⊆ e ⁻¹' U := fun _ hw => hKU hw
  have hBm : MeasurableSet B := hK.isClosed.measurableSet.preimage e.continuous.measurable
  have hinjF : InjOn F B := fun _ h₁ _ h₂ h12 => e.injective (hinj h₁ h₂ h12)
  have hFB : F '' B = Φ '' K := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e w, hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm z, by simpa [hB] using hz, by simp [hF]⟩
  -- the density bound
  have hdens : ∀ w ∈ B, Real.sqrt lam ^ d ≤ paramDensity (I := 𝓘(ℝ, E)) h F w := by
    intro w hw
    have hwU : e w ∈ U := hKU hw
    have hh : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Φ (e w) :=
      ((hΦ (e w) hwU).contMDiffAt (hU.mem_nhds hwU)).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 d) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F w =
        (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
      rw [show F = Φ ∘ e from rfl, mfderiv_comp w hh hem, mfderiv_eq_fderiv, e.fderiv]
      ext v
      rfl
    set D := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ (e w) with hD
    set P := paramGramMatrix (I := 𝓘(ℝ, E)) h F w with hPdef
    have hP (a c : Fin (Module.finrank ℝ E)) : P a c = h.inner (Φ (e w)) (D (b a)) (D (b c)) := by
      rw [hPdef, paramGramMatrix_apply, hd']
      change h.inner (Φ (e w)) (D (e (β a))) (D (e (β c))) = _
      rw [heβ, heβ]
    have hdet : lam ^ d ≤ P.det := by
      rw [hd]
      refine pow_le_det_of_quadratic_lower P (fun a c => by rw [hP, hP]; exact h.symm _ _ _)
        hlam.le fun x => ?_
      have hv : ‖b.repr.symm x‖ = ‖x‖ := b.repr.symm.norm_map x
      have hq := hell (e w) hw (b.repr.symm x)
      calc lam * ‖x‖ ^ 2 = lam * ‖b.repr.symm x‖ ^ 2 := by rw [hv]
        _ ≤ h.inner (Φ (e w)) (D (b.repr.symm x)) (D (b.repr.symm x)) := hq
        _ = _ := ?_
      rw [← b.sum_repr_symm x]
      refine (bilin_sum_sum (V := EuclideanSpace ℝ (Fin d)) (W := E) (h.inner (Φ (e w))) D b
        fun a => x a).trans ?_
      simp only [hP]
      rfl
    rw [paramDensity_apply, Real.le_sqrt' (pow_pos (Real.sqrt_pos.mpr hlam) d), ← pow_mul,
      mul_comm, pow_mul, Real.sq_sqrt hlam.le]
    exact hdet
  -- the area inequality
  have key := lintegral_paramDensity_mul_le_lintegral_image (I := 𝓘(ℝ, E)) h hUo hBm hBU
    (hFs.of_le (by simp)) hinjF f
  have hchg : ∫⁻ w in B, f (Φ (e w)) ∂modelHaar (E := E) = ∫⁻ z in K, f (Φ z) :=
    hmp.setLIntegral_comp_preimage_emb hemb (fun z => f (Φ z)) K
  rw [← hFB, ← hchg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' hBm fun w hw => ?_) key
  gcongr
  exact hdens w hw

/-! ## The scalar curvature child, localized

`ChartScalarUniformlySmoothStatement E` is false as frozen: its conclusion asks that, for all
large `i`, `(σ, z) ↦ R_{gᵢ(sᵢ + σ)}(Φᵢ z)` be smooth on the whole window `(-η, η) × U`, but
the hypotheses force `Φᵢ` to be an immersion only on each compact subset of `U` for `i`
large depending on that subset, and impose no time regularity on `gᵢ` off the image of the
immersed part. (Counterexample sketch: `d = 2`, `Mᵢ = S²`, `U = ℝ²`, `Φᵢ` equal to inverse
stereographic projection on the ball of radius `i`, and mapping a far disc `Wᵢ` onto a
segment `{x₂ = 0}` through `pᵢ` in a chart; `gᵢ(t) = g₀ + |t| β x₂² dx₁²` near `pᵢ`. Then
`Φᵢ^* gᵢ(t) = Φᵢ^* g₀` everywhere, so every hypothesis holds, while
`R_{gᵢ(t)}(pᵢ) = R₀(pᵢ) - 2|t| + O(t²)` is not differentiable at `t = 0`.)

The sibling below restricts the conclusion to an open `U'` inside a compact `K ⊆ U`; there
`Φᵢ` is eventually an immersion on all of `U'` (ellipticity on `{0} × K`, and immersion is
time independent), so `R ∘ Φᵢ` is the scalar-curvature jet expression of the pulled back
coefficients. -/

/-- **Sibling (scalar curvature through the charts, on relatively compact subsets).** -/
def ChartScalarUniformlySmoothLocalStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (η : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U U' K : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → 0 < η → IsOpen U' → IsCompact K → U' ⊆ K → K ⊆ U →
    (∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i => chartMetricFamily (g i) (s i) (Φ i)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (p.1, p.2, v, v)) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U')
      (fun i p => metricScalarAt (g i (s i + p.1)) (Φ i p.2))

end RicciFlow.Analysis.Heat.ParabolicInterior
