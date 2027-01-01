/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeFamily
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration

/-! # The Gaussian mass of the cone chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5935 (the slice measures on the cone charts). We prove the frozen child
`CodimTwoConeChartMassStatementGen E n` of `CodimTwoConeFamily.lean`
(`codimTwoConeChartMassGen`), with no further children.

Proof. For small tolerance the time `Tᵢ - a` lies in the window, so the kernel is positive
there and equals `(4πa)^{-n/2} e^{-fᵢ}` (`CodimTwoBadRowGen.kernel_eq_mul_exp`). A linear
identification `e : E ≃ ℝ × ℝ^{n-1}` carries the model Haar measure to Lebesgue measure and
the model basis to an orthonormal basis of `ds² + |dy|²` (`exists_coneHalfModel_equiv`).
Eventually the chart images of `K` are disjoint and compact, and the area formula
(`lintegral_image_eq_lintegral_paramDensity_mul`) gives
`νᵢ(⋃_b ψᵢ_b K) = Σ_b ∫_{e⁻¹K} √det(Gram of ψᵢ_b ∘ e) · Kᵢ(ψᵢ_b ∘ e)`
(`CodimTwoBadRowGen.sliceMeasure_iUnion_image_eq`). By the `C⁰` convergence of the
potentials and of the pulled back metrics the integrand is within a factor `1 ± δ` of the
Gaussian density on `e⁻¹K`, uniformly, which gives the limit `#L · γ(K)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The model basis of `E` used by the area formula. -/
local notation "β" => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E

/-- A linear identification of `E` with the half-space model `ℝ × ℝ^k` that carries the
model Haar measure to Lebesgue measure and the model basis to an orthonormal basis of the
Euclidean metric `ds² + |dy|²`. -/
theorem exists_coneHalfModel_equiv {k : ℕ} (hk : Module.finrank ℝ E = k + 1) :
    ∃ e : E ≃L[ℝ] ConeHalfModel k,
      MeasurePreserving e (modelHaar (E := E)) volume ∧
      (∀ (z : ConeHalfModel k) (a b : Fin (Module.finrank ℝ E)),
        coneEuclideanMetricCoord k (z, e (β a), e (β b)) = (1 : Matrix _ _ ℝ) a b) ∧
      ∀ a : Fin (Module.finrank ℝ E), ‖e (β a)‖ ≤ 1 := by
  classical
  let V := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k))
  have hV : Module.finrank ℝ V = Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin k))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, hk, add_comm]
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let w : V ≃L[ℝ] ConeHalfModel k :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin k))
  let e : E ≃L[ℝ] ConeHalfModel k :=
    (toEuclidean (E := E)).trans (b.repr.symm.toContinuousLinearEquiv.trans w)
  have he (u : E) : e u = WithLp.ofLp (b.repr.symm (toEuclidean u)) := rfl
  have hinner (z : ConeHalfModel k) (u v : E) :
      coneEuclideanMetricCoord k (z, e u, e v) =
        inner ℝ (toEuclidean u) (toEuclidean v) := by
    rw [← b.repr.symm.inner_map_map, WithLp.prod_inner_apply]
    simp only [coneEuclideanMetricCoord, he, RCLike.inner_apply, conj_trivial]
    ring
  have hβ (a : Fin (Module.finrank ℝ E)) :
      toEuclidean (β a) = EuclideanSpace.single a (1 : ℝ) := by
    rw [DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨e, ?_, ?_, ?_⟩
  · have h1 : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
      ⟨(toEuclidean (E := E)).continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
    have h2 : MeasurePreserving (b.repr.symm) volume volume :=
      b.repr.symm.measurePreserving
    have h3 : MeasurePreserving (WithLp.ofLp : V → ℝ × EuclideanSpace ℝ (Fin k)) volume
        volume := WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin k))
    exact (h3.comp h2).comp h1
  · intro z a c
    rw [hinner, hβ, hβ, EuclideanSpace.inner_single_left, PiLp.single_apply,
      Matrix.one_apply]
    split_ifs <;> simp_all [eq_comm]
  · intro a
    have h := hinner 0 (β a) (β a)
    rw [hβ, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow] at h
    simp only [coneEuclideanMetricCoord] at h
    rw [real_inner_self_eq_norm_sq] at h
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg ‖(e (β a)).2‖]
    · nlinarith [sq_nonneg ((e (β a)).1), norm_nonneg (e (β a)).2]

/-! ## Elementary estimates -/

/-- Near the identity the determinant is near one. -/
theorem exists_abs_det_sub_one_le (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Matrix (Fin m) (Fin m) ℝ,
      (∀ a b, |P a b - (1 : Matrix (Fin m) (Fin m) ℝ) a b| ≤ ε) → |P.det - 1| ≤ η := by
  have hc : Continuous (fun P : Fin m → Fin m → ℝ => (Matrix.of P).det) :=
    Continuous.matrix_det (by exact continuous_id)
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hc
    (Matrix.of.symm (1 : Matrix (Fin m) (Fin m) ℝ)) η hη
  refine ⟨δ / 2, by positivity, fun P hP => ?_⟩
  have hd : dist (Matrix.of.symm P) (Matrix.of.symm (1 : Matrix (Fin m) (Fin m) ℝ)) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro a
    rw [dist_pi_lt_iff hδ]
    intro b
    rw [Real.dist_eq]
    have := hP a b
    simp only [Matrix.of_symm_apply]
    linarith
  have h2 := h _ hd
  simp only [Equiv.apply_symm_apply, Real.dist_eq, Matrix.det_one] at h2
  exact h2.le

/-- `|√x - 1| ≤ |x - 1|` for `x ≥ 0`. -/
theorem abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have h := Real.sq_sqrt hx
  have hs := Real.sqrt_nonneg x
  have heq : x - 1 = (√x - 1) * (√x + 1) := by linear_combination (-1 : ℝ) * h
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < √x + 1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

/-- Two-sided multiplicative bounds with arbitrarily small defect give convergence. -/
theorem tendsto_of_forall_mul_bounds {S : ℕ → ℝ≥0∞} {X : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ENNReal.ofReal (1 - δ) * X ≤ S i ∧ S i ≤ ENNReal.ofReal (1 + δ) * X) :
    Tendsto S atTop (𝓝 X) := by
  have hl (c : ℝ) : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + c * δ) * X) (𝓝[>] 0)
      (𝓝 X) := by
    have h1 : Tendsto (fun δ : ℝ => 1 + c * δ) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun δ : ℝ => 1 + c * δ) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hX)
    simpa using h2
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨δ, hδ, hδ0⟩ :=
      (((hl (-1)).eventually (lt_mem_nhds ha')).and self_mem_nhdsWithin).exists
    filter_upwards [h δ hδ0] with i hi
    refine hδ.trans_le ?_
    simpa [sub_eq_add_neg] using hi.1
  · intro a' ha'
    obtain ⟨δ, hδ, hδ0⟩ :=
      (((hl 1).eventually (gt_mem_nhds ha')).and self_mem_nhdsWithin).exists
    filter_upwards [h δ hδ0] with i hi
    refine hi.2.trans_lt ?_
    simpa using hδ

/-- Pointwise two-sided bounds for a product of two factors near one. -/
theorem ofReal_mul_bounds_of_near_one {δ J E₁ g₀ : ℝ} (hδ : 0 < δ) (hJ0 : 0 ≤ J)
    (hJ : |J - 1| ≤ min δ 1 / 3) (hE : |E₁ - 1| ≤ min δ 1 / 3) (hg : 0 ≤ g₀) :
    ENNReal.ofReal (1 - δ) * ENNReal.ofReal g₀ ≤
        ENNReal.ofReal J * ENNReal.ofReal (g₀ * E₁) ∧
      ENNReal.ofReal J * ENNReal.ofReal (g₀ * E₁) ≤
        ENNReal.ofReal (1 + δ) * ENNReal.ofReal g₀ := by
  set η := min δ 1 / 3 with hη
  have hη0 : 0 ≤ η := by positivity
  have hηδ : η ≤ δ / 3 := by rw [hη]; gcongr; exact min_le_left _ _
  have hη1 : η ≤ 1 / 3 := by rw [hη]; gcongr; exact min_le_right _ _
  rw [abs_le] at hJ hE
  have hE0 : 0 ≤ E₁ := by linarith
  have hlo : (1 - η) * (1 - η) ≤ J * E₁ :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hJ0
  have hhi : J * E₁ ≤ (1 + η) * (1 + η) :=
    mul_le_mul (by linarith) (by linarith) hE0 (by linarith)
  rw [← ENNReal.ofReal_mul' hg, ← ENNReal.ofReal_mul hJ0, ← ENNReal.ofReal_mul' hg]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have : 1 - δ ≤ J * E₁ := by nlinarith
    nlinarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have : J * E₁ ≤ 1 + δ := by nlinarith
    nlinarith

/-! ## The chart Gram matrix -/

/-- The Gram matrix of `ψ ∘ e` in the model basis is the pulled back metric of `ψ` on the
images of the basis vectors. -/
theorem paramGramMatrix_comp_equiv {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : E ≃L[ℝ] ConeHalfModel k) (ψ : ConeHalfModel k → M)
    (hψ : ContMDiffOn 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ∞ ψ {z | 0 < z.1}) {w : E}
    (hw : 0 < (e w).1) (a c : Fin (Module.finrank ℝ E)) :
    paramGramMatrix (I := 𝓘(ℝ, E)) g (fun w => ψ (e w)) w a c =
      coneChartMetricCoord g ψ (e w, e (β a), e (β c)) := by
  have hO : IsOpen {z : ConeHalfModel k | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hh : MDifferentiableAt 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ψ (e w) :=
    (hψ.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)
  have hem : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ConeHalfModel k) e w :=
    (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w => ψ (e w)) w =
      (mfderiv 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ψ (e w)).comp
        (e : E →L[ℝ] ConeHalfModel k) := by
    rw [show (fun w => ψ (e w)) = ψ ∘ e from rfl, mfderiv_comp w hh hem,
      mfderiv_eq_fderiv, e.fderiv]
    ext v
    rfl
  rw [paramGramMatrix_apply, hd]
  rfl

/-! ## The kernel at a positive time gap -/

section Row

variable {n : ℕ} {Y : ℝ}

private local instance (X : CodimTwoBadRowGen.{u} E n Y) : MeasurableSpace X.M := borel _
private local instance (X : CodimTwoBadRowGen.{u} E n Y) : BorelSpace X.M := ⟨rfl⟩

/-- The kernel is `(4πa)^{-n/2} e^{-f}`, written relative to any comparison value `V` of the
potential. -/
theorem CodimTwoBadRowGen.kernel_eq_mul_exp (Z : CodimTwoBadRowGen.{u} E n Y)
    (hE : Module.finrank ℝ E = n) {a : ℝ} (ha : 0 < a)
    (hwin : Icc (Z.T - a) Z.T ⊆ Z.D.carrier) (x : Z.M) (V : ℝ) :
    Z.K Z.p Z.T x (Z.T - a) = (4 * Real.pi * a) ^ (-(n : ℝ) / 2) * Real.exp (-V) *
      Real.exp (V - Z.potential (Z.T - a) x) := by
  have hK := Z.kernel (Z.T - a) Z.T (by linarith) hwin
  have hpos : 0 < Z.K Z.p Z.T x (Z.T - a) :=
    hK.positive (Z.T - a) Z.T le_rfl (by linarith) le_rfl Z.p x
  have h4 : 0 < 4 * Real.pi * a := by positivity
  have hp : Z.potential (Z.T - a) x = -Real.log (Z.K Z.p Z.T x (Z.T - a)) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * a) := by
    simp only [CodimTwoBadRowGen.potential, kernelPotential, hE, sub_sub_cancel]
  rw [hp, Real.rpow_def_of_pos h4, ← Real.exp_add, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_log hpos]
  congr 1
  ring

/-- The slice measure of the union of the chart images, by disjointness and the area
formula. -/
theorem CodimTwoBadRowGen.sliceMeasure_iUnion_image_eq (Z : CodimTwoBadRowGen.{u} E n Y)
    {a : ℝ} (ha : 0 < a) (hwin : Icc (Z.T - a) Z.T ⊆ Z.D.carrier) {L : Type} [Fintype L]
    {k : ℕ} (e : E ≃L[ℝ] ConeHalfModel k) (ψ : L → ConeHalfModel k → Z.M)
    (hsm : ∀ b, ContMDiffOn 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ∞ (ψ b) {z | 0 < z.1})
    {Kc : Set (ConeHalfModel k)} (hK : IsCompact Kc) (hKs : Kc ⊆ {z | 0 < z.1})
    (hinj : InjOn (fun w : L × ConeHalfModel k => ψ w.1 w.2) (univ ×ˢ Kc)) :
    Z.sliceMeasure (Z.T - a) (⋃ b, ψ b '' Kc) =
      ∑ b, ∫⁻ w in e ⁻¹' Kc,
        ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) (Z.S.base.metric (Z.T - a))
          (fun w => ψ b (e w)) w) * ENNReal.ofReal (Z.K Z.p Z.T (ψ b (e w)) (Z.T - a))
        ∂modelHaar (E := E) := by
  classical
  have hst : Z.T - a < Z.T := by linarith
  have hK' := Z.kernel (Z.T - a) Z.T hst hwin
  have hcont : Continuous fun y => Z.K Z.p Z.T y (Z.T - a) :=
    hK'.smooth.continuous_earlier le_rfl hst le_rfl Z.p
  have hmeas (b : L) : MeasurableSet (ψ b '' Kc) :=
    (hK.image_of_continuousOn ((hsm b).continuousOn.mono hKs)).isClosed.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun b => ψ b '' Kc) := by
    intro b c hbc
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    have := hinj (x₁ := (c, z')) (x₂ := (b, z)) ⟨mem_univ _, hz'⟩ ⟨mem_univ _, hz⟩ hzz
    exact hbc (congrArg Prod.fst this).symm
  have hO : IsOpen (e ⁻¹' {z : ConeHalfModel k | 0 < z.1}) :=
    (isOpen_lt continuous_const continuous_fst).preimage e.continuous
  rw [CodimTwoBadRowGen.sliceMeasure, conjugateKernelMeasure_of_lt _ _ hst,
    withDensity_apply _ (MeasurableSet.iUnion hmeas), lintegral_iUnion hmeas hdisj,
    tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  have himg : ψ b '' Kc = (fun w => ψ b (e w)) '' (e ⁻¹' Kc) := by
    rw [show (fun w => ψ b (e w)) = ψ b ∘ e from rfl, image_comp,
      e.surjective.image_preimage]
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun w => ψ b (e w))
      (e ⁻¹' {z : ConeHalfModel k | 0 < z.1}) :=
    ((hsm b).comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)).of_le (by simp)
  have hinjb : InjOn (fun w => ψ b (e w)) (e ⁻¹' Kc) := by
    intro w₁ hw₁ w₂ hw₂ h12
    have := hinj (x₁ := (b, e w₁)) (x₂ := (b, e w₂)) ⟨mem_univ _, hw₁⟩ ⟨mem_univ _, hw₂⟩ h12
    exact e.injective (congrArg Prod.snd this)
  rw [himg]
  exact lintegral_image_eq_lintegral_paramDensity_mul (I := 𝓘(ℝ, E))
    (Z.S.base.metric (Z.T - a)) hO (e.toHomeomorph.isCompact_preimage.mpr hK).measurableSet
    (preimage_mono hKs) hf hinjb _ hcont.measurable.ennreal_ofReal.aemeasurable

end Row

/-! ## The mass child -/

/-- **The Gaussian mass of the chart images (area formula).** At the time `Tᵢ - a`, inside
the window for small tolerance, the kernel is positive with density
`(4πa)^{-n/2} e^{-fᵢ}`; the chart images are disjoint and compact; the area formula
writes each slice mass as an integral over `K` whose integrand converges uniformly to the
Gaussian density. -/
theorem codimTwoConeChartMassGen (n : ℕ) : CodimTwoConeChartMassStatementGen.{u} E n := by
  intro hE Y Z htol W a ha L _ ψ hsm hinj hpot hmet Kc hK hKs
  classical
  have hn : 2 ≤ n := by
    by_contra h
    exact (Z 0).not_finrank_le_one hE (by omega)
  have hk : Module.finrank ℝ E = codimTwoSplitDim n + 1 := by
    simp only [codimTwoSplitDim]
    omega
  obtain ⟨e, he_mp, he_orth, he_norm⟩ := exists_coneHalfModel_equiv hk
  have ha0 : 0 < a := by linarith [ha.1]
  set B : Set E := e ⁻¹' Kc with hB
  have hBc : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hK
  set c : ℝ := (4 * Real.pi * a) ^ (-(n : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  set G : E → ℝ≥0∞ := fun w => ENNReal.ofReal (c *
    Real.exp (-W - ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a))) with hG
  set A : ℝ≥0∞ := ∫⁻ w in B, G w ∂modelHaar (E := E) with hA
  have hAeq : A = codimTwoConeGaussian n W a Kc := by
    rw [codimTwoConeGaussian, withDensity_apply _ hK.measurableSet, hA]
    exact he_mp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun z => ENNReal.ofReal ((4 * Real.pi * a) ^ (-(n : ℝ) / 2) *
        Real.exp (-W - (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)))) Kc
  have hAfin : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (b := ∫⁻ _ in B, ENNReal.ofReal (c * Real.exp (-W)) ∂modelHaar (E := E)) ?_ ?_
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBc.measure_lt_top.ne
    · refine setLIntegral_mono' hBc.measurableSet fun w _ => ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0.le
      have : 0 ≤ ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a) := by positivity
      linarith
  have hwin : ∀ᶠ i in atTop, Icc ((Z i).T - a) (Z i).T ⊆ (Z i).D.carrier := by
    filter_upwards [htol.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    refine (Icc_subset_Icc ?_ le_rfl).trans (Z i).window
    have h1 := (Z i).tolerance_mem.1
    have h2 : (1 / 2 : ℝ)⁻¹ ≤ (Z i).tolerance⁻¹ := inv_anti₀ h1 hi.le
    simp only [splittingStart, one_pow, mul_one]
    norm_num at h2
    linarith [ha.2]
  set S : ℕ → ℝ≥0∞ := fun i => ∑ b, ∫⁻ w in B,
    ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
      (fun w => ψ i b (e w)) w) *
      ENNReal.ofReal ((Z i).K (Z i).p (Z i).T (ψ i b (e w)) ((Z i).T - a))
    ∂modelHaar (E := E) with hSdef
  have hS : ∀ᶠ i in atTop,
      S i = (Z i).sliceMeasure ((Z i).T - a) (⋃ b, ψ i b '' Kc) := by
    filter_upwards [hwin, hinj Kc hK hKs] with i hw hi
    exact ((Z i).sliceMeasure_iUnion_image_eq ha0 hw e (ψ i) (hsm i) hK hKs hi).symm
  rw [← hAeq]
  refine (tendsto_of_forall_mul_bounds
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hAfin) ?_).congr' hS
  intro δ hδ
  set η : ℝ := min δ 1 / 3 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨εd, hεd, hdet⟩ := exists_abs_det_sub_one_le (Module.finrank ℝ E)
    (η := min η (1 / 2)) (by positivity)
  set εp : ℝ := min 1 (η / 2) with hεp
  have hεp0 : 0 < εp := by positivity
  have hP : ∀ b : L, ∀ᶠ i in atTop, ∀ z ∈ Kc,
      |(Z i).potential ((Z i).T - a) (ψ i b z) - (W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))| ≤
        εp := by
    intro b
    obtain ⟨k0, hk0⟩ := hpot b Kc hK hKs 0 εp hεp0
    refine eventually_atTop.2 ⟨k0, fun i hi z hz => ?_⟩
    have := hk0 i hi 0 le_rfl z hz
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  have hM : ∀ b : L, ∀ᶠ i in atTop, ∀ z ∈ Kc,
      ∀ v ∈ Metric.closedBall (0 : ConeHalfModel (codimTwoSplitDim n)) 1,
      ∀ v' ∈ Metric.closedBall (0 : ConeHalfModel (codimTwoSplitDim n)) 1,
      |coneChartMetricCoord ((Z i).S.base.metric ((Z i).T - a)) (ψ i b) (z, v, v') -
        coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, v')| ≤ εd := by
    intro b
    obtain ⟨k0, hk0⟩ := hmet b Kc hK hKs 0 εd hεd
    refine eventually_atTop.2 ⟨k0, fun i hi z hz v hv v' hv' => ?_⟩
    have := hk0 i hi 0 le_rfl (z, v, v') ⟨hz, hv, hv'⟩
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  filter_upwards [hwin, eventually_all.2 hP, eventually_all.2 hM] with i hwi hPi hMi
  -- the pointwise bounds
  have hpt : ∀ b : L, ∀ w ∈ B,
      ENNReal.ofReal (1 - δ) * G w ≤
        ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
          (fun w => ψ i b (e w)) w) *
          ENNReal.ofReal ((Z i).K (Z i).p (Z i).T (ψ i b (e w)) ((Z i).T - a)) ∧
      ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
          (fun w => ψ i b (e w)) w) *
          ENNReal.ofReal ((Z i).K (Z i).p (Z i).T (ψ i b (e w)) ((Z i).T - a)) ≤
        ENNReal.ofReal (1 + δ) * G w := by
    intro b w hw
    have hz : e w ∈ Kc := hw
    have hz1 : 0 < (e w).1 := hKs hz
    -- the Gram determinant
    have hgram : ∀ a' c',
        |paramGramMatrix (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
          (fun w => ψ i b (e w)) w a' c' - (1 : Matrix _ _ ℝ) a' c'| ≤ εd := by
      intro a' c'
      rw [paramGramMatrix_comp_equiv _ e (ψ i b) (hsm i b) hz1, ← he_orth (e w) a' c']
      exact hMi b (e w) hz _ (mem_closedBall_zero_iff.2 (he_norm a'))
        _ (mem_closedBall_zero_iff.2 (he_norm c'))
    have hd := hdet _ hgram
    have hd0 : 0 ≤ (paramGramMatrix (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
        (fun w => ψ i b (e w)) w).det := by
      have := (abs_le.mp (hd.trans (min_le_right _ _))).1
      linarith
    have hJ : |paramDensity (I := 𝓘(ℝ, E)) ((Z i).S.base.metric ((Z i).T - a))
        (fun w => ψ i b (e w)) w - 1| ≤ η := by
      rw [paramDensity_apply]
      exact (abs_sqrt_sub_one_le hd0).trans (hd.trans (min_le_left _ _))
    -- the kernel
    have hKv := (Z i).kernel_eq_mul_exp hE ha0 hwi (ψ i b (e w))
      (W + ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a))
    rw [neg_add', ← hc, mul_assoc] at hKv
    have hp := hPi b (e w) hz
    have hE₁ : |Real.exp (W + ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a) -
        (Z i).potential ((Z i).T - a) (ψ i b (e w))) - 1| ≤ η := by
      have h1 : |W + ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a) -
          (Z i).potential ((Z i).T - a) (ψ i b (e w))| ≤ εp := by
        rw [abs_sub_comm]
        exact hp
      refine (Real.abs_exp_sub_one_le (h1.trans (min_le_left _ _))).trans ?_
      have := h1.trans (min_le_right _ _)
      linarith
    rw [hKv]
    have := ofReal_mul_bounds_of_near_one hδ (Real.sqrt_nonneg _) hJ hE₁
      (g₀ := c * Real.exp (-W - ((e w).1 ^ 2 + ‖(e w).2‖ ^ 2) / (4 * a))) (by positivity)
    rw [mul_assoc] at this
    exact this
  have hsum (r : ℝ) : ENNReal.ofReal r * ((Fintype.card L : ℝ≥0∞) * A) =
      ∑ _b : L, ∫⁻ w in B, ENNReal.ofReal r * G w ∂modelHaar (E := E) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  constructor
  · rw [hsum]
    exact Finset.sum_le_sum fun b _ =>
      setLIntegral_mono' hBc.measurableSet fun w hw => (hpt b w hw).1
  · rw [hsum]
    exact Finset.sum_le_sum fun b _ =>
      setLIntegral_mono' hBc.measurableSet fun w hw => (hpt b w hw).2

end RicciFlow.Bamler.Structure
