/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialFrequency
import RicciFlow.VolumeDichotomy.WeylFourierInversion

/-! # Local smooth representatives for the smooth-potential parabolic equation -/

noncomputable section
open Set Filter Function MeasureTheory FourierTransform
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

omit [FiniteDimensional ℝ E] in
private theorem split_covector (l : X →L[ℝ] ℝ) :
    phase 1 (l (1,0)) (l.comp (ContinuousLinearMap.inr ℝ ℝ E)) = l := by
  apply ContinuousLinearMap.ext
  intro z
  have he : z = z.1 • ((1,0) : X) + ((0,z.2) : X) := by ext <;> simp
  calc _ = z.1*l (1,0) + l (0,z.2) := by simp [phase, mul_comm]
       _ = l (z.1 • ((1,0) : X) + (0,z.2)) := by rw [map_add, map_smul]; rfl
       _ = l z := congrArg l he.symm

omit [FiniteDimensional ℝ E] in
private theorem norm_covector_le (l : X →L[ℝ] ℝ) :
    ‖l‖ ≤ |l (1,0)| + ‖l.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ := by
  let ξ := l.comp (ContinuousLinearMap.inr ℝ ℝ E)
  apply l.opNorm_le_bound (by positivity)
  intro z
  have he := DFunLike.congr_fun (split_covector l) z
  change _ ≤ (|l (1,0)|+‖ξ‖)*‖z‖
  calc
    ‖l z‖ = ‖l (1,0)*z.1 + ξ z.2‖ := by rw [← he]; simp [phase,ξ]
    _ ≤ ‖l (1,0)*z.1‖ + ‖ξ z.2‖ := norm_add_le _ _
    _ ≤ (|l (1,0)|+‖ξ‖)*‖z‖ := by
      rw [norm_mul, Real.norm_eq_abs (l (1,0)),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) (abs_nonneg _))
        ((ξ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _)))

/-- Localization and Fourier inversion are independent of the particular
lower-order terms that produced the compact-test decay. -/
theorem smooth_local_representative_of_covector_decay {Ω : Set X} (hΩ : IsOpen Ω)
    {u : X → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (decay : ∀ {K : Set X}, IsCompact K → K ⊆ Ω → ∀ {χ : X → ℂ},
      ContDiff ℝ ∞ χ → tsupport χ ⊆ K → ∀ n : ℕ, ∃ C : ℝ,
        ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ), (1 + |τ| + ‖ξ‖) ^ n *
          ‖∫ z in K, (u z : ℂ) * (wave (phase 1 τ ξ) z * χ z) ∂μ‖ ≤ C)
    (z : X) (hz : z ∈ Ω) :
    ∃ (W : Set X) (w : X → ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ u =ᵐ[(μ).restrict W] w := by
  obtain ⟨χ,hsub,hcomp,hχ,_,hχz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hΩ.mem_nhds hz)
  let K := tsupport χ
  let b := fun y => (χ y : ℂ)
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp hχ
  have hbK : tsupport b ⊆ K := tsupport_comp_subset (g := Complex.ofReal) (by simp) _
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  let e : X ≃L[ℝ] V := toEuclidean (E := X)
  let ν := Measure.map e μ
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hemeas : MeasurableEmbedding (e : X → V) := e.toHomeomorph.measurableEmbedding
  let c : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure V) ν
  have hv : (volume : Measure V) = (c : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul _ _
  let f := fun v : V => (u (e.symm v) : ℂ) * b (e.symm v)
  have hi : Integrable f ν := hemeas.integrable_map_iff.mpr (by
    change Integrable (fun x => (u (e.symm (e x)) : ℂ) * b (e.symm (e x))) μ
    simpa only [e.symm_apply_apply] using
      integrable_test hcomp hsub hu hb.continuous.continuousOn hbK)
  have hF : Integrable f := hv ▸ hi.smul_measure ENNReal.coe_ne_top
  have hdec (k : ℕ) : ∃ C : ℝ, ∀ v : V, (1+‖v‖) ^ k * ‖𝓕 f v‖ ≤ C := by
    obtain ⟨D,hd⟩ := decay hcomp hsub hb hbK k
    let G := 1+‖e.symm.toContinuousLinearMap‖
    refine ⟨G ^ k*(c:ℝ)*D, ?_⟩
    intro v
    let l : X →L[ℝ] ℝ := (2*Real.pi) • (innerSL ℝ v).comp e.toContinuousLinearMap
    let τ := l (1,0)
    let ξ := l.comp (ContinuousLinearMap.inr ℝ ℝ E)
    have he : l.comp e.symm.toContinuousLinearMap = (2*Real.pi) • innerSL ℝ v := by
      ext x; simp [l]
    have hn : ‖v‖ ≤ (|τ|+‖ξ‖)*‖e.symm.toContinuousLinearMap‖ := by
      have hle := l.opNorm_comp_le e.symm.toContinuousLinearMap
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), innerSL_apply_norm] at hle
      have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
      exact (le_mul_of_one_le_left (norm_nonneg v) hπ).trans
        (hle.trans (mul_le_mul_of_nonneg_right (norm_covector_le _) (norm_nonneg _)))
    have hg : 1+‖v‖ ≤ G*(1+|τ|+‖ξ‖) := by
      dsimp [G]
      nlinarith [norm_nonneg e.symm.toContinuousLinearMap,abs_nonneg τ,norm_nonneg ξ]
    let test := fun x : X => (u x : ℂ)*(wave (phase 1 τ ξ) x*b x)
    have heq : 𝓕 f v = (c:ℝ) • (∫ x in K, test x ∂μ) := by
      rw [Real.fourier_eq', hv, integral_smul_measure]
      change (c:ℝ) • (∫ x, _ ∂(Measure.map e μ)) = _
      rw [hemeas.integral_map]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by dsimp [test]; rw [image_eq_zero_of_notMem_tsupport (fun hb => hy (hbK hb))];
                        ring)]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      have hx : phase 1 τ ξ x = 2*Real.pi*inner ℝ v (e x) := by
        change (phase 1 (l (1,0)) _) x = _
        rw [split_covector]; rfl
      dsimp only [test,wave,f]
      rw [hx, real_inner_comm v, e.symm_apply_apply]
      simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    rw [heq,norm_smul,Real.norm_eq_abs, abs_of_nonneg c.coe_nonneg]
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg k)
      (mul_nonneg c.coe_nonneg (norm_nonneg (∫ x in K, test x ∂μ)))
    apply hh.trans
    rw [mul_pow]
    calc
      _ = G ^ k*(c:ℝ)*((1+|τ|+‖ξ‖) ^ k * ‖∫ x in K, test x ∂μ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd τ ξ) (by dsimp [G]; positivity)
  obtain ⟨hreg,hae⟩ := smooth_representative_of_fourier_decay hF hdec
  let W := Ω ∩ {y | χ y ≠ 0}
  let ψ := fun y => (𝓕⁻ (𝓕 f) (e y)).re / χ y
  have hopen : IsOpen W := hΩ.inter (isOpen_ne_fun hχ.continuous continuous_const)
  refine ⟨W,ψ,hopen,⟨hz,by simp [hχz]⟩,inter_subset_left,?_,?_⟩
  · exact ((Complex.reCLM.contDiff.comp (hreg.comp e.contDiff)).contDiffOn).div hχ.contDiffOn
      (fun _ h => h.2)
  · have hfν := hae.filter_mono (Measure.absolutelyContinuous_isAddHaarMeasure ν volume).ae_le
    have hfμ := hemeas.ae_map_iff.mp hfν
    filter_upwards [ae_restrict_of_ae hfμ,ae_restrict_mem hopen.measurableSet] with y hy hyW
    dsimp only [ψ]
    apply (eq_div_iff hyW.2).2
    rw [← hy]
    simp [f,b]

/-- Smooth zeroth-order potentials preserve the local parabolic Weyl conclusion.
The existing zero-potential Weyl statement and proof remain unchanged. -/
theorem euclideanPotentialParabolicWeyl {Ω : Set X} (op : IsOpen Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (weak : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    (z : X) (hz : z ∈ Ω) :
    ∃ (W : Set X) (w : X → ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ u =ᵐ[(μ).restrict W] w :=
  smooth_local_representative_of_covector_decay op weak.1
    (fun {_K} compact sub {_χ} sχ support n => potential_decay_covectors op compact sub
      sA sB sc pos weak sχ support n) z hz

end RicciFlow.VolumeDichotomy.Closing
