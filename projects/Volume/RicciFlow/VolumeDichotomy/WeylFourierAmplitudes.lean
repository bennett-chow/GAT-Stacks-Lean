/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierTests
import RicciFlow.VolumeDichotomy.WeylFourierModulation

/-! # Uniform amplitudes for the parabolic Fourier estimates

At a nonzero normalized frequency, divide the amplitude by the principal symbol and use
the resulting oscillatory function as a test in the weak equation. The conjugation formula
expresses its original pairing as the scale times a new pairing. The new amplitude is
smooth even at scale zero. All iterates stay supported in the initial compact set, so
their joint continuity gives a bound uniform over the unit sphere of frequencies.
-/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "P" => ℝ × ℝ × (E →L[ℝ] ℝ)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

section Parameters
variable {T Z : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set T} {Ω : Set Z}

/-- Differentiation in the physical variables preserves smooth parameter dependence. -/
theorem dir_parameter_smooth {a : T → Z → ℂ} (hS : IsOpen S) (hΩ : IsOpen Ω)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (S ×ˢ Ω)) (v : Z) :
    ContDiffOn ℝ ∞ (fun p : T × Z => dir v (a p.1) p.2) (S ×ˢ Ω) := by
  apply (dir_smoothOn (hS.prod hΩ) ha (0,v)).congr
  rintro ⟨t,z⟩ hp
  have hd : DifferentiableAt ℝ (uncurry a) (t,z) :=
    (ha.contDiffAt ((hS.prod hΩ).mem_nhds hp)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp (f := fun x : Z => (t,x)) z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)
  exact DFunLike.congr_fun hh.fderiv v
end Parameters

/-- Parameters with a nonzero time-space frequency. The scale may vanish. -/
def freqDomain : Set P := {p | p.2 ≠ 0}

omit [FiniteDimensional ℝ E] in
private theorem freqDomain_open : IsOpen (freqDomain (E := E)) :=
  isClosed_singleton.isOpen_compl.preimage continuous_snd

/-- One integration by parts, with coefficients independent of inverse powers of the scale. -/
def amplitudeStep (A : X → Matrix Idx Idx ℝ) (β : X → Idx → ℝ) (a : P → X → ℂ)
    (θ : P) (z : X) : ℂ :=
  let b := fun y => a θ y / parabolicPrincipalSymbol (A y) θ.2.1 θ.2.2
  Neg.neg (transport θ.2.2 A β b z + (θ.1 : ℂ)*adjoint A β b z)

theorem amplitudeStep_smooth {Ω : Set X} (hΩ : IsOpen Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {a : P → X → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (freqDomain ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (uncurry (amplitudeStep A β a)) (freqDomain ×ˢ Ω) := by
  let S := freqDomain (E := E)
  let b := fun (θ : P) (z : X) => a θ z / parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2
  have hh (θ : P) (hθ : θ ∈ S) (z : X) (hz : z ∈ Ω) :
      parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2 ≠ 0 :=
    parabolicPrincipalSymbol_ne_zero (hp z hz) hθ
  have hcoef (i j : Idx) : ContDiffOn ℝ ∞ (fun p : P × X => A p.2 i j) (S ×ˢ Ω) :=
    (hA i j).comp contDiffOn_snd fun _ hx => hx.2
  have hdrift (i : Idx) : ContDiffOn ℝ ∞ (fun p : P × X => β p.2 i) (S ×ˢ Ω) :=
    (hβ i).comp contDiffOn_snd fun _ hx => hx.2
  have hb : ContDiffOn ℝ ∞ (uncurry b) (S ×ˢ Ω) := by
    have hs : ContDiffOn ℝ ∞ (fun p : P × X => parabolicPrincipalSymbol (A p.2)
        p.1.2.1 p.1.2.2) (S ×ˢ Ω) :=
      contDiffOn_parabolicPrincipalSymbol hcoef (by fun_prop) (by fun_prop)
    change ContDiffOn ℝ ∞ (fun x : P × X => a x.1 x.2 /
      parabolicPrincipalSymbol (A x.2) x.1.2.1 x.1.2.2) (freqDomain ×ˢ Ω)
    simpa only [S, uncurry_def, div_eq_mul_inv] using! ha.mul
      (hs.fun_inv (fun p hx => hh p.1 hx.1 p.2 hx.2))
  let F := fun i j (θ : P) (z : X) => (A z i j : ℂ) * b θ z
  let B := fun i (θ : P) (z : X) => (β z i : ℂ) * b θ z
  have hF (i j : Idx) : ContDiffOn ℝ ∞ (uncurry (F i j)) (S ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hcoef i j)).mul hb
  have hB (i : Idx) : ContDiffOn ℝ ∞ (uncurry (B i)) (S ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hdrift i)).mul hb
  have hu (i : Idx) : ContDiffOn ℝ ∞ (fun p : P × X => (p.1.2.2 (chartModelBasis E i) : ℂ))
      (S ×ˢ Ω) := Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((show ContDiffOn ℝ ∞ (fun p : P × X => p.1.2.2) _ by fun_prop).clm_apply contDiffOn_const)
  have hL : ContDiffOn ℝ ∞ (fun p : P × X => adjoint A β (b p.1) p.2) (S ×ˢ Ω) := by
    apply ContDiffOn.sub _ (dir_parameter_smooth freqDomain_open hΩ hb _)
    apply ContDiffOn.sub
    · exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        dir_parameter_smooth (a := fun θ => dir (0,chartModelBasis E i) (F i j θ))
          freqDomain_open hΩ
          (dir_parameter_smooth freqDomain_open hΩ (hF i j) (0,chartModelBasis E i))
          (0,chartModelBasis E j)).neg
    · exact ContDiffOn.sum fun i _ => dir_parameter_smooth freqDomain_open hΩ (hB i) _
  have hT : ContDiffOn ℝ ∞ (fun p : P × X => transport p.1.2.2 A β (b p.1) p.2) (S ×ˢ Ω) := by
    apply contDiffOn_const.mul
    apply ContDiffOn.add
    · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((hu i).mul (dir_parameter_smooth freqDomain_open hΩ (hF i j) _)).add
          ((hu j).mul (dir_parameter_smooth freqDomain_open hΩ (hF i j) _))
    · exact ContDiffOn.sum fun i _ =>
        ((hu i).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hdrift i))).mul hb
  exact (hT.add ((Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)).mul hL)).neg

theorem amplitudeStep_tsupport (A : X → Matrix Idx Idx ℝ) (β : X → Idx → ℝ) (a : P → X → ℂ)
    (θ : P) : tsupport (amplitudeStep A β a θ) ⊆ tsupport (a θ) := by
  let b := fun z => a θ z / parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2
  have hb : tsupport b ⊆ tsupport (a θ) := by
    simp only [b,div_eq_mul_inv]
    exact tsupport_mul_subset_left
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hall
  have hoff : z ∉ tsupport b := fun hh => hall (hb hh)
  have hd (v : X) (g : X → ℝ) : dir v (fun y => (g y : ℂ)*b y) z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hh => hoff (tsupport_mul_subset_right (dir_tsupport _ _ hh)))
  have hL := image_eq_zero_of_notMem_tsupport (fun hh => hoff (adjoint_tsupport A β b hh))
  have hT : transport θ.2.2 A β b z = 0 := by
    simp [transport, hd, image_eq_zero_of_notMem_tsupport hoff]
  exact hz (by change -(transport θ.2.2 A β b z + (θ.1 : ℂ)*adjoint A β b z) = 0; rw [hT,hL]; ring)

local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

/-- An iteration of the adjoint identity gains one factor of the small scale. The same
compact set and the original locally integrable solution are used on both sides. -/
theorem integral_amplitudeStep {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (hu : RegularityHormanderEuclideanEquation A β u Ω)
    {a : P → X → ℂ} (ha : ContDiffOn ℝ ∞ (uncurry a) (freqDomain ×ˢ Ω))
    (θ : P) (hθ : θ ∈ freqDomain) (hh : θ.1 ≠ 0) (hs : tsupport (a θ) ⊆ K) :
    let w := wave (phase θ.1 θ.2.1 θ.2.2)
    (∫ z in K, (u z : ℂ) * (w z * a θ z) ∂μ) =
      (θ.1 : ℂ) * ∫ z in K, (u z : ℂ) * (w z * amplitudeStep A β a θ z) ∂μ := by
  intro w
  let p := fun z => parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2
  let b := fun z => a θ z / p z
  have hne (z : X) (hz : z ∈ Ω) : p z ≠ 0 := parabolicPrincipalSymbol_ne_zero (hp z hz) hθ
  have slice {f : P → X → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (freqDomain ×ˢ Ω)) :
      ContDiffOn ℝ ∞ (f θ) Ω :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨hθ,hz⟩
  have hpcont : ContDiffOn ℝ ∞ p Ω :=
    contDiffOn_parabolicPrincipalSymbol hA contDiffOn_const contDiffOn_const
  have hb : ContDiffOn ℝ ∞ b Ω := by
    simpa only [b, div_eq_mul_inv] using (slice ha).mul (hpcont.fun_inv hne)
  have hbs : tsupport b ⊆ K := by
    simp only [b,div_eq_mul_inv]; exact tsupport_mul_subset_left.trans hs
  have htest : tsupport (fun y => w y * b y) ⊆ K := tsupport_mul_subset_right.trans hbs
  have hw := wave_smooth (phase θ.1 θ.2.1 θ.2.2)
  have hzero := integral_adjoint_eq_zero hΩ hA hβ hu
    ((hw.contDiffOn.mul hb).contDiff_of_tsupport_subset hΩ (htest.trans hKΩ))
    (hK.of_isClosed_subset (isClosed_tsupport _) htest) (htest.trans hKΩ)
  let T := adjoint A β (fun y => w y*b y)
  have hTs : tsupport T ⊆ K := (adjoint_tsupport _ _ _).trans htest
  have vanish (z : X) (hz : z ∉ K) : (u z : ℂ)*T z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (hTs ht)), mul_zero]
  have hzeroK : (∫ z in K, (u z : ℂ)*T z ∂μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero vanish]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => vanish z (fun hk => hz (hKΩ hk)))] at hzero
    exact hzero
  let n := amplitudeStep A β a θ
  have hsum : (∫ z in K, (u z : ℂ)*(w z*a θ z) - (θ.1 : ℂ)*((u z : ℂ)*(w z*n z)) ∂μ) = 0 := by
    calc
      _ = ∫ z in K, (θ.1 : ℂ)^2*((u z : ℂ)*T z) ∂μ := by
        apply setIntegral_congr_fun hK.measurableSet
        intro z hz
        have hid := adjoint_wave hΩ (hKΩ hz) hA hβ hb θ.1 θ.2.1 hh θ.2.2
        change (θ.1 : ℂ)^2*T z = w z * (p z*b z + _ + _) at hid
        have he : p z*b z = a θ z := by dsimp only [b]; field_simp [hne z (hKΩ hz)]
        rw [he] at hid
        change _ - (θ.1 : ℂ)*((u z : ℂ)*(w z*(-(transport θ.2.2 A β b z +
          (θ.1 : ℂ)*adjoint A β b z)))) = _
        linear_combination -(u z : ℂ) * hid
      _ = 0 := by rw [integral_const_mul, hzeroK, mul_zero]
  have intg (g : X → ℂ) (hg : ContinuousOn g Ω) (hgs : tsupport g ⊆ K) :
      IntegrableOn (fun z => (u z : ℂ)*(w z*g z)) K μ :=
    (integrable_test hK hKΩ hu.1 ((hw.continuous.continuousOn.mul hg).mono hKΩ)
      (tsupport_mul_subset_right.trans hgs)).integrableOn
  have hi := intg n (slice (amplitudeStep_smooth hΩ hA hβ hp ha)).continuousOn
    ((amplitudeStep_tsupport A β a θ).trans hs)
  rw [integral_sub (intg _ (slice ha).continuousOn hs) (hi.const_mul _), integral_const_mul] at hsum
  exact sub_eq_zero.mp hsum

/-- For every order, the localized Fourier integral is uniformly bounded by that power
of the parabolic scale on all normalized time and space frequencies. -/
theorem decay_normalized {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (hu : RegularityHormanderEuclideanEquation A β u Ω)
    {χ : X → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ∈ Ioc (0:ℝ) 1 → ∀ τ : ℝ, ∀ ξ : E →L[ℝ] ℝ,
      ‖(τ,ξ)‖ = 1 →
      ‖∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * χ z) ∂μ‖ ≤ h^n*C := by
  let H : Set P := Icc (0:ℝ) 1 ×ˢ Metric.sphere 0 1
  have hHC : IsCompact H := isCompact_Icc.prod (isCompact_sphere _ _)
  have hHS : H ⊆ freqDomain := by
    intro θ hθ
    have hnorm : ‖θ.2‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hθ.2
    intro hz
    simp [hz] at hnorm
  let B : ℕ → P → X → ℂ := fun j => (amplitudeStep A β)^[j] (fun _ => χ)
  have hsuc (j : ℕ) : B (j+1) = amplitudeStep A β (B j) :=
    iterate_succ_apply' (amplitudeStep A β) j (fun _ => χ)
  have hdata : ∀ j, ContDiffOn ℝ ∞ (uncurry (B j)) (freqDomain ×ˢ Ω) ∧
      ∀ θ, tsupport (B j θ) ⊆ K := by
    intro j; induction j with
    | zero => exact ⟨hχ.comp_contDiffOn contDiffOn_snd,fun _ => hχK⟩
    | succ j ih =>
      rw [hsuc]; exact ⟨amplitudeStep_smooth hΩ hA hβ hp ih.1,
        fun θ => (amplitudeStep_tsupport A β _ θ).trans (ih.2 θ)⟩
  obtain ⟨D,hD⟩ := (hHC.prod hK).exists_bound_of_continuousOn
    ((hdata n).1.continuousOn.mono (prod_mono hHS hKΩ))
  let C := max D 0 * ∫ z in K, |u z| ∂μ
  refine ⟨C, mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro h hh τ ξ hnorm
  let θ : P := (h,τ,ξ)
  have hmem : θ ∈ H :=
    ⟨⟨hh.1.le,hh.2⟩,by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm⟩
  let pair := fun j => ∫ z in K, (u z : ℂ)*(wave (phase h τ ξ) z * B j θ z) ∂μ
  have idj (j : ℕ) : pair 0 = (h : ℂ)^j * pair j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hhj := integral_amplitudeStep hΩ hK hKΩ hA hβ hp hu (hdata j).1 θ
        (hHS hmem) hh.1.ne' ((hdata j).2 θ)
      change pair j = (h : ℂ) * _ at hhj
      rw [← hsuc] at hhj
      calc pair 0 = (h : ℂ)^j*(h*pair (j+1)) := by rw [← hhj]; exact ih
           _ = _ := by rw [pow_succ]; ring
  have hbound : ‖pair n‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ z in K, max D 0 * |u z| ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (((hu.1.integrableOn_compact_subset hKΩ hK).abs).const_mul _)
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wave, one_mul]
        rw [mul_comm (max D 0)]
        exact mul_le_mul_of_nonneg_left ((hD (θ,z) ⟨hmem,hz⟩).trans (le_max_left _ _))
          (abs_nonneg _)
      _ = C := integral_const_mul ..
  change ‖pair 0‖ ≤ _
  rw [idj n, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hh.1.le n)

end RicciFlow.VolumeDichotomy.ParabolicFourier
