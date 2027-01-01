import RicciFlow.VolumeDichotomy.GaussianMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scalar-band Gaussian calibration remainder

Source: the project notes, `bridge:calibration-remainder`.
Only actual sublevel mass estimates, measurability, and nonnegative potential
are inputs. The global polynomial weight is integrable by dyadic shells.
-/
noncomputable section
open Set MeasureTheory Function
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [MeasurableSpace X]

/-- A sublevel growth exponent strictly below p gives integrability of (1+f)^(-p). -/
theorem integrable_inverse_potential_of_sublevel_mass
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {p q C : ℝ} (hq : 0 ≤ q) (hpq : q < p) (hC : 0 < C)
    (hmass : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun _ : X => (1 : ℝ)) {x | f x ≤ t} μ ∧
        (∫ _x in {x | f x ≤ t}, (1 : ℝ) ∂μ) ≤ C * (1+t)^q) :
    Integrable (fun x => (1+f x)^(-p)) μ := by
  let s : ℕ → Set X := fun n => {x | (2:ℝ)^n ≤ 1+f x ∧ 1+f x < (2:ℝ)^(n+1)}
  let r : ℝ := 2^(q-p)
  let b : ℕ → ℝ := fun n => C * 2^q * r^n
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : Summable b := ((summable_geometric_of_lt_one hr0 hr1).mul_left (C*2^q))
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le measurable_const (measurable_const.add hf)).inter
      (measurableSet_lt (measurable_const.add hf) measurable_const)
  have hcover : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 1+f x by linarith [hf0 x])
      (by norm_num : (1:ℝ)<2)
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hw (n : ℕ) (x : X) (hx : x ∈ s n) : (1+f x)^(-p) ≤ ((2:ℝ)^n)^(-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
  have hinc (n : ℕ) : s n ⊆ {x | f x ≤ (2:ℝ)^(n+1)-1} := fun x hx => by
    change f x ≤ (2:ℝ)^(n+1)-1
    linarith [hx.2]
  have ht (n : ℕ) : 0 ≤ (2:ℝ)^(n+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hm (n : ℕ) := (hmass _ (ht n)).1.mono_set (hinc n)
  have hmeas : Measurable (fun x => (1+f x)^(-p)) :=
    (measurable_const.add hf).pow_const _
  have hlocal (n : ℕ) : IntegrableOn (fun x => (1+f x)^(-p)) (s n) μ := by
    apply ((hm n).const_mul (((2:ℝ)^n)^(-p))).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hs n)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hf0 x]) _)]
    simpa only [mul_one] using hw n x hx
  have hpow (n : ℕ) : ((2:ℝ)^n)^(-p) * ((2:ℝ)^(n+1))^q =
      2^q * r^n := by
    rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤2)]
    calc
      _ = 2^q * (((2:ℝ)^n)^(-p) * ((2:ℝ)^n)^q) := by ring
      _ = 2^q * ((2:ℝ)^n)^(q-p) := by
        rw [← Real.rpow_add (by positivity)]
        congr 2
        ring
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
          show (n:ℝ)*(q-p) = (q-p)*n by ring,
          Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have hbound (n : ℕ) : (∫ x in s n, (1+f x)^(-p) ∂μ) ≤ b n := by
    have hfirst : (∫ x in s n, (1+f x)^(-p) ∂μ) ≤
        ((2:ℝ)^n)^(-p) * (∫ _x in {x | f x ≤ (2:ℝ)^(n+1)-1}, (1:ℝ) ∂μ) := by
      calc
        _ ≤ ∫ _x in s n, ((2:ℝ)^n)^(-p) * (1:ℝ) ∂μ :=
          setIntegral_mono_of_nonneg
            (fun x _ => Real.rpow_nonneg (by linarith [hf0 x]) _)
            (fun x hx => by simpa using hw n x hx) ((hm n).const_mul _)
        _ = ((2:ℝ)^n)^(-p) * (∫ _x in s n, (1:ℝ) ∂μ) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (integral_mono_measure (Measure.restrict_mono (hinc n) le_rfl)
            (ae_of_all _ fun _ => zero_le_one) (hmass _ (ht n)).1) (by positivity)
    calc
      _ ≤ ((2:ℝ)^n)^(-p) * (C * (1+((2:ℝ)^(n+1)-1))^q) :=
        hfirst.trans (mul_le_mul_of_nonneg_left (hmass _ (ht n)).2 (by positivity))
      _ = b n := by
        rw [show 1+((2:ℝ)^(n+1)-1) = (2:ℝ)^(n+1) by ring]
        dsimp only [b]
        nlinarith [hpow n]
  have hnorm : Summable (fun n : ℕ => ∫ x in s n, ‖(1+f x)^(-p)‖ ∂μ) := by
    have hnonneg (x : X) : 0 ≤ (1+f x)^(-p) :=
      Real.rpow_nonneg (by linarith [hf0 x]) _
    simp_rw [Real.norm_of_nonneg (hnonneg _)]
    exact hb.of_nonneg_of_le (fun n => integral_nonneg fun x =>
      Real.rpow_nonneg (by linarith [hf0 x]) _) hbound
  have hh := integrableOn_iUnion_of_summable_integral_norm hlocal hnorm
  simpa only [hcover,IntegrableOn,Measure.restrict_univ] using hh

/-- The sublinear polynomial factor is absorbed by its Gaussian at scale T. -/
theorem sublinear_polynomial_mul_gaussian_le {u T a : ℝ}
    (hu : 0 ≤ u) (hT : 1 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1+u)^a * Real.exp (-u/T) ≤ T^a := by
  have hTpos : 0 < T := by linarith
  have hy : 0 ≤ u/T := div_nonneg hu hTpos.le
  have hbase : 1+u ≤ T*(1+u/T) := by nlinarith [div_mul_cancel₀ u hTpos.ne']
  have hpow : (1+u)^a ≤ T^a * (1+u/T) := by
    calc
      _ ≤ (T*(1+u/T))^a := Real.rpow_le_rpow (by positivity) hbase ha0
      _ = T^a * (1+u/T)^a := Real.mul_rpow hTpos.le (by positivity)
      _ ≤ T^a * (1+u/T)^1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1+u/T) ha1)
        (Real.rpow_nonneg hTpos.le _)
      _ = _ := by rw [Real.rpow_one]
  have hexp : 1+u/T ≤ Real.exp (u/T) := by
    simpa [add_comm] using Real.add_one_le_exp (u/T)
  calc
    _ ≤ T^a * Real.exp (u/T) * Real.exp (-u/T) :=
      mul_le_mul_of_nonneg_right
        (hpow.trans (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hTpos.le _)))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show u/T + -u/T = 0 by ring,Real.exp_zero,mul_one]

/-- Subcritical sublevel volume growth gives the sharper scalar Gaussian
calibration remainder, with the same constant for every T≥1. -/
theorem gaussian_calibration_remainder_of_sublevel_mass
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hgrowth : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun _ : X => (1:ℝ)) {x | f x ≤ t} μ ∧
        (∫ _x in {x | f x ≤ t}, (1:ℝ) ∂μ) ≤ C * (1+t)^(1+δ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => ((1+f x)^(-(1/2:ℝ))+T⁻¹) * gaussianWeight f T x) μ ∧
      (∫ x, ((1+f x)^(-(1/2:ℝ))+T⁻¹) * gaussianWeight f T x ∂μ) ≤
        D * (T^(1/2+ε)+T^ε) := by
  obtain ⟨C,hC,hmass⟩ := hgrowth (ε/2) (by linarith)
  have hw := integrable_inverse_potential_of_sublevel_mass μ f hf hf0
    (p := 1+ε) (q := 1+ε/2) (by linarith) (by linarith) hC hmass
  obtain ⟨C',hC',hmass'⟩ := hgrowth ε hε0
  obtain ⟨G,hG,hgauss⟩ := gaussian_moment_of_sublevel_moment μ f (fun _ => 1)
    hf hf0 (fun _ => zero_le_one) hε0 (by linarith) hC' hmass'
  let J := ∫ x, (1+f x)^(-(1+ε)) ∂μ
  let B := max 1 J
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B+G,by linarith,?_⟩
  intro T hT
  have hTpos : 0 < T := by linarith
  have hw0 (x : X) : 0 ≤ (1+f x)^(-(1+ε)) := Real.rpow_nonneg (by linarith [hf0 x]) _
  have heq (x : X) : (1+f x)^(-(1/2:ℝ)) * gaussianWeight f T x =
      (1+f x)^(-(1+ε)) * ((1+f x)^(1/2+ε) * gaussianWeight f T x) := by
    rw [← mul_assoc,← Real.rpow_add (by linarith [hf0 x] : 0 < 1+f x)]
    congr 2
    ring
  have hpoint (x : X) : (1+f x)^(-(1/2:ℝ)) * gaussianWeight f T x ≤
      T^(1/2+ε) * (1+f x)^(-(1+ε)) := by
    rw [heq]
    simpa only [gaussianWeight,mul_comm] using mul_le_mul_of_nonneg_left
      (sublinear_polynomial_mul_gaussian_le (hf0 x) hT
        (show 0 ≤ 1/2+ε by linarith) (show 1/2+ε ≤ 1 by linarith)) (hw0 x)
  have hfirst : Integrable (fun x => (1+f x)^(-(1/2:ℝ))*gaussianWeight f T x) μ := by
    have hgmeas : Measurable (gaussianWeight f T) := by unfold gaussianWeight; fun_prop
    have hmfirst : Measurable (fun x => (1+f x)^(-(1/2:ℝ))*gaussianWeight f T x) :=
      ((measurable_const.add hf).pow_const _).mul hgmeas
    apply (hw.const_mul (T^(1/2+ε))).mono' hmfirst.aestronglyMeasurable
    filter_upwards [] with x
    have hnonneg : 0 ≤ (1+f x)^(-(1/2:ℝ))*gaussianWeight f T x :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hf0 x]) _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    exact hpoint x
  have hfirstBound : (∫ x, (1+f x)^(-(1/2:ℝ))*gaussianWeight f T x ∂μ) ≤
      B*T^(1/2+ε) := by
    calc
      _ ≤ ∫ x, T^(1/2+ε)*(1+f x)^(-(1+ε)) ∂μ :=
        integral_mono hfirst (hw.const_mul _) hpoint
      _ = T^(1/2+ε)*J := integral_const_mul _ _
      _ ≤ _ := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_max_right 1 J)
          (Real.rpow_nonneg hTpos.le (1/2+ε))
  have hgaussT := hgauss T hT
  simp only [one_mul] at hgaussT
  have hsecond : Integrable (fun x => T⁻¹*gaussianWeight f T x) μ := hgaussT.1.const_mul _
  have hsecondBound : (∫ x, T⁻¹*gaussianWeight f T x ∂μ) ≤ G*T^ε := by
    rw [integral_const_mul]
    calc
      _ ≤ T⁻¹*(G*T^(1+ε)) := mul_le_mul_of_nonneg_left hgaussT.2 (inv_nonneg.mpr hTpos.le)
      _ = _ := by
        rw [Real.rpow_add hTpos,Real.rpow_one]
        field_simp
  have hfun : (fun x => ((1+f x)^(-(1/2:ℝ))+T⁻¹)*gaussianWeight f T x) =
      (fun x => (1+f x)^(-(1/2:ℝ))*gaussianWeight f T x+T⁻¹*gaussianWeight f T x) := by
    funext x
    ring
  rw [hfun]
  refine ⟨hfirst.add hsecond,?_⟩
  rw [integral_add hfirst hsecond]
  have hcross1 := mul_nonneg hB.le (Real.rpow_nonneg hTpos.le ε)
  have hcross2 := mul_nonneg hG.le (Real.rpow_nonneg hTpos.le (1/2+ε))
  nlinarith

end RicciFlow.VolumeDichotomy

