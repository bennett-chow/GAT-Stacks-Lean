/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCorrectedEnergy
import HarmonicMaps.Analysis.Calculus.RadialEnergyDrop

/-! # Quantitative intrinsic radial energy drops

The actual radial mass is monotone by integrability on compact normal balls.
The scalar absolutely-continuous comparison gives both quantitative drop bounds.

Source: Chow--Jiang--Naber, Chapter4, `l:regularized_energy:curved_drops`
and `e:regularized_energy:curved_uniform_budget`, V155. These APIs use global
intrinsic H1 witnesses; identification for maps defined only on the original
source ball is a separate obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

omit [I.Boundaryless] in
/-- The integral of the squared derivative along the gradient of half the
squared distance, on the actual metric ball. -/
def intrinsicRadialEnergy
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (r : ℝ) : ℝ :=
  ∫ x in riemannianBallOf g p r,
    ∑ a, (mvfderiv I (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      x ((hu a).weakGrad x)) ^ 2 ∂riemannianVolumeMeasure I M g

omit [I.Boundaryless] in
/-- The radial mass is nonnegative at every radius. -/
theorem intrinsicRadialEnergy_nonneg
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (r : ℝ) :
    0 ≤ intrinsicRadialEnergy hu p r :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- On a compact smooth squared-distance window, the actual radial mass is
nondecreasing. Stationarity is not needed. -/
theorem monotoneOn_intrinsicRadialEnergy
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) {R : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R)) :
    MonotoneOn (intrinsicRadialEnergy hu p) (Ioo 0 R) := by
  intro s hs r hr hsr
  have hrc : IsCompact (riemannianClosedBallOf g p r) :=
    hRc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p r)
      (riemannianClosedBallOf_mono g p hr.2.le)
  have hclosed : riemannianClosedBallOf g p r ⊆ riemannianBallOf g p R := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.1.trans hr.2)).mpr hr.2)
  have hopen : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hi := (integrableOn_sum_sq_mvfderiv_weakGrad hu hrc hopen hclosed hf).mono_set
    (show riemannianBallOf g p r ⊆ riemannianClosedBallOf g p r from
      fun x hx => (show riemannianEDistOf g p x ≤ ENNReal.ofReal r from hx.le))
  exact setIntegral_mono_set hi (Eventually.of_forall fun x =>
    Finset.sum_nonneg fun a _ => sq_nonneg _)
    (Eventually.of_forall fun x hx => riemannianBallOf_mono g p hsr hx)

/-- Both quantitative drop bounds hold for the actual intrinsic energy. The
upper estimate retains the explicit integrated curvature term. -/
theorem IsIntrinsicDomainStationary.correctedIntrinsicDirichletEnergy_drop_bounds
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {ρ K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p ρ))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p ρ))
    (heik : ∀ q ∈ riemannianBallOf g p ρ,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p ρ, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v)
    (hm : 0 < Module.finrank ℝ E) {s r B : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hrρ : r < ρ)
    (hB : correctedIntrinsicDirichletEnergy hu p K r ≤ B) :
    let m := (Module.finrank ℝ E : ℝ)
    let a := (m + 2) * K ^ 2
    Real.exp (a * s ^ 2 / 2) * (4 / m * (s ^ (-m) - r ^ (-m))) *
        intrinsicRadialEnergy hu p s ≤
      correctedIntrinsicDirichletEnergy hu p K r - correctedIntrinsicDirichletEnergy hu p K s ∧
    correctedIntrinsicDirichletEnergy hu p K r - correctedIntrinsicDirichletEnergy hu p K s ≤
      Real.exp (a * r ^ 2 / 2) * (4 / m * (s ^ (-m) - r ^ (-m))) *
        intrinsicRadialEnergy hu p r + a * B * (r ^ 2 - s ^ 2) := by
  have hsub : Icc s r ⊆ Ioo 0 ρ := fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hrρ⟩
  have hmono := h.monotoneOn_correctedIntrinsicDirichletEnergy p hRc hf heik herr
  have hD := h.ae_deriv_correctedIntrinsicDirichletEnergy_bounds p hRc hf heik herr
  apply radial_energy_drop_bounds_of_ae_deriv_bounds (by positivity) (by exact_mod_cast hm)
    hs hsr (absolutelyContinuousOnInterval_correctedIntrinsicDirichletEnergy hu p K
      hs (hs.trans_le hsr))
    (fun t _ => intrinsicRadialEnergy_nonneg hu p t)
    ((monotoneOn_intrinsicRadialEnergy hu p hRc hf).mono hsub)
    (fun t ht => (hmono (hsub ht) ⟨hs.trans_le hsr, hrρ⟩ ht.2).trans hB)
  filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Icc] with t ht htI
  exact ht (hsub htI).1 (hsub htI).2

/-- The actual corrected intrinsic energy has the book's adjacent-drop ratio,
with the curvature loss retained explicitly. -/
theorem IsIntrinsicDomainStationary.correctedIntrinsicDirichletEnergy_inner_drop_le_outer_drop
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {ρ K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p ρ))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p ρ))
    (heik : ∀ q ∈ riemannianBallOf g p ρ,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p ρ, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v)
    (hm : 0 < Module.finrank ℝ E) {s r R B : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hrR : r < R) (hRρ : R < ρ)
    (hB : correctedIntrinsicDirichletEnergy hu p K R ≤ B) :
    let m := (Module.finrank ℝ E : ℝ)
    correctedIntrinsicDirichletEnergy hu p K r - correctedIntrinsicDirichletEnergy hu p K s ≤
      (s ^ (-m) - r ^ (-m)) / (r ^ (-m) - R ^ (-m)) *
        (correctedIntrinsicDirichletEnergy hu p K R - correctedIntrinsicDirichletEnergy hu p K r) +
          ((m + 2) * K ^ 2) * B * (r ^ 2 - s ^ 2) := by
  have hsub : Icc s R ⊆ Ioo 0 ρ := fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hRρ⟩
  have hmono := h.monotoneOn_correctedIntrinsicDirichletEnergy p hRc hf heik herr
  have hD := h.ae_deriv_correctedIntrinsicDirichletEnergy_bounds p hRc hf heik herr
  apply adjacent_radial_energy_drops_of_ae_deriv_bounds (J := intrinsicRadialEnergy hu p)
    (by positivity) (by exact_mod_cast hm) hs hsr hrR
    (absolutelyContinuousOnInterval_correctedIntrinsicDirichletEnergy hu p K
      hs (hs.trans_le (hsr.trans hrR.le)))
    (fun t _ => intrinsicRadialEnergy_nonneg hu p t)
    ((monotoneOn_intrinsicRadialEnergy hu p hRc hf).mono hsub)
    (fun t ht => (hmono (hsub ht) ⟨hs.trans_le (hsr.trans hrR.le), hRρ⟩ ht.2).trans hB)
  filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Icc] with t ht htI
  exact ht (hsub htI).1 (hsub htI).2


/-- Below a stopping radius, the corrected energy loses at most the exact
fixed-factor drop and the explicit curvature error. -/
theorem IsIntrinsicDomainStationary.correctedIntrinsicDirichletEnergy_drop_below_stopping
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {ρ K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p ρ))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p ρ))
    (heik : ∀ q ∈ riemannianBallOf g p ρ,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p ρ, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v)
    (hm : 0 < Module.finrank ℝ E) {r T B η : ℝ}
    (hr : 0 < r) (hrT : 2 * r ≤ T) (hTρ : T < ρ)
    (hB : correctedIntrinsicDirichletEnergy hu p K T ≤ B)
    (hanchor : B - η ≤ correctedIntrinsicDirichletEnergy hu p K r) :
    let m := (Module.finrank ℝ E : ℝ)
    correctedIntrinsicDirichletEnergy hu p K T -
        correctedIntrinsicDirichletEnergy hu p K (r / 100) ≤
      (1 + ((100 : ℝ) ^ m - 1) / (1 - (2 : ℝ) ^ (-m))) * η +
        ((m + 2) * K ^ 2) * B * r ^ 2 * (1 - (1 / 10000 : ℝ)) := by
  let m := (Module.finrank ℝ E : ℝ)
  have hm' : 0 < m := by dsimp only [m]; exact_mod_cast hm
  have h2rρ : 2 * r < ρ := hrT.trans_lt hTρ
  have hmono := h.monotoneOn_correctedIntrinsicDirichletEnergy p hRc hf heik herr
  have h2rB : correctedIntrinsicDirichletEnergy hu p K (2 * r) ≤ B :=
    (hmono ⟨by positivity, h2rρ⟩ ⟨by linarith, hTρ⟩ hrT).trans hB
  have hd := h.correctedIntrinsicDirichletEnergy_inner_drop_le_outer_drop
    p hRc hf heik herr hm (s := r / 100) (r := r) (R := 2 * r)
    (by positivity) (by linarith) (by linarith) h2rρ h2rB
  have hden : 0 < 1 - (2 : ℝ) ^ (-m) := by
    have hh := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hm')
    simpa only [Real.one_rpow, sub_pos] using hh
  have hratio : ((r / 100) ^ (-m) - r ^ (-m)) / (r ^ (-m) - (2 * r) ^ (-m)) =
      ((100 : ℝ) ^ m - 1) / (1 - (2 : ℝ) ^ (-m)) := by
    rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 100),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100), div_inv_eq_mul]
    have hP : r ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hQ : (r ^ (-m) - (2 : ℝ) ^ (-m) * r ^ (-m)) ≠ 0 := by
      have he : r ^ (-m) - (2 : ℝ) ^ (-m) * r ^ (-m) =
          (1 - (2 : ℝ) ^ (-m)) * r ^ (-m) := by ring
      rw [he]
      exact mul_ne_zero hden.ne' hP
    field_simp [hQ, hden.ne']
  change _ ≤ _ at hd
  change correctedIntrinsicDirichletEnergy hu p K r -
      correctedIntrinsicDirichletEnergy hu p K (r / 100) ≤
    ((r / 100) ^ (-m) - r ^ (-m)) / (r ^ (-m) - (2 * r) ^ (-m)) *
      (correctedIntrinsicDirichletEnergy hu p K (2 * r) -
        correctedIntrinsicDirichletEnergy hu p K r) +
      ((m + 2) * K ^ 2) * B * (r ^ 2 - (r / 100) ^ 2) at hd
  rw [hratio] at hd
  have hnum : 0 ≤ (100 : ℝ) ^ m - 1 := by
    have hh := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 100) hm'.le
    linarith
  have hout : correctedIntrinsicDirichletEnergy hu p K (2 * r) -
      correctedIntrinsicDirichletEnergy hu p K r ≤ η := by linarith only [h2rB, hanchor]
  have hb := mul_le_mul_of_nonneg_left hout (div_nonneg hnum hden.le)
  dsimp only
  change correctedIntrinsicDirichletEnergy hu p K T -
      correctedIntrinsicDirichletEnergy hu p K (r / 100) ≤
    (1 + ((100 : ℝ) ^ m - 1) / (1 - (2 : ℝ) ^ (-m))) * η +
      ((m + 2) * K ^ 2) * B * r ^ 2 * (1 - (1 / 10000 : ℝ))
  nlinarith only [hd, hb, hB, hanchor]

/-- The corrected dyadic drop controls the normalized original radial energy. -/
theorem IsIntrinsicDomainStationary.scaled_intrinsicRadialEnergy_le_dyadic_drop
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {ρ K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p ρ))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p ρ))
    (heik : ∀ q ∈ riemannianBallOf g p ρ,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p ρ, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v)
    (hm : 0 < Module.finrank ℝ E) {r : ℝ}
    (hr : 0 < r) (hrρ : 2 * r < ρ) :
    let m := (Module.finrank ℝ E : ℝ)
    r ^ (-m) * intrinsicRadialEnergy hu p r ≤
      (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
        (correctedIntrinsicDirichletEnergy hu p K (2 * r) -
          correctedIntrinsicDirichletEnergy hu p K r) := by
  let m := (Module.finrank ℝ E : ℝ)
  have hm' : 0 < m := by dsimp only [m]; exact_mod_cast hm
  have hden : 0 < 1 - (2 : ℝ) ^ (-m) := by
    have hh := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hm')
    simpa only [Real.one_rpow, sub_pos] using hh
  have hd := (h.correctedIntrinsicDirichletEnergy_drop_bounds p hRc hf heik herr hm
    hr (by linarith : r ≤ 2 * r) hrρ (le_refl _)).1
  change Real.exp ((m + 2) * K ^ 2 * r ^ 2 / 2) *
    (4 / m * (r ^ (-m) - (2 * r) ^ (-m))) * intrinsicRadialEnergy hu p r ≤ _ at hd
  have hc : 0 < 4 / m * (1 - (2 : ℝ) ^ (-m)) :=
    mul_pos (div_pos (by norm_num) hm') hden
  have hp : 4 / m * (r ^ (-m) - (2 * r) ^ (-m)) =
      (4 / m * (1 - (2 : ℝ) ^ (-m))) * r ^ (-m) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    ring
  rw [hp, mul_assoc, mul_assoc] at hd
  have he : 1 ≤ Real.exp ((m + 2) * K ^ 2 * r ^ 2 / 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hn : 0 ≤ (4 / m * (1 - (2 : ℝ) ^ (-m))) *
      (r ^ (-m) * intrinsicRadialEnergy hu p r) :=
    mul_nonneg hc.le (mul_nonneg (Real.rpow_pos_of_pos hr _).le
      (intrinsicRadialEnergy_nonneg hu p r))
  have hb : (4 / m * (1 - (2 : ℝ) ^ (-m))) *
      (r ^ (-m) * intrinsicRadialEnergy hu p r) ≤
      correctedIntrinsicDirichletEnergy hu p K (2 * r) -
        correctedIntrinsicDirichletEnergy hu p K r := by
    apply le_trans _ hd
    simpa only [mul_assoc] using le_mul_of_one_le_left hn he
  have hq : r ^ (-m) * intrinsicRadialEnergy hu p r ≤
      (correctedIntrinsicDirichletEnergy hu p K (2 * r) -
        correctedIntrinsicDirichletEnergy hu p K r) /
          (4 / m * (1 - (2 : ℝ) ^ (-m))) :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb)
  change r ^ (-m) * intrinsicRadialEnergy hu p r ≤
    (m / (4 * (1 - (2 : ℝ) ^ (-m)))) * _
  convert hq using 1
  field_simp


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
