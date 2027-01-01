/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointvolume

/-! # Curvature of the adapted measure on the isomorphism open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Fix the Bott–Chern gauge in the metric of the local Cartier frame. Its curvature
uses the same positive squared norm C and the same gauge multiplier A as the volume. -/
def nativeDiscPointCurvature {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (χ : Form F Ω 2) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ i, ∀ p : Y, ∃ (R : M.Opens) (hp : m p ∈ R) (s : Γ(M, R)) (H : Y → ℝ),
      (∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) =
          Ideal.span {M.presheaf.germ R (m p) hp s}) ∧
      (¬ z i ⤳ m p → IsUnit (M.presheaf.germ R (m p) hp s)) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧
        ∀ hy : m y ∈ R, r y i = H y * ‖ε y (M.presheaf.germ R (m y) hy s)‖ ^ 2) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
    Set.InjOn k {i | z i ⤳ m p} ∧
    (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)}) ∧
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ hp : p ∈ Ω, let x : Ω := ⟨p, hp⟩
        let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
        let G := fun z => Real.log (A (R z)) - (1 / (ℓ : ℝ)) * Real.log (C (R z))
        ∀ u w : TangentSpace 𝓘(ℝ, F) x,
          χ x ![u, w] = 2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ * ((n.factorial : ℝ) * chartDensity h p y) =
            A y * (‖ε y a * b y ^ ℓ‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Recover the logarithmic physical gauge from the local Hermitian metric.
The Cartier coefficient is a holomorphic unit near each center in the isomorphism open. -/
def nativeDiscMarkingPointcurvatureContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    [T2Space Y] (n : ℕ) {δ : Type*} [Fintype δ]
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    ∀ (O : X.Opens) (χ : Form F Ω 2), Nonempty O → IsIso (p ∣_ O) →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U)) →
    (∀ y, y ∈ Ω ↔ ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)) →
    nativeDiscPointSections F m ε →
    nativeDiscPointCurvature p F h m ε n D₀ r α Ω W χ →
      nativeDiscPointVolume p F h m ε n D₀ r α Ω W ∧
      let L := fun x z => logDensityE (h.restrictOpen Ω) x z +
        Real.log (W ((extChartAt 𝓘(ℝ, F) x).symm z))
      ∀ (x : Ω) (u w : TangentSpace 𝓘(ℝ, F) x),
        χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, F) x x) u w

open private field_on_stalks transition_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private chart_normal unit_of_no_divisor quotient_ord from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
open private center_inter from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private single_log_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSectionLevi

section Regular

variable {M X : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
  {δ : Type*} [Finite δ]

private lemma coefficient_section (p : M ⟶ X)
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (D₀ : δ → M.Opens)
    (hD : ∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U))
    (z : δ → M) (hd : ∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ)
    (x : M) (hx : ∀ i, x ∈ D₀ i) (L : M.Opens) (hl : x ∈ L)
    (u : M.functionField) (hu : u ≠ 0)
    (ho : ∀ y ∈ L, Order.coheight y = 1 → (∀ i, y ≠ z i) → Scheme.ord (X := M) u y = 0) :
    ∃ (V : M.Opens) (_ : x ∈ V) (a : Γ(M, V)), IsUnit a ∧
      ∀ y, ∀ hy : y ∈ V, algebraMap (M.presheaf.stalk y) M.functionField
        (M.presheaf.germ V y hy a) = u := by
  have h : x ∈ (L ⊓ ⨅ i, D₀ i : M.Opens) := ⟨hl, center_inter D₀ hx⟩
  obtain ⟨V, hV, hv, hvw⟩ := exists_isAffineOpen_mem_and_subset h
  have : Nonempty V := ⟨⟨x, hv⟩⟩
  have hle : V ≤ L ⊓ ⨅ i, D₀ i := hvw
  have ha (y : M) (hy : y ∈ V) (i : δ) : y ∈ D₀ i :=
    (hle.trans (inf_le_right.trans (iInf_le D₀ i))) hy
  have : IsIntegrallyClosed Γ(M, V) := by
    apply chart_normal M V hV
    intro y hy
    obtain ⟨O, hyO, hi⟩ := (hD y).mp (ha y hy)
    have : IsIso (p.stalkMap y) := original_iso p O ⟨y, hyO⟩
    have := hnorm (p y)
    exact IsIntegrallyClosed.of_equiv (asIso (p.stalkMap y)).commRingCatIsoToRingEquiv
  have ho' (y : M) (hy : y ∈ V) (hc : Order.coheight y = 1) :
      Scheme.ord (X := M) u y = 0 := by
    apply ho y (hle hy).1 hc
    intro i hi
    have hh : y ∈ (D₀ i : Set M) := ha y hy i
    rw [(hd i).2, hi] at hh
    exact hh (subset_closure (Set.mem_singleton _))
  obtain ⟨a, hunit, he⟩ := unit_of_no_divisor hV u hu ho'
  exact ⟨V, hv, a, hunit, fun _ hy => (M.algebraMap_germ_eq_germToFunctionField hy a).trans he⟩

end Regular

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma levi_slots (f : F → ℝ) (x : F) (h : ContDiffAt ℝ 2 f x) (u w : F) :
    2 * modelDdc f x u w =
      nativeDiscLevi f x u + nativeDiscLevi f x (Complex.I • w) -
        nativeDiscLevi f x (u + Complex.I • w) := by
  have hs := h.isSymmSndFDerivAt (by simp)
  simp only [modelDdc, nativeDiscLevi, smul_add, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul, map_add, map_neg, _root_.add_apply, _root_.neg_apply]
  rw [hs (Complex.I • w) u, hs (Complex.I • u) w]
  ring

private lemma remove_log_unit (L G : F → ℝ) (v : F → ℂ) (x : F) (a b : ℝ)
    (hg : ContDiffAt ℝ 2 G x) (hv : ContDiffAt ℂ ∞ v x) (hn : v x ≠ 0)
    (hl : ∀ᶠ y in 𝓝 x, L y = G y + a * Real.log (‖v y‖ ^ 2) + b)
    (u w : F) : 2 * modelDdc L x u w = 2 * modelDdc G x u w := by
  let R := fun y => Real.log (‖v y‖ ^ 2)
  let P := fun y => G y + a * R y + b
  obtain ⟨hr, hz⟩ := single_log_zero v x hv hn
  obtain ⟨hp, he⟩ := native_disc_affine_levi G R x a b hg hr
  have hLP : L =ᶠ[𝓝 x] P := hl
  have hlev (d : F) : nativeDiscLevi P x d = nativeDiscLevi G x d := by
    rw [he d, show nativeDiscLevi R x d = 0 from hz d, mul_zero, add_zero]
  have hm : modelDdc L x u w = modelDdc P x u w := by
    unfold modelDdc
    have hd : fderiv ℝ L =ᶠ[𝓝 x] fderiv ℝ P := hLP.fderiv
    rw [hd.fderiv_eq]
  rw [hm, levi_slots P x hp, levi_slots G x hg, hlev, hlev, hlev]

private lemma chart_log (W d A C k q : ℝ) (v : ℂ) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 < C) (hk : 0 < k) (hv : v ≠ 0)
    (he : W * (k * d) = A * (‖v‖ ^ 2 / C) ^ q) :
    Real.log d + Real.log W = (Real.log A - q * Real.log C) +
      q * Real.log (‖v‖ ^ 2) + -Real.log k := by
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  have hb := div_pos hn hC
  rw [show W = _ from (eq_div_iff (mul_pos hk hd).ne').mpr he,
    Real.log_div (mul_pos hA (Real.rpow_pos_of_pos hb q)).ne' (mul_pos hk hd).ne',
    Real.log_mul hA.ne' (Real.rpow_pos_of_pos hb q).ne', Real.log_rpow hb,
    Real.log_div hn.ne' hC.ne', Real.log_mul hk.ne' hd.ne']
  ring

open DifferentialGeometry.Tensor.Coordinates

variable [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
  [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y]

private lemma frame_curvature (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (x : Ω)
    (n : ℕ) (q : ℝ) (A C : Y → ℝ) (v : Y → ℂ)
    (hw : ∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ v y ∧ v y ≠ 0 ∧
      ∀ hy : y ∈ Ω, W ⟨y, hy⟩ * ((n.factorial : ℝ) * chartDensity h x.val y) =
        A y * (‖v y‖ ^ 2 / C y) ^ q) :
    let L := fun z => logDensityE (h.restrictOpen Ω) x z +
      Real.log (W ((extChartAt 𝓘(ℝ, F) x).symm z))
    let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
    let G := fun z => Real.log (A (R z)) - q * Real.log (C (R z))
    ∀ u w : F, 2 * modelDdc L (extChartAt 𝓘(ℝ, F) x x) u w =
      2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w := by
  intro L R G u w
  let c := chartAt F x
  let a := c x
  have hx : x ∈ c.source := mem_chart_source F x
  have ht : a ∈ c.target := c.map_source hx
  have he : R a = x.val := congrArg Subtype.val (c.left_inv hx)
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) x
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas h₁ ht
  have hc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ R a :=
    (contMDiff_subtype_val (U := Ω) (c.symm a)).comp a h₂
  have hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ R a :=
    (contMDiff_subtype_val (U := Ω) (c.symm a)).comp a
      (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real h₁) ht)
  have hw' := hw.self_of_nhds
  rw [← he] at hw'
  obtain ⟨hA, hA', hC, hC', hv, hv', -⟩ := hw'
  have hg : ContDiffAt ℝ 2 G a := by
    have hu := (hA.comp a hr).contDiffAt.log hA'.ne'
    have hd := (hC.comp a hr).contDiffAt.log hC'.ne'
    exact (hu.sub (contDiffAt_const.mul hd)).of_le (by simp)
  apply remove_log_unit L G (v ∘ R) a q (-Real.log (n.factorial : ℝ)) hg
    (hv.comp a hc).contDiffAt hv'
  have hl : Tendsto R (𝓝 a) (𝓝 x.val) := he ▸ hr.continuousAt.tendsto
  filter_upwards [hl.eventually hw, hl.eventually ((chartAt F x.val).open_source.eventually_mem
    (mem_chart_source F x.val)), c.open_target.eventually_mem ht] with z hz hmem hz'
  obtain ⟨-, ha, -, hb, -, hvz, hval⟩ := hz
  have hd : 0 < chartDensity (h.restrictOpen Ω) x (c.symm z) :=
    chartDensity_pos _ _ (by
      simpa only [TangentBundle.trivializationAt_baseSet] using c.map_target hz')
  have hgram : chartGramMatrix (h.restrictOpen Ω) x (c.symm z) =
      chartGramMatrix h x.val (R z) := by
    ext i j
    exact Geometry.Riemannian.Geodesic.chartGram_open h Ω x (c.symm z) hmem i j
  have heq : chartDensity h x.val (R z) = chartDensity (h.restrictOpen Ω) x (c.symm z) := by
    unfold chartDensity
    rw [hgram]
  have hW := hval (c.symm z).property
  rw [heq] at hW
  exact chart_log _ _ _ _ _ _ _ hd ha hb (by positivity) hvz hW

/-- On the isomorphism open the exceptional terms have empty support. The resulting
unit and the local top frame supply one holomorphic numerator for the two-slot identity. -/
theorem native_disc_marking_pointcurvature : nativeDiscMarkingPointcurvatureContract := by
  intro M _ _ F _ _ _ Y _ _ _ h m ε _ n δ _ D₀ r α Ω W X _ p O χ hO hi hnorm hD hΩ hs hv
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, hr, H⟩ := hv
  constructor
  · refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, hr, ?_⟩
    intro e he
    obtain ⟨hdisc, hl⟩ := H e he
    refine ⟨hdisc, ?_⟩
    intro y
    obtain ⟨t, k, hgen, hk, hparam, L, f, j, A, C, b, hy, hj, hf, hK, -, hw⟩ := hl y
    exact ⟨t, k, hgen, hk, hparam, L, f, j, A, C, b, hy, hj, hf, hK, hw⟩
  intro L x u w
  obtain ⟨e, he⟩ := field_on_stalks p O hO hi
  obtain ⟨hdisc, hl⟩ := H e he
  obtain ⟨_, _, -, -, -, R, f, j, A, C, b, hx, hj, hf, hK, hχ, hw⟩ := hl x.val
  have hne := (map_ne_zero_iff e e.injective).mpr (hu j).2
  have ho (y : M) (hy : y ∈ (R ⊓ p ⁻¹ᵁ U j : M.Opens)) (hc : Order.coheight y = 1)
      (ha : ∀ i, y ≠ z i) : Scheme.ord (X := M) (f ^ ℓ / e (d j)) y = 0 := by
    apply quotient_ord f _ hf hne y ℓ
    obtain ⟨a, ha', heq⟩ := ht j (p y) hy.2
    rw [hK y hy.1 hc, transition_order p e he y hc _ _ (hu (p y)).2 a ha' heq]
    have hzero : ∑ i, Set.indicator {z i} (fun _ => α i) y = 0 := by
      apply Finset.sum_eq_zero
      exact fun i _ => Set.indicator_of_notMem (show y ∉ ({z i} : Set M) from ha i) _
    have hd' := hdisc y hc
    rw [hzero, mul_zero, add_zero] at hd'
    exact_mod_cast hd'
  have haway := (hD (m x.val)).mpr ((hΩ x.val).mp x.property)
  obtain ⟨V, hy, a, ha, heq⟩ := coefficient_section p hnorm D₀ hD z hd _ haway
    (R ⊓ p ⁻¹ᵁ U j) ⟨hx, hj⟩ _ (div_ne_zero (pow_ne_zero ℓ hf) hne) ho
  obtain ⟨v, -, hval⟩ := hs.1.2 V x.val hy
  refine (hχ x.property u w).trans (frame_curvature h Ω W x n (1 / (ℓ : ℝ)) A C
    (fun y => v y a * b y ^ ℓ) ?_ u w).symm
  filter_upwards [hw, hs.1.1.continuousAt (V.isOpen.mem_nhds hy)] with y h₁ h₂
  obtain ⟨hA, hA', hC, hC', hb, hb', hW⟩ := h₁
  have hv := hs.2 V y h₂ a (fun t => v t a) (Eventually.of_forall fun t ht => hval t ht a)
  have hn : v y a ≠ 0 := by
    rw [hval y h₂ a]
    exact ((ha.map (M.presheaf.germ V _ h₂).hom).map (ε y)).ne_zero
  refine ⟨hA, hA', hC, hC', hv.mul (hb.pow ℓ), mul_ne_zero hn (pow_ne_zero ℓ hb'), ?_⟩
  intro hy'
  rw [hval y h₂ a]
  exact hW hy' _ (heq _ h₂)

end DifferentialGeometry.PDE.RicciFlow
end
