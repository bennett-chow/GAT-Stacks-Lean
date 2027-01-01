/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtrace

/-! # The supplied flow in the prescribed affine representative -/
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

open DifferentialGeometry.Geometry.Curvature

/-- The metric, scalar potential and velocity in a given affine representative.
All statements use the physical clock. The bounds hold on proper slabs. -/
def nativeDiscPointAffine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (T : ℝ) (A χ : Form F Ω 2) (W : Ω → ℝ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω)
    (f ν : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) ∧
  ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
    ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x / W x)

/-- The original Cartier presentation is enough for the logarithmic change
at every point. The transformed potential gives exactly the original metric. -/
def nativeDiscMarkingPointaffineContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U)) →
    let Ω := nativeDiscPointDomain p m
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
    ∀ (T : ℝ) (A χ : Form F Ω 2) (W : Ω → ℝ)
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω)
      (f ν : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯),
      nativeDiscPointCanonical p F h m ε n D₀ α Ω W χ →
      nativeDiscPointAffine h Ω T A χ W g f ν →
      (∀ x, 0 < W x) ∧
      ∀ a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯, ∃ u v : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯,
        (∀ t x, u t x = f t x - a x.val - t * b x.val) ∧
        (∀ t x, v t x = ν t x - b x.val) ∧
        nativeDiscPointAffine h Ω T (A + nativeDiscPointShift Ω a)
          (χ + nativeDiscPointShift Ω b) (fun x => Real.exp (b x.val / 2) * W x) g u v

open private field_on_stalks transition_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private quotient_ord from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
open private coefficient_section from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma actual_weight_pos {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X)
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hD : ∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U))
    (W : nativeDiscPointDomain p m → ℝ) (χ : Form F (nativeDiscPointDomain p m) 2)
    (hcan : nativeDiscPointCanonical p F h m ε n D₀ α (nativeDiscPointDomain p m) W χ)
    (x : nativeDiscPointDomain p m) : 0 < W x := by
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := hcan
  obtain ⟨O, hxO, hi⟩ : ∃ O : X.Opens, p (m x.val) ∈ O ∧ IsIso (p ∣_ O) :=
    interior_subset (s := {y | ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)}) x.property
  have hO : Nonempty O := ⟨⟨_, hxO⟩⟩
  obtain ⟨e, he⟩ := field_on_stalks p O hO hi
  obtain ⟨hdisc, hl⟩ := H e he
  obtain ⟨_, _, -, -, -, R, f, j, A, C, b, hx, hj, hf, hK, -, hw⟩ := hl x.val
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
  have haway := (hD (m x.val)).mpr ⟨O, hxO, hi⟩
  obtain ⟨V, hy, a, ha, heq⟩ := coefficient_section p hnorm D₀ hD z hd _ haway
    (R ⊓ p ⁻¹ᵁ U j) ⟨hx, hj⟩ _ (div_ne_zero (pow_ne_zero ℓ hf) hne) ho
  obtain ⟨-, ha', -, hc, -, hb, hval⟩ := hw.self_of_nhds
  let s := M.presheaf.germ V (m x.val) hy a
  have hn : ε x.val s ≠ 0 :=
    ((ha.map (M.presheaf.germ V _ hy).hom).map (ε x.val)).ne_zero
  have hwpos : 0 < W x * ((n.factorial : ℝ) * chartDensity h x.val x.val) := by
    rw [hval x.property s (heq _ hy)]
    exact mul_pos ha' (Real.rpow_pos_of_pos (div_pos (pow_pos (norm_pos_iff.mpr
      (mul_ne_zero hn (pow_ne_zero ℓ hb))) _) hc) _)
  have hdens : 0 < chartDensity h x.val x.val :=
    chartDensity_pos h x.val (by
      simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x.val)
  exact pos_of_mul_pos_left hwpos (mul_nonneg (by positivity) hdens.le)

local notation "II" => 𝓘(ℝ, F)

private lemma change_form (Ω : TopologicalSpace.Opens Y)
    (a b : C^∞⟮II, Y; ℝ⟯) (t : ℝ) (f u : C^∞⟮II, Ω; ℝ⟯)
    (hu : ∀ x, u x = f x - a x.val - t * b x.val) (A χ : Form F Ω 2) :
    A + t • χ + manifoldDdc J f f.contMDiff =
      A + nativeDiscPointShift Ω a + t • (χ + nativeDiscPointShift Ω b) +
        manifoldDdc J u u.contMDiff := by
  let G := fun x : Ω => a x.val
  let S := fun x : Ω => b x.val
  have ha : ContMDiff II 𝓘(ℝ) ∞ G := a.contMDiff.comp contMDiff_subtype_val
  have hb : ContMDiff II 𝓘(ℝ) ∞ S := b.contMDiff.comp contMDiff_subtype_val
  have ht : ContMDiff II 𝓘(ℝ) ∞ (t • S) := contMDiff_const.mul hb
  have h (g : Ω → ℝ) (hg : ContMDiff II 𝓘(ℝ) ∞ g) (he : g = f) :
      manifoldDdc J f f.contMDiff = manifoldDdc J g hg := by
    subst g
    rfl
  have he : (fun x => u x) + G + t • S = (f : Ω → ℝ) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, S, G, hu]
    ring
  rw [h _ ((u.contMDiff.add ha).add ht) he, manifoldDdc_add J (u.contMDiff.add ha) ht,
    manifoldDdc_add J u.contMDiff ha, manifoldDdc_smul J t hb, smul_add]
  unfold nativeDiscPointShift
  dsimp [G, S]
  abel

private lemma shifted_speed (d W a v : ℝ) (hd : 0 < d) (hw : 0 < W)
    (hv : v = 2 * Real.log (d / W)) :
    v - a = 2 * Real.log (d / (Real.exp (a / 2) * W)) := by
  rw [hv, Real.log_div hd.ne' hw.ne',
    Real.log_div hd.ne' (mul_pos (Real.exp_pos _) hw).ne',
    Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp]
  ring

private lemma affine_transport [T2Space Y] [CompactSpace Y]
    (h : SmoothRiemannianMetric II Y) (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (T : ℝ) (A χ : Form F Ω 2) (W : Ω → ℝ)
    (g : ℝ → SmoothRiemannianMetric II Ω)
    (f ν : ℝ → C^∞⟮II, Ω; ℝ⟯)
    (hw : ∀ x, 0 < W x) (H : nativeDiscPointAffine h Ω T A χ W g f ν)
    (a b : C^∞⟮II, Y; ℝ⟯) :
    ∃ u v : ℝ → C^∞⟮II, Ω; ℝ⟯,
      (∀ t x, u t x = f t x - a x.val - t * b x.val) ∧
      (∀ t x, v t x = ν t x - b x.val) ∧
      nativeDiscPointAffine h Ω T (A + nativeDiscPointShift Ω a)
        (χ + nativeDiscPointShift Ω b) (fun x => Real.exp (b x.val / 2) * W x) g u v := by
  have ha : ContMDiff II 𝓘(ℝ) ∞ (fun x : Ω => a x.val) := a.contMDiff.comp contMDiff_subtype_val
  have hb : ContMDiff II 𝓘(ℝ) ∞ (fun x : Ω => b x.val) := b.contMDiff.comp contMDiff_subtype_val
  let u := fun t => (⟨fun x : Ω => f t x - a x.val - t * b x.val,
    ((f t).contMDiff.sub ha).sub (contMDiff_const.mul hb)⟩ : C^∞⟮II, Ω; ℝ⟯)
  let v := fun t => (⟨fun x : Ω => ν t x - b x.val,
    (ν t).contMDiff.sub hb⟩ : C^∞⟮II, Ω; ℝ⟯)
  obtain ⟨hf, hd, hc, hg⟩ := H
  refine ⟨u, v, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact (hf.sub (ha.comp contMDiff_snd).contMDiffOn).sub
      (contMDiff_fst.mul (hb.comp contMDiff_snd)).contMDiffOn
  · intro t ht x
    have he := ((hd t ht x).sub_const (a x.val)).sub ((hasDerivAt_id' t).mul_const (b x.val))
    rw [one_mul] at he
    exact he
  · intro s r hs hsr hr
    obtain ⟨C, hC⟩ := hc s r hs hsr hr
    obtain ⟨D, hD⟩ :=
      isCompact_univ.exists_bound_of_continuousOn a.contMDiff.continuous.continuousOn
    obtain ⟨B, hB⟩ :=
      isCompact_univ.exists_bound_of_continuousOn b.contMDiff.continuous.continuousOn
    refine ⟨C + D + r * B, ?_⟩
    intro t ht x
    have h₁ := hD x.val (mem_univ _)
    have h₂ := hB x.val (mem_univ _)
    rw [Real.norm_eq_abs] at h₁ h₂
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hC t ht x) h₁)) ?_)
    rw [abs_mul, abs_of_pos (hs.trans_le ht.1)]
    exact mul_le_mul ht.2 h₂ (abs_nonneg _) (hs.le.trans hsr)
  · intro t ht
    obtain ⟨hk, he, hd'⟩ := hg t ht
    refine ⟨hk, he.trans (change_form Ω a b t (f t) (u t) (fun _ => rfl) A χ), ?_⟩
    exact fun x => shifted_speed _ _ _ _ (riemannianVolumeDensity_pos _ _ _) (hw x) (hd' x)

/-- Prove positivity using the local nonvanishing top frame and the actual coefficient
unit. Transport the supplied solution without solving a new evolution equation. -/
theorem native_disc_marking_pointaffine : nativeDiscMarkingPointaffineContract := by
  intro M _ _ F _ _ _ Y _ _ _ _ _ h m ε n δ _ D₀ α X _ p hnorm hD Ω T A χ W g f ν hc H
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
  have hp := actual_weight_pos h m ε n D₀ α p hnorm hD W χ hc
  exact ⟨hp, affine_transport h Ω T A χ W g f ν hp H⟩

end DifferentialGeometry.PDE.RicciFlow
end
