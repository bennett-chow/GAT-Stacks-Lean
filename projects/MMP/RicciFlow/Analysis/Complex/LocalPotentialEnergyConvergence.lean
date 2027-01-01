/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CompactMixedLinearBound
import RicciFlow.Analysis.Complex.UniformMixedTailMass
import RicciFlow.Analysis.Complex.CutoffEnergyDdc
import RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Local cutoff energy from locally uniform potential convergence

All forms, restrictions and pairings are native. The potential difference
and compact scalar errors are derived before applying the signed bounds.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open ComplexManifold.CompactMixedLinearBound ComplexManifold.CompactMixedSquareBound
open scoped Manifold ContDiff Topology
namespace ComplexManifold.LocalPotentialEnergyConvergence
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
/-- Native ddC commutes with the actual inclusion, with the original scalar pullback. -/
theorem manifoldDdc_pullback_subtypeVal (U : TopologicalSpace.Opens M)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    pullback (Subtype.val : U → M) contMDiff_subtype_val (manifoldDdc J φ φ.contMDiff) =
      manifoldDdc J ((φ : M → ℝ) ∘ (Subtype.val : U → M))
        (φ.contMDiff.comp contMDiff_subtype_val) := by
  apply pullback_manifoldDdc J J contMDiff_subtype_val _ φ.contMDiff
  intro x v
  simp only [mfderiv_subtype_val_apply]
  exact HolomorphicPullbackHarmonic.canonicalJ_restrictOpen U x v

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem ddc_closed (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    IsClosedReal11 (manifoldDdc J φ φ.contMDiff) := by
  constructor
  · exact exteriorDerivative_sq _
  · intro x v w
    have h := congrArg (fun A : Form E M 2 => A x ![v, w])
      (jPullback_manifoldDdc jPullbackSmooth φ φ.contMDiff)
    change manifoldDdc J φ φ.contMDiff x (fun i => J x (![v, w] i)) = _ at h
    have he : (fun i => J x (![v, w] i)) = ![J x v, J x w] := by
      ext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem ddc_sub (φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    manifoldDdc J (φ - ψ) (φ - ψ).contMDiff =
      manifoldDdc J φ φ.contMDiff - manifoldDdc J ψ ψ.contMDiff := by
  have he : ofFunction (φ - ψ) (φ - ψ).contMDiff =
      ofFunction φ φ.contMDiff + (-1 : ℝ) • ofFunction ψ ψ.contMDiff := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change φ x - ψ x = φ x + (-1) * ψ x
    ring
  rw [← formDdc_ofFunction jPullbackSmooth (φ - ψ) (φ - ψ).contMDiff,
    he, formDdc_add, formDdc_smul, formDdc_ofFunction, formDdc_ofFunction, neg_one_smul]
  rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem compact_error_sequence (u : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    {K : Set M} (hK : IsCompact K)
    (hu : TendstoUniformlyOn (fun j x => u j x) (fun _ => (0 : ℝ)) atTop K) :
    ∃ a : ℕ → ℝ, And (∀ j, 0 ≤ a j)
      (And (Tendsto a atTop (𝓝 0)) (∀ j x, x ∈ K → |u j x| ≤ a j)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (j : ℕ) : C(K, ℝ) :=
    ⟨fun x => u j x, (u j).contMDiff.continuous.comp continuous_subtype_val⟩
  have hF : Tendsto F atTop (𝓝 0) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    exact (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).mp hu
  refine ⟨fun j => ‖F j‖, fun j => norm_nonneg _, ?_, ?_⟩
  · simpa only [norm_zero] using hF.norm
  · intro j x hx
    simpa only [Real.norm_eq_abs, F, ContinuousMap.coe_mk] using (F j).norm_coe_le_norm ⟨x, hx⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_add (A B : Form E M 2) (hA : IsClosedReal11 A)
    (hB : IsClosedReal11 B) : IsClosedReal11 (A + B) := by
  constructor
  · rw [exteriorDerivative_add, hA.1, hB.1, zero_add]
  · intro x v w
    change A x ![J x v, J x w] + B x ![J x v, J x w] = A x ![v, w] + B x ![v, w]
    rw [hA.2, hB.2]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_smul (c : ℝ) (A : Form E M 2) (hA : IsClosedReal11 A) :
    IsClosedReal11 (c • A) := by
  constructor
  · rw [exteriorDerivative_smul, hA.1, smul_zero]
  · intro x v w
    change c * A x ![J x v, J x w] = c * A x ![v, w]
    rw [hA.2]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_restrict (U : TopologicalSpace.Opens M) (A : Form E M 2)
    (hA : IsClosedReal11 A) :
    IsClosedReal11 (pullback (Subtype.val : U → M) contMDiff_subtype_val A) := by
  constructor
  · rw [← exteriorDerivative_pullback, hA.1]
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · intro x v w
    have he (v w : TangentSpace 𝓘(ℝ, E) x) :
        pullback (Subtype.val : U → M) contMDiff_subtype_val A x ![v, w] = A (x : M) ![v, w] := by
      simp only [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he, he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hA.2 (x : M) v w


omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem cutoff_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] =
      (mvfderiv 𝓘(ℝ, E) u x w * mvfderiv 𝓘(ℝ, E) u x (J x v) -
        mvfderiv 𝓘(ℝ, E) u x v * mvfderiv 𝓘(ℝ, E) u x (J x w)) / 2 := by
  rw [differentialWedge_apply, Fin.sum_univ_two]
  simp [manifoldDc_apply, show Fin.removeNth (1 : Fin 2) ![v, w] (0 : Fin 1) = v from rfl]
  ring

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem cutoff_invariant (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∀ x v w, differentialWedge u (manifoldDc J u u.contMDiff) x ![J x v, J x w] =
      differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] := by
  intro x v w
  rw [cutoff_apply, cutoff_apply]
  simp only [J, canonicalRealTangentJ_sq, map_neg]
  ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] in
private theorem energy_isTest (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    IsTestForm (differentialWedge f (manifoldDc J f f.contMDiff)) := by
  have h0 : VanishesOff (ofFunction f f.contMDiff) (tsupport (f : M → ℝ)) := by
    intro x hx
    ext v
    change f x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  have h1 := vanishesOff_exteriorDerivative hf h0
  refine ⟨tsupport (f : M → ℝ), hf, ?_⟩
  change VanishesOff (castForm (by omega : 1 + 1 = 1 + 1)
    (wedge (exteriorDerivative (ofFunction f f.contMDiff))
      (manifoldDc J f f.contMDiff))) _
  exact vanishesOff_castForm _ (vanishesOff_wedge_left h1 _)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem cast_assoc {a b c N : ℕ} (h : a + b + c = N)
    (A : Form E M a) (B : Form E M b) (T : Form E M c) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : a + (b + c) = a + b + c)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem even_comm {p q : ℕ} (A : Form E M (2 * p)) (B : Form E M q) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have he := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * p * q) = 1 := by
    rw [Nat.mul_assoc, pow_mul]
    norm_num
  rw [hs, one_smul] at he
  exact he

-- The native cutoff ddC has both its invariance and its support proved here.
private theorem cutoff_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    ∃ C : ℝ, And (0 < C) (∀ (n p : ℕ) (hdeg : 2 + (2 + 2 * p) = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E) (_hb : IsComplexOriented b)
      (T : Form E M (2 * p)) (_hT : IsStronglyPositive T)
      (u χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (_ha : 0 ≤ a)
      (_hχ : ∀ x, 0 ≤ χ x) (_hχc : HasCompactSupport (χ : M → ℝ))
      (_hu : ∀ x ∈ tsupport (f : M → ℝ), |u x| ≤ a * χ x),
      |topIntegral b (castForm hdeg (u • wedge (manifoldDdc J f f.contMDiff)
        (wedge (manifoldDdc J f f.contMDiff) T)))| ≤
        a * C * topIntegral b (castForm hdeg
          (χ • wedge (canonicalFundamentalForm g) (wedge (canonicalFundamentalForm g) T)))) := by
  have hJ : ∀ x v w, manifoldDdc J f f.contMDiff x ![J x v, J x w] =
      manifoldDdc J f f.contMDiff x ![v, w] := by
    intro x v w
    have h := congrArg (fun A : Form E M 2 => A x ![v, w])
      (jPullback_manifoldDdc jPullbackSmooth f f.contMDiff)
    change manifoldDdc J f f.contMDiff x (fun i => J x (![v, w] i)) = _ at h
    have he : (fun i => J x (![v, w] i)) = ![J x v, J x w] := by
      ext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h
  have h0 : VanishesOff (ofFunction f f.contMDiff) (tsupport (f : M → ℝ)) := by
    intro x hx
    ext v
    change f x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  have hD := vanishesOff_castForm_formDdc jPullbackSmooth (rfl : 0 + 2 = 2) hf h0
  rw [castForm_rfl, formDdc_ofFunction] at hD
  exact exists_uniform_weighted_square_bound g hg _ hJ hf hD

-- Localization and the mass bound are produced on the original regular open set.
set_option maxHeartbeats 800000 in
-- The actual open pullbacks and mixed-degree transports require a larger elaboration budget.
private theorem epsilon_error_limit [CompactSpace M] (k : ℕ)
    (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : exteriorDerivative A₀ = 0)
    (hA₁ : exteriorDerivative A₁ = 0) (τ : ℝ)
    (U : TopologicalSpace.Opens M) (W : Form E U 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    (t ε : ℕ → ℝ) (ht : ∀ j, t j ∈ Icc 0 τ) (hε : ∀ j, ε j ∈ Icc (0 : ℝ) 1)
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (S : ℕ → Form E M 2)
    (hdef : ∀ j, S j = (1 - t j / τ) • A₀ + (t j / τ) • A₁ +
      ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff)
    (hS : ∀ j x v w, S j x ![J x v, J x w] = S j x ![v, w])
    (hSp : ∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v])
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ))
    (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ε j * topIntegral (M := U) b (castForm (by omega)
      (wedge (canonicalFundamentalForm (g.restrictOpen U))
        (wedge (differentialWedge f (manifoldDc J f f.contMDiff))
          (mixedPowerSum (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)) W k)))))
      atTop (𝓝 0) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  let SU (j : ℕ) := pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)
  let R := differentialWedge f (manifoldDc J f f.contMDiff)
  have hgU := HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U
  obtain ⟨K, hK, hRK⟩ := energy_isTest f hf
  obtain ⟨χ, hχc, hχ, hχone⟩ := exists_compact_cutoff (E := E) hK
  obtain ⟨L, hL, hmass⟩ := UniformMixedTailMass.exists_uniform_affine_mixed_tail_mass
    k b hb g hg hB A₀ A₁ hA₀ hA₁ τ U W hW hWp hχc
  obtain ⟨C, hC, hbound⟩ := exists_uniform_weighted_linear_bound
    (g.restrictOpen U) hgU R (cutoff_invariant f) hK hRK
  have hBUJ : ∀ x v w, BU x ![J x v, J x w] = BU x ![v, w] := by
    intro x v w
    simp only [BU, canonicalFundamentalForm_apply (g.restrictOpen U) hgU]
    exact hgU x (J x v) w
  have hBUp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < BU x ![v, J x v] := by
    intro x v hv
    rw [show BU = canonicalFundamentalForm (g.restrictOpen U) from rfl,
      canonicalFundamentalForm_apply (g.restrictOpen U) hgU, hgU]
    exact (g.restrictOpen U).pos x v hv
  have hSU (j : ℕ) : ∀ x v w, SU j x ![J x v, J x w] = SU j x ![v, w] := by
    intro x v w
    have he (v w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he, he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hS j (x : M) v w
  have hSUp (j : ℕ) : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < SU j x ![v, J x v] := by
    intro x v hv
    have he (w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hSp j (x : M) v hv
  have hmass' (j : ℕ) : topIntegral (M := U) b (castForm (by omega)
      (χ • wedge BU (wedge BU (mixedPowerSum (SU j) W k)))) ≤ L := by
    have h := hmass (t j) (ht j) (ε j) (hε j) (φ j) (S j) (hdef j)
      (hS j) (hSp j) χ hχ (Subset.refl _)
    rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen] at h
    have hp : formWedgePow BU 2 = wedge BU BU := by
      simp only [formWedgePow, castForm_rfl, wedge_oneForm]
    change topIntegral (M := U) b (castForm _
      (χ • wedge (formWedgePow BU 2) (mixedPowerSum (SU j) W k))) ≤ L at h
    rw [hp, castForm_fun_smul, cast_assoc, ← castForm_fun_smul] at h
    exact h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun j => |ε j| * C * L) (fun _ => norm_nonneg _)
  · intro j
    let P := mixedPowerSum (SU j) W k
    let T : Form E U (2 * (k + 1)) := castForm (by omega) (wedge BU P)
    have hT : IsStronglyPositive T := NativeMixedPositivity.isStronglyPositive_wedge
      BU hBUJ hBUp P (NativeMixedPositivity.isStronglyPositive_mixedPowerSum (SU j) W
        (hSU j) hW (hSUp j) hWp k)
    let u : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ⟨fun _ => ε j, contMDiff_const⟩
    have hbnd := hbound (k + 2) (k + 1) (by omega) b hb T hT u χ |ε j|
      (abs_nonneg _) (fun x => (hχ x).1) hχc (fun x hx => by
        change |ε j| ≤ |ε j| * χ x
        rw [hχone hx, mul_one])
    have hleft : castForm (by omega : 2 + 2 * (k + 1) = (k + 2) * 2)
        (u • wedge R T) = ε j • castForm (by omega) (wedge BU (wedge R P)) := by
      have hu : u • wedge R T = ε j • wedge R T := by
        apply ContMDiffSection.ext
        intro x
        rfl
      rw [hu, castForm_smul]
      congr 1
      dsimp only [T]
      rw [castForm_wedge_right, castForm_castForm, ← cast_assoc (by omega),
        even_comm (p := 1) R BU, castForm_wedge_left, castForm_castForm, cast_assoc]
    rw [hleft, topIntegral_smul] at hbnd
    have hright : topIntegral (M := U) b (castForm (by omega)
        (χ • wedge BU T)) ≤ L := by
      dsimp only [T]
      rw [castForm_wedge_right, ← castForm_fun_smul, castForm_castForm]
      exact hmass' j
    rw [Real.norm_eq_abs]
    exact hbnd.trans (mul_le_mul_of_nonneg_left hright (mul_nonneg (abs_nonneg _) hC.le))
  · simpa only [abs_zero, zero_mul] using ((hεlim.abs).mul_const C).mul_const L

-- The mass bound is now produced, rather than assumed as in #915's consumer.
set_option maxHeartbeats 800000 in
-- Original pullbacks and the mixed-degree pairing require explicit dependent transports.
private theorem square_error_limit [CompactSpace M] (k : ℕ)
    (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : exteriorDerivative A₀ = 0)
    (hA₁ : exteriorDerivative A₁ = 0) (τ : ℝ)
    (U : TopologicalSpace.Opens M) (W : Form E U 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {K : Set U} (hK : IsCompact K)
    (t ε : ℕ → ℝ) (ht : ∀ j, t j ∈ Icc 0 τ) (hε : ∀ j, ε j ∈ Icc (0 : ℝ) 1)
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (S : ℕ → Form E M 2)
    (hdef : ∀ j, S j = (1 - t j / τ) • A₀ + (t j / τ) • A₁ +
      ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff)
    (hS : ∀ j x v w, S j x ![J x v, J x w] = S j x ![v, w])
    (hSp : ∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v])
    (f χ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ))
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχK : tsupport (χ : U → ℝ) ⊆ K)
    (u : ℕ → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hu : ∀ j x, x ∈ tsupport (f : U → ℝ) → |u j x| ≤ a j * χ x)
    (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => topIntegral (M := U) b (castForm (by omega)
      (u j • wedge (manifoldDdc J f f.contMDiff) (wedge (manifoldDdc J f f.contMDiff)
        (mixedPowerSum (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)) W k)))))
      atTop (𝓝 0) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  let SU (j : ℕ) := pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)
  have hgU := HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U
  have hχc : HasCompactSupport (χ : U → ℝ) := hK.of_isClosed_subset (isClosed_tsupport _) hχK
  obtain ⟨L, hL, hmass⟩ := UniformMixedTailMass.exists_uniform_affine_mixed_tail_mass
    k b hb g hg hB A₀ A₁ hA₀ hA₁ τ U W hW hWp hK
  obtain ⟨C, hC, hbound⟩ := cutoff_bound (g.restrictOpen U) hgU f hf
  have hSU (j : ℕ) : ∀ x v w, SU j x ![J x v, J x w] = SU j x ![v, w] := by
    intro x v w
    have he (v w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he, he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hS j (x : M) v w
  have hSUp (j : ℕ) : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < SU j x ![v, J x v] := by
    intro x v hv
    have he (w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hSp j (x : M) v hv
  have hmass' (j : ℕ) : topIntegral (M := U) b (castForm (by omega)
      (χ • wedge BU (wedge BU (mixedPowerSum (SU j) W k)))) ≤ L := by
    have h := hmass (t j) (ht j) (ε j) (hε j) (φ j) (S j) (hdef j)
      (hS j) (hSp j) χ hχ hχK
    rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen] at h
    have hp : formWedgePow BU 2 = wedge BU BU := by
      simp only [formWedgePow, castForm_rfl, wedge_oneForm]
    change topIntegral (M := U) b (castForm _
      (χ • wedge (formWedgePow BU 2) (mixedPowerSum (SU j) W k))) ≤ L at h
    rw [hp] at h
    have he := wedge_assoc BU BU (mixedPowerSum (SU j) W k)
    change castForm (by omega : 2 + (2 + 2 * k) = 2 + 2 + 2 * k)
      (wedge BU (wedge BU (mixedPowerSum (SU j) W k))) =
        wedge (wedge BU BU) (mixedPowerSum (SU j) W k) at he
    rw [← he, ← castForm_fun_smul, castForm_castForm] at h
    exact h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun j => a j * C * L) (fun _ => norm_nonneg _)
  · intro j
    rw [Real.norm_eq_abs]
    exact (hbound (k + 2) k (by omega) b hb _
      (NativeMixedPositivity.isStronglyPositive_mixedPowerSum (SU j) W
        (hSU j) hW (hSUp j) hWp k) (u j) χ (a j) (ha j)
      (fun x => (hχ x).1) hχc (hu j)).trans
        (mul_le_mul_of_nonneg_left (hmass' j) (mul_nonneg (ha j) hC.le))
  · simpa only [zero_mul] using (halim.mul_const C).mul_const L

set_option maxHeartbeats 1600000 in
-- The original pullback and all dependent mixed degrees are elaborated together.
/-- Actual affine regularizations converge in every fixed compact cutoff-energy pairing. -/
theorem tendsto_cutoff_energy_of_locally_uniform_potentials [CompactSpace M]
    (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ t : ℝ) (ht : t ∈ Icc 0 τ)
    (U : TopologicalSpace.Opens M) (Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (W : Form E U 2)
    (hWdef : W = (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
      (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
      manifoldDdc J Φ Φ.contMDiff)
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    (ε : ℕ → ℝ) (hε : ∀ j, ε j ∈ Icc (0 : ℝ) 1) (hεlim : Tendsto ε atTop (𝓝 0))
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (S : ℕ → Form E M 2)
    (hSdef : ∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
      ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff)
    (hSp : ∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v])
    (hconv : ∀ K : Set U, IsCompact K →
      TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop K)
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ)) :
    Tendsto (fun j => topIntegral (M := U) b (castForm (by omega)
      (wedge (formWedgePow (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)) (k + 1))
        (differentialWedge f (manifoldDc J f f.contMDiff))))) atTop
      (𝓝 (topIntegral (M := U) b (castForm (by omega)
        (wedge (formWedgePow W (k + 1)) (differentialWedge f (manifoldDc J f f.contMDiff)))))) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  let SU (j : ℕ) := pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)
  let ρ (j : ℕ) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
    ⟨(φ j : M → ℝ) ∘ (Subtype.val : U → M), (φ j).contMDiff.comp contMDiff_subtype_val⟩
  let u (j : ℕ) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ρ j - Φ
  have hBJ : IsClosedReal11 (canonicalFundamentalForm g) := ⟨hB, fun x v w => by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w⟩
  have hθ := closed_add _ _ (closed_smul (1 - t / τ) A₀ hA₀) (closed_smul (t / τ) A₁ hA₁)
  have hS (j : ℕ) : IsClosedReal11 (S j) := by
    rw [hSdef j]
    exact closed_add _ _ (closed_add _ _ hθ (closed_smul (ε j) _ hBJ)) (ddc_closed (φ j))
  have hW : IsClosedReal11 W := by
    rw [hWdef]
    exact closed_add _ _ (closed_add _ _
      (closed_smul _ _ (closed_restrict U A₀ hA₀))
      (closed_smul _ _ (closed_restrict U A₁ hA₁))) (ddc_closed Φ)
  have hSW (j : ℕ) : SU j - W = ε j • BU + manifoldDdc J (u j) (u j).contMDiff := by
    dsimp only [SU, u]
    rw [hSdef j, hWdef, pullback_add, pullback_add, pullback_add,
      pullback_smul, pullback_smul, pullback_smul,
      manifoldDdc_pullback_subtypeVal, HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
      ddc_sub]
    change (_ + _ + ε j • BU + manifoldDdc J (ρ j) (ρ j).contMDiff) -
      (_ + _ + manifoldDdc J Φ Φ.contMDiff) = _
    abel
  have huconv : TendstoUniformlyOn (fun j x => u j x) (fun _ => (0 : ℝ)) atTop
      (tsupport (f : U → ℝ)) := by
    have hconst : TendstoUniformlyOn (fun _ : ℕ => (Φ : U → ℝ)) Φ atTop
        (tsupport (f : U → ℝ)) := by
      intro V hV
      exact Eventually.of_forall fun _ x _ => refl_mem_uniformity hV
    have h := (hconv _ hf).sub hconst
    change TendstoUniformlyOn (fun j (x : U) => φ j (x : M) - Φ x)
      (fun x => Φ x - Φ x) atTop (tsupport (f : U → ℝ)) at h
    have hu_eq (j : ℕ) : (u j : U → ℝ) = fun (x : U) => φ j (x : M) - Φ x := rfl
    simp_rw [hu_eq]
    simpa only [sub_self] using h
  obtain ⟨a, ha, halim, hau⟩ := compact_error_sequence u hf huconv
  obtain ⟨χ, hχc, hχ, hχone⟩ := CompactMixedLinearBound.exists_compact_cutoff (E := E) hf
  have hlocal (j : ℕ) (x : U) (hx : x ∈ tsupport (f : U → ℝ)) :
      |u j x| ≤ a j * χ x := by rw [hχone hx, mul_one]; exact hau j x hx
  have hεerror := epsilon_error_limit k b hb g hg hB A₀ A₁ hA₀.1 hA₁.1 τ U W hW.2 hWp
    (fun _ => t) ε (fun _ => ht) hε φ S hSdef (fun j => (hS j).2) hSp f hf hεlim
  have hsquare := square_error_limit k b hb g hg hB A₀ A₁ hA₀.1 hA₁.1 τ U W hW.2 hWp hχc
    (fun _ => t) ε (fun _ => ht) hε φ S hSdef (fun j => (hS j).2) hSp f χ hf hχ
    (Subset.refl _) u a ha hlocal halim
  let Q (j : ℕ) := topIntegral (M := U) b (castForm (by omega)
    (wedge (formWedgePow (SU j) (k + 1) - formWedgePow W (k + 1))
      (differentialWedge f (manifoldDc J f f.contMDiff))))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hlim := hεerror.sub hsquare
    simp only [sub_zero] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro j
    have h := CutoffEnergyDdc.topIntegral_energy_pow_sub (by omega : 2 * (k + 1) + 2 = (k + 2) * 2)
      b (SU j) W BU (closed_restrict U (S j) (hS j)) hW (ε j) (u j) f (hSW j)
      (energy_isTest f hf)
    rw [cast_assoc, ← castForm_fun_smul] at h
    exact h.symm
  let Etest := differentialWedge f (manifoldDc J f f.contMDiff)
  let V := topIntegral (M := U) b (castForm (by omega)
    (wedge (formWedgePow W (k + 1)) Etest))
  have hlim := hQ.add_const V
  simp only [zero_add] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro j
  obtain ⟨K, hK, hEK⟩ := energy_isTest f hf
  have hA := vanishesOff_castForm (by omega : 2 * (k + 1) + 2 = (k + 2) * 2)
    (PositivityStokes.vanishesOff_wedge_right (formWedgePow (SU j) (k + 1)) hEK)
  have hB' := vanishesOff_castForm (by omega : 2 * (k + 1) + 2 = (k + 2) * 2)
    (PositivityStokes.vanishesOff_wedge_right (formWedgePow W (k + 1)) hEK)
  have he : Q j = topIntegral (M := U) b (castForm (by omega)
      (wedge (formWedgePow (SU j) (k + 1)) Etest)) - V := by
    dsimp only [Q]
    rw [sub_eq_add_neg]
    change topIntegral (M := U) b (castForm _
      (wedge (formWedgePow (SU j) (k + 1) + (-1 : ℝ) • formWedgePow W (k + 1)) Etest)) = _
    rw [add_wedge, castForm_add, smul_wedge, castForm_smul,
      topIntegral_add b _ _ hK hK hA (hB'.smul (-1)), topIntegral_smul]
    change _ + (-1) * V = _ - V
    ring
  change Q j + V = _
  rw [he, sub_add_cancel]

end ComplexManifold.LocalPotentialEnergyConvergence
