/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
import RicciFlow.Analysis.Complex.UniformPhysicalCutoffEnergy
import RicciFlow.Geometry.Measure.OpenCutoffEnergyLimit
import RicciFlow.Analysis.Complex.PositiveReal11Metric

/-! # Uniform terminal physical cutoff energy from potential limits -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open ComplexManifold.CompactMixedLinearBound ComplexManifold.CompactMixedSquareBound
open scoped Manifold ContDiff Topology
namespace ComplexManifold.TerminalPotentialCutoffEnergy
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold

open MeasureTheory DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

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

omit [FiniteDimensional ℂ E] [T2Space M] [SecondCountableTopology M] in
private theorem integral_reindex_cast {m N q : ℕ} (h : m = N)
    (b : Module.Basis (Fin m) ℝ E) (hq : q = m) (η : Form E M q) :
    topIntegral (b.reindex (finCongr h)) (castForm (hq.trans h) η) =
      topIntegral b (castForm hq η) := by
  subst N
  simp only [finCongr_refl, Module.Basis.reindex_refl]

-- Compact support belongs to the cutoff, not to the ambient open manifold.
/-- Original unweighted compact-support energy, including integrability and normalization. -/
theorem integral_compact_support_cutoff_energy {n N : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (hN : N = 2 * (n + 1))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (b : Module.Basis (Fin N) ℝ E)
    (hb : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr hN)))
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (Integrable (fun x => g.inner x (gradFun g f x) (gradFun g f x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
    ((∫ x, g.inner x (gradFun g f x) (gradFun g f x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
      (2 / (n.factorial : ℝ)) * topIntegral b (castForm (by omega)
        (wedge (formWedgePow (canonicalFundamentalForm g) n)
          (differentialWedge f (manifoldDc J f f.contMDiff))))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨χ, hχc, _, hχone⟩ := CompactMixedLinearBound.exists_compact_cutoff (E := E) hf
  have h := NativePhysicalEnergyIntegral.integral_cutoff_energy hd g hg
    (b.reindex (finCongr hN)) hb χ f hχc
  have he (x : M) : χ x * g.inner x (gradFun g f x) (gradFun g f x) =
      g.inner x (gradFun g f x) (gradFun g f x) := by
    by_cases hx : x ∈ tsupport (f : M → ℝ)
    · rw [hχone hx, one_mul]
    · have hz : gradFun g f x = 0 := by
        by_contra hv
        exact hx (support_gradFun_subset g f hv)
      rw [hz]
      simp only [map_zero, mul_zero]
  simp_rw [he] at h
  refine ⟨h.1, ?_⟩
  have hvan : VanishesOff (differentialWedge f (manifoldDc J f f.contMDiff))
      (tsupport (f : M → ℝ)) := by
    have h0 : VanishesOff (ofFunction f f.contMDiff) (tsupport (f : M → ℝ)) := by
      intro x hx
      ext v
      change f x = 0
      exact image_eq_zero_of_notMem_tsupport hx
    exact vanishesOff_castForm _
      (vanishesOff_wedge_left (vanishesOff_exteriorDerivative hf h0) _)
  have hassoc : castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
      (differentialWedge f (wedge (manifoldDc J f f.contMDiff)
        (formWedgePow (canonicalFundamentalForm g) n))) =
      castForm (by omega) (wedge (formWedgePow (canonicalFundamentalForm g) n)
        (differentialWedge f (manifoldDc J f f.contMDiff))) := by
    let df := exteriorDerivative (ofFunction f f.contMDiff)
    change castForm _ (castForm _ (wedge df (wedge (manifoldDc J f f.contMDiff) _))) =
      castForm _ (wedge _ (castForm _ (wedge df (manifoldDc J f f.contMDiff))))
    rw [castForm_castForm, castForm_wedge_right, castForm_castForm,
      ← cast_assoc (by omega), even_comm (formWedgePow (canonicalFundamentalForm g) n),
      castForm_castForm]
  have hlocal (η : Form E M (2 * (n + 1)))
      (hη : VanishesOff η (tsupport (f : M → ℝ))) : χ • η = η := by
    apply ContMDiffSection.ext
    intro x
    change χ x • η x = η x
    by_cases hx : x ∈ tsupport (f : M → ℝ)
    · rw [hχone hx, one_smul]
    · rw [hη x hx, smul_zero]
  rw [hassoc, hlocal _ (vanishesOff_castForm _
    (PositivityStokes.vanishesOff_wedge_right _ hvan))] at h
  rw [h.2, integral_reindex_cast hN b (by omega)]

-- Actual metrics and their own volume measures; no metric convergence hypothesis.
set_option maxHeartbeats 800000 in
-- The consumer elaborates both actual metric measures and dependent native form degrees.
private theorem physical_energy_convergence [CompactSpace M]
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
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ))
    (hd : Module.finrank ℂ E = k + 2)
    (hbp : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr (by omega :
      (k + 2) * 2 = 2 * ((k + 1) + 1)))))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hG : ∀ j x v w, (G j).inner x (J x v) (J x w) = (G j).inner x v w)
    (hG₀ : ∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w)
    (hform : ∀ j, canonicalFundamentalForm (G j) =
      pullback (Subtype.val : U → M) contMDiff_subtype_val (S j))
    (hform₀ : canonicalFundamentalForm G₀ = W) :
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (∀ j, Integrable (fun x => (G j).inner x (gradFun (G j) f x) (gradFun (G j) f x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) U (G j)))
    (And (Integrable (fun x => G₀.inner x (gradFun G₀ f x) (gradFun G₀ f x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))
    (Tendsto (fun j => ∫ x, (G j).inner x (gradFun (G j) f x) (gradFun (G j) f x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) U (G j)) atTop
      (𝓝 (∫ x, G₀.inner x (gradFun G₀ f x) (gradFun G₀ f x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) U G₀)))) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have e (j : ℕ) := integral_compact_support_cutoff_energy (n := k + 1) hd (by omega)
    (G j) (hG j) b hbp f hf
  have e₀ := integral_compact_support_cutoff_energy (n := k + 1) hd (by omega) G₀ hG₀ b hbp f hf
  refine ⟨fun j => (e j).1, e₀.1, ?_⟩
  have hlim := (LocalPotentialEnergyConvergence.tendsto_cutoff_energy_of_locally_uniform_potentials
    k b hb g hg hB A₀ A₁ hA₀ hA₁ τ t ht U Φ W hWdef hWp ε hε hεlim φ S hSdef hSp
    hconv f hf).const_mul (2 / ((k + 1).factorial : ℝ))
  have ej (j : ℕ) := (e j).2
  simp_rw [hform] at ej
  have e₀' := e₀.2
  rw [hform₀] at e₀'
  simpa only [← ej, ← e₀'] using hlim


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


set_option maxHeartbeats 1600000 in
-- Actual source metrics, both physical measures and dependent degrees are elaborated together.
/-- One original affine constant bounds terminal energy before every cutoff and regularization. -/
theorem exists_uniform_terminal_cutoff_energy [CompactSpace M]
    {k : ℕ} (hd : Module.finrank ℂ E = k + 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ c : ℝ) (hc : 0 ≤ c) :
    ∃ K : ℝ, And (0 < K) (∀ t ∈ Icc 0 τ,
      ∀ U : TopologicalSpace.Opens M, ∀ Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯,
      ∀ G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U,
      (∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w) →
      canonicalFundamentalForm G₀ =
        (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
        (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
        manifoldDdc J Φ Φ.contMDiff →
      ∀ ε : ℕ → ℝ, (∀ j, ε j ∈ Icc (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∀ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ S : ℕ → Form E M 2,
      (∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
        ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff) →
      (∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v]) →
      (∀ L : Set U, IsCompact L →
        TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop L) →
      ∀ m : ℕ, ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ x, u x ∈ Icc (0 : ℝ) 1) → HasCompactSupport (fun x : U => u x) →
      IsSemipositive11 (manifoldDdc J u u.contMDiff +
        (c / ((m : ℝ) + 1)) • canonicalFundamentalForm g) →
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
      And (Integrable (fun x : U => G₀.inner x
        (gradFun G₀ (fun y : U => u y) x) (gradFun G₀ (fun y : U => u y) x))
        (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))
      ((∫ x : U, G₀.inner x (gradFun G₀ (fun y : U => u y) x)
        (gradFun G₀ (fun y : U => u y) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) U G₀) ≤ K / ((m : ℝ) + 1))) := by
  have hBJ : IsClosedReal11 (canonicalFundamentalForm g) := ⟨hB, fun x v w => by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w⟩
  have hBp : IsSemipositive11 (canonicalFundamentalForm g) := ⟨hBJ.2, fun x v => by
    rw [canonicalFundamentalForm_apply g hg]
    exact metric_inner_self_nonneg g x _⟩
  obtain ⟨K, hK, hbound⟩ := UniformPhysicalCutoffEnergy.exists_uniform_affine_physical_energy
    (n := k + 1) hd (canonicalFundamentalForm g) A₀ A₁ hBp hB hA₀.1 hA₁.1 τ hc
  refine ⟨K, hK, ?_⟩
  intro t ht U Φ G₀ hG₀ hform₀ ε hε hεlim φ S hSdef hSp hconv m u hu huc hcurv
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hθ := closed_add _ _ (closed_smul (1 - t / τ) A₀ hA₀) (closed_smul (t / τ) A₁ hA₁)
  have hS (j : ℕ) : IsClosedReal11 (S j) := by
    rw [hSdef j]
    exact closed_add _ _ (closed_add _ _ hθ (closed_smul (ε j) _ hBJ)) (ddc_closed (φ j))
  let G (j : ℕ) := metricOfPositiveReal11Form J (S j)
    canonicalRealTangentJ_sq (hS j).2 (hSp j)
  have hG (j : ℕ) : ∀ x v w, (G j).inner x (J x v) (J x w) = (G j).inner x v w :=
    metricOfPositiveReal11Form_J_isometry J (S j) canonicalRealTangentJ_sq (hS j).2 (hSp j)
  have hform (j : ℕ) : canonicalFundamentalForm (G j) = S j :=
    (canonicalFundamentalForm_unique (G j) (hG j) (S j)
      (metricOfPositiveReal11Form_inverse_form J (S j) canonicalRealTangentJ_sq
        (hS j).2 (hSp j))).symm
  let e : Module.Basis (Fin (k + 2)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b := complexRealBasis e
  have hbo : IsComplexOriented b := isComplexOriented_complexRealBasis e
  have hbp : MixedTrace.IsComplexPairedBasis
      (b.reindex (finCongr (by omega : (k + 2) * 2 = 2 * ((k + 1) + 1)))) := by
    intro i
    change (complexRealBasis e).reindex (finCongr (by omega))
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis e).reindex (finCongr (by omega))
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  let uU : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
    ⟨fun x => u x, u.contMDiff.comp contMDiff_subtype_val⟩
  have hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      0 < canonicalFundamentalForm G₀ x ![v, J x v] := by
    intro x v hv
    rw [canonicalFundamentalForm_apply G₀ hG₀, hG₀]
    exact G₀.pos x v hv
  have hlimit := physical_energy_convergence k b hbo g hg hB A₀ A₁ hA₀ hA₁
    τ t ht U Φ (canonicalFundamentalForm G₀) hform₀ hWp ε hε hεlim φ S hSdef hSp
    hconv uU huc hd hbp (fun j => (G j).restrictOpen U) G₀
    (fun j => HolomorphicPullbackHarmonic.hermitian_restrictOpen (G j) (hG j) U)
    hG₀ (fun j => by
      rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen, hform j]) rfl
  refine ⟨hlimit.2.1, ?_⟩
  apply le_of_tendsto hlimit.2.2
  apply Eventually.of_forall
  intro j
  have hsource := hbound t ht (ε j) (hε j) (φ j) (G j) (hG j)
    ((hform j).trans (hSdef j)) m u hu hcurv
  exact (DifferentialGeometry.Geometry.Measure.integral_grad_energy_restrictOpen
    (G j) U u.contMDiff hsource.1).2.2.trans hsource.2

end ComplexManifold.TerminalPotentialCutoffEnergy
