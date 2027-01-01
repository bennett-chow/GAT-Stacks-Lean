/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalLift
import OriginalDiscEndpointWeightsSources

/-! # Physical action from projective endpoint charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

/-- Use the actual projective evaluation on each divisor chart
and local lifts of the terminal morphism. The target only enters
through its affine coordinates and ambient potentials. -/
def nativeDiscProjectedActionContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
      ∀ O : X.Opens, Nonempty O → IsIso (p₀ ∣_ O) →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y),
      nativeDiscLocalValues m ε → (∀ y, y ∈ Ω ↔ 0 < ∏ l, r y l) →
      (∀ y l, r y l ∈ Icc (0 : ℝ) 1) →
      (∀ y, ∃ (b : β) (U : M.Opens) (_ : IsAffineOpen U)
        (_ : U ≤ (p₀ ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)) (e : Γ(M, U)) (u : Y → ℝ),
        m y ∈ U ∧ ContinuousAt u y ∧
        (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ U, 0 ≤ u x ∧
          (∏ l, r x l) = u x * ‖ε x (M.presheaf.germ U (m x) hx e)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y), CanonicalKahlerPotential.IsKahler h →
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) →
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      IsSemipositive11 C₀ → IsSemipositive11 C₁ →
      (∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) (x : Y), u ≠ 0 → 0 < C₀ x ![u, J (x : Y) u]) →
      (∀ p, nativeDiscProjectedCenter p₀ Ω r (C₀ + C₁) n p) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {I : RealTimeInterval} (flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (χ : Form E Ω 2)
        (W₀ : Y → ℝ) (T C : ℝ),
      let g := flow.family.metric
      IsSolutionOn flow → Ioo 0 T ⊆ I.regular → 0 < T → B₀ + T • χ = B₁ →
      Continuous W₀ → (∀ y, 0 < W₀ y) → 0 ≤ C →
      ContinuousOn (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Ω => ν p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ C) →
      (∀ s b : ℝ, 0 < s → s ≤ b → b < T →
        ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Icc s b, ∀ x, |ν t x| ≤ V) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
          (W₀ x * ∏ i, r x i ^ (α i)))) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (Λ : ∀ p, ({l : β // l ≠ a p} → ℂ) → ({l : γ // l ≠ o p} → ℂ))
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let W := fun p z l => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        Λ p (ψ p z) = ρ p z ∧ ContDiffAt ℂ 2 (Λ p) (ψ p z) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      (∀ p, ∀ z ∈ U p, ∀ u, u ≠ 0 →
        0 < nativeDiscLevi (fun y => Real.log (∑ l, ‖W p y l‖ ^ 2)) z u) →
      (∀ p l, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
        ∀ z ∈ U p, r ((c p).symm z) l = Real.exp (L z) * ‖D z‖ ^ 2) →
      let S := fun p => (c p).subtypeRestr hn
      let R := fun p z =>
        let x := (c p).symm z
        let H := pullbackMetricCoefficients h (c p).symm z
        let D' := Matrix.of (fun i j => H (e p i) (e p j))
        Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
      (∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        let L := fun y => 2 * Real.log (R p y)
        ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)]) ∧
        (∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L z w)) →
      ∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (K : ℝ), (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
        0 ≤ K ∧ ∀ a d : ℝ, 0 < a → 0 ≤ d → a + d < T →
        exceptionalSlabBounds flow a d F ∧
        (∫ u, ∫ x, normGradSqFun (g (a + u)) F x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g (a + u)) ∂timeMeasure d) ≤ d * K ∧
        ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a (a + d), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
          let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
          L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
          L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u

/-- Use the same projective resolution to produce the exceptional
branch data and evaluate the lifted target potential. The slope
on the regular open is checked against the endpoint forms. -/
theorem native_disc_projected_action : nativeDiscProjectedActionContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω hm hΩ hunit hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ hs₀ hs₁ hp hj B₀ B₁ I flow f ν χ W₀ T C g hsol hreg hT hend hW₀ hWpos
    hC hf hν hd hb hvb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁ Λ e Z₀
    hc hu hZ hW Z W D ψ ρ hpot hpa hpw hframe S R hq
  obtain ⟨x, hx, heval⟩ := native_disc_projective_evaluation ℬ w hw hbw p₀ bX j hbX O hO hiO
  have hvanish (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsNoetherianRing Γ(X, U)]
      [IsIntegrallyClosed Γ(X, U)] [Algebra ℂ Γ(X, U)] (e : Γ(X, U) →ₐ[ℂ] ℂ)
      (he : ¬ ∃ O : X.Opens, hU.fromSpec ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ ∈ O ∧
        IsIso (p₀ ∣_ O)) :
      ∀ a ∈ nativeDiscDenominators Γ(X, U) x, ∀ j, ∀ b : Γ(X, U),
        algebraMap Γ(X, U) X.functionField b = a • x j → e b = 0 := by
    intro a ha j b hb
    exact eventually_pure.mp ((heval U hU).2 (pure e) id (eventually_pure.mpr he) a ha j b hb)
  have hj' p := native_disc_proj_branch (C₀ + C₁) p₀ x hx hvanish Ω r hΩ n p (hj p)
  let Q := fun (p : Y) y => (P₁ p (Λ p y) - P p y) / T
  have hψ (p) (z) (hz : z ∈ U p) : ContDiffAt ℂ 2 (ψ p) z := by
    have h := native_disc_regular_lifts 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (U p) (a p) (hu p).2.1 (hZ p)
    let L : (β → ℂ) →L[ℂ] ({j : β // j ≠ a p} → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val
    have hD : ContDiffAt ℂ 2 (D p) (Z p z) := L.contDiff.contDiffAt
    exact hD.comp z (h.1 z hz).contDiffAt
  have he (p) (z) (hz : z ∈ U p) : Λ p ∘ ψ p =ᶠ[𝓝 z] ρ p := by
    filter_upwards [(hu p).2.1.mem_nhds hz] with y hy
    exact (hpot p y hy).2.1
  have hlev p z (hz : z ∈ U p) := native_disc_terminal_lift (P p) (P₁ p) (ψ p) (Λ p)
    (ρ p) z T hT (hψ p z hz) (hpot p z hz).2.2.1 (he p z hz) (hpot p z hz).2.2.2.1
    (by rw [(hpot p z hz).2.1]; exact (hpot p z hz).2.2.2.2.1)
    (by rw [(hpot p z hz).2.1]; exact (hpot p z hz).2.2.2.2.2)
  refine native_disc_physical_action 𝒜 ℬ v hv w hw had hbw p₀ i j m ε r α Ω hm hΩ hunit hloc
    hn h hh hr n hn' C₀ C₁ h₀ h₁ hs₀ hs₁ hp hj' flow f ν χ W₀ T C hsol hreg hT hend
    hW₀ hWpos hC hf hν hd hb hvb hg c U a k P Q e Z₀ hc hu hZ hW
    (fun p z hz => ⟨(hpot p z hz).2.2.2.1, (hlev p z hz).1, (hlev p z hz).2.1⟩)
    hpa hpw hframe ?_
  intro p z hz y d L
  obtain ⟨hl, h₀', h₁', hχ⟩ := hq p z hz
  have hQ (u) : nativeDiscLevi (Q p ∘ ψ p) z u = χ y ![d u, J y (d u)] := by
    have heq := (hlev p z hz.1).2.2 u
    rw [h₀', h₁', ← hend] at heq
    exact mul_left_cancel₀ hT.ne' (add_left_cancel heq)
  exact ⟨hl, h₀', hQ, fun u => (hQ u).trans (hχ u)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projected_action))

end DifferentialGeometry.PDE.RicciFlow
end
