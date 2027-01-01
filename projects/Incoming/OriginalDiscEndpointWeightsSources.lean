/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndpointWeights
import OriginalDiscAffineRestartSources

/-! # Exceptional logarithm and metric comparison from the physical flow -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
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

/-- A single logarithm and action coefficient for all proper
windows. Both polynomial bounds use the same window exponent.
The scalar speed bound is required only on compact time intervals. -/
def nativeDiscPhysicalActionContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ),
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
      (∀ p, nativeDiscAffineChart r (C₀ + C₁) n p) →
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
      ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → ι) (P Q : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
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
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (Q p) (ψ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P p) (ψ p z) w + T * nativeDiscLevi (Q p) (ψ p z) w) →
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
        (∀ w, nativeDiscLevi (Q p ∘ ψ p) z w = χ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (Q p ∘ ψ p) z w = nativeDiscLevi L z w)) →
      ∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (K : ℝ), (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
        0 ≤ K ∧ ∀ a d : ℝ, 0 < a → 0 ≤ d → a + d < T →
        exceptionalSlabBounds flow a d F ∧
        (∫ u, ∫ x, normGradSqFun (g (a + u)) F x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g (a + u)) ∂timeMeasure d) ≤ d * K ∧
        ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a (a + d), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
          let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
          L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
          L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u

/-- Choose the action coefficient before the physical clocks.
Only the projection family, the speed bound and the comparison
exponent need a fresh choice on each proper slab. -/
theorem native_disc_physical_action : nativeDiscPhysicalActionContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw had hbw M X _ p₀ i _ j Y _ _ _ m ε _ δ _ r α Ω
    hm hΩ hunit hloc E _ _ _ _ _ _ hn _ h hh hr n hn' C₀ C₁ h₀ h₁ hs₀ hs₁ hp hj B₀ B₁ I
    flow f ν χ W₀ T C g hsol hreg _ hend hW₀ hWpos hC hf hν hd hb hvb hg
    c U a k P Q e Z₀ hc hu hZ hW Z W D ψ hpot hpa hpw hframe S R hq
  have hpos (x : Ω) (l) : r x l ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp ((hΩ x).mp x.property).ne' l
        (Finset.mem_univ l)).symm, (hunit x l).2⟩
  obtain ⟨F, K, hF, hK, hslab⟩ := native_disc_affine_slab h hh Ω r hΩ hpos hr n hn'
    C₀ C₁ h₀ h₁ hs₀ hs₁ hp hj C hC
  refine ⟨F, K, hF, hK, ?_⟩
  intro t d ht hd' hT
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hs' : s + s = t := add_halves t
  have hsT : s + (s + d) < T := by rw [← add_assoc, hs']; exact hT
  have hle : s ≤ s + d := le_add_of_nonneg_right hd'
  have hI : Icc s (s + (s + d)) ⊆ Ioo 0 T :=
    fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt hsT⟩
  obtain ⟨V, hV, hv'⟩ := hvb s _ hs (le_add_of_nonneg_right (hs.le.trans hle)) hsT
  obtain ⟨⟨l, J₀, D₀, hD, hD₀, hpr⟩, hpol⟩ :=
    native_disc_physical_metric 𝒜 ℬ v hv w hw had hbw p₀ i j m ε r α Ω hm hΩ
      (fun l => (hr l).continuous) hunit hloc hn h g f ν B₀ χ W₀ 0 T s s (s + d) C V
      hW₀ hWpos hs hs hs hle hsT hC hV hf hν hd
      (fun u hu x => ⟨hb u (hI hu) x, hv' u hu x⟩)
      (fun u hu => ⟨(hg u (hI hu)).1.1, (hg u (hI hu)).2⟩)
      c U a k P Q e Z₀ hc hu hZ hW hpot hpa hpw hframe hq
  have htime (u) (hu' : u ∈ Icc 0 d) : s + s + u ∈ I.regular := by
    rw [hs']
    exact hreg ⟨add_pos_of_pos_of_nonneg ht hu'.1, (add_le_add_right hu'.2 t).trans_lt hT⟩
  have hact := hslab flow D₀ α (fun u => ⇑(f (s + u))) (fun u => ⇑(ν (s + u))) l
    (fun x => W₀ x) (Ioo (0 - s) (T - s)) s s d hsol hs hd' htime hD hD₀ hpr (by
      intro u hu'
      have hmem : s + u ∈ Ioo 0 T := hI
        ⟨le_add_of_nonneg_right (hs.le.trans hu'.1), add_le_add_right hu'.2 s⟩
      obtain ⟨hk, he, _⟩ := hg _ hmem
      have hw' := native_disc_endpoint_weights B₀ B₁ χ _ _ _ _ hend hmem.1 hmem.2 he
      exact ⟨hk, _, hw'.1, hb _ hmem, (f (s + u)).contMDiff, hw'.2⟩)
  rw [hs'] at hact
  rw [← add_assoc, hs'] at hpol
  exact ⟨hact.1, hact.2, hpol⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_physical_action))

end DifferentialGeometry.PDE.RicciFlow
end
